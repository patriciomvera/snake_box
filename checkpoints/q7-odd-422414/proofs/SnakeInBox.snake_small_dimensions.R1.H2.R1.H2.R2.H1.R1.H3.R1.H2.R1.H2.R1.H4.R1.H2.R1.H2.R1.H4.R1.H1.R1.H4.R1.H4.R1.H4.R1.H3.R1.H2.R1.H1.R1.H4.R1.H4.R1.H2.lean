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
private def s2575397 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 12482723875) (lf 155655) (lf 155655)) (lf 11342766215) (lf 6107537483) (lf 991347)) (node (node (lf 112709673787531) (lf 133053792796736) (lf 112709673787531) (lf 112709673787531)) (lf 3288670225) (lf 7852433491) (lf 3490077)) (node (lf 12282159251) (lf 66524816023593) (lf 53332555767837) (lf 3162451)) (node (lf 14832607389) (lf 139100905906333) (lf 16712016073) (lf 100065222246416))) (node (node (node (lf 4764803079) (lf 16241680498) (lf 4764803079) (lf 4764803079)) (lf 15637881001) (lf 7315496973) (lf 136904835801273)) (node (node (lf 87420906365067) (lf 16913031292) (lf 87420906365067) (lf 87420906365067)) (lf 133602810945683) (lf 14564253847) (lf 3309863)) (node (lf 7969822186296669536392) (lf 136901614182553) (lf 123709890928797) (lf 3514795)) (node (lf 10671562897) (lf 680003) (lf 8389500973) (lf 100065759117336))) (node (node (node (lf 13745036271623) (lf 16643981358) (lf 13745036271623) (lf 13745036271623)) (lf 7315234859) (lf 6510223437) (lf 139104597410012)) (node (node (lf 5570224147) (lf 16241279077) (lf 5570224147) (lf 5570224147)) (lf 12685058227) (lf 16711950553) (lf 3391803)) (node (lf 50031738707979) (lf 102816283967642) (lf 193520556802136) (lf 3285391)) (node (lf 864778000343957648) (lf 1745097) (lf 64329148555315) (lf 100066027552796))) (node (node (node (lf 5033517067) (lf 13087752250) (lf 5033517067) (lf 5033517067)) (lf 26941189349391) (lf 123159329702032) (lf 3547567)) (node (lf 954862087250813074) (lf 101717107957911) (lf 1558295504352788506) (lf 3227973)) (node (lf 120409073901723) (lf 95509714816837451367415836) (lf 1941733) (lf 3424633)) (node (lf 1384611) (lf 5973352521) (lf 68727329415253) (lf 102265185058846)))) (node (node (node (node (lf 1138823) (lf 548899) (lf 1138823) (lf 1138823)) (lf 3288670247) (lf 7181262859) (lf 2039929)) (node (node (lf 918820095555379338) (lf 14631329882) (lf 918820095555379338) (lf 918820095555379338)) (lf 105564995944616) (lf 7852433429) (lf 3440927)) (node (lf 12282159239) (lf 101717107974297) (lf 68725718556701) (lf 3211609)) (node (lf 157232243359766) (lf 1581121) (lf 59930565173323) (lf 13087408144))) (node (node (node (lf 2617434119) (lf 16912769148) (lf 2617434119) (lf 2617434119)) (lf 58827026571307) (lf 13758980237) (lf 1121530463204868280)) (node (node (lf 86871083442310) (lf 14630600794) (lf 86871083442310) (lf 86871083442310)) (lf 133603213598867) (lf 14497136790) (lf 3309867)) (node (lf 32437673631771) (lf 1531963) (lf 139103053717661) (lf 3342691)) (node (lf 15100797073) (lf 1728707) (lf 138554371768492) (lf 13087473688))) (node (node (node (lf 900803498022609030) (lf 12214362166) (lf 900803498022609030) (lf 900803498022609030)) (lf 7315234829) (lf 5436416017) (lf 1139544861982818492)) (node (node (lf 12013707411) (lf 16912449637) (lf 12013707411) (lf 12013707411)) (lf 16443187381) (lf 16711884953) (lf 3277117)) (node (lf 87421711769739) (lf 35738222026781) (lf 15101305049) (lf 3482023)) (node (lf 319523) (lf 1876181) (lf 13651113095330339110962) (lf 13087506460))) (node (node (node (lf 10403045515) (lf 15369453626) (lf 10403045515) (lf 10403045515)) (lf 1360112928808026126) (lf 12470512450370236071954) (lf 3375377)) (node (lf 17044108140563) (lf 101167352135830) (lf 120960977617050) (lf 3162439)) (node (lf 8043492070650799079562) (lf 139101174472891) (lf 1908935) (lf 3375485)) (node (lf 1482921) (lf 5973286921) (lf 112434528969722038816768052) (lf 119857371365406)))) (node (node (node (node (lf 1204363) (lf 14631067738) (lf 1204363) (lf 1204363)) (lf 7046832169) (lf 112163810721930) (lf 8121032793)) (node (node (lf 2080514063) (lf 1876163) (lf 2080514063) (lf 2080514063)) (lf 1466419) (lf 14295916693) (lf 3178789)) (node (lf 48932092846103) (lf 136902151184567) (lf 139103322218715) (lf 3490139)) (node (lf 10671579287) (lf 175926222979120) (lf 1630362445917470794) (lf 133050571571216))) (node (node (node (lf 11208302727) (lf 548910) (lf 11208302727) (lf 11208302727)) (lf 90067113590792198824411146) (lf 14832738445) (lf 68726792364093)) (node (node (lf 10035389090457605750792) (lf 15033213024) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3825639475) (lf 66526963769417) (lf 3506479)) (node (lf 50029725442059) (lf 1414163272302936090) (lf 9298167940976811344028) (lf 3342697)) (node (lf 15100780697) (lf 696387) (lf 202317388120144) (lf 15369175064))) (node (node (node (lf 1006739467) (lf 12214640694) (lf 1006739467) (lf 1006739467)) (lf 15906218155) (lf 6510223437) (lf 3195139)) (node (node (lf 12013756563) (lf 16912449642) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 136904298930329) (lf 3408193)) (node (lf 120407060603027) (lf 68723570860077) (lf 13060808269526108487714) (lf 3277173)) (node (lf 1368227) (lf 1646791) (lf 133605898215603) (lf 10469851164))) (node (node (node (lf 13624369291) (lf 138550948364346) (lf 13624369291) (lf 13624369291)) (lf 35737416622121) (lf 133605361361107) (lf 3277077)) (node (lf 10256632912558071889926) (lf 1515577) (lf 53332555817045) (lf 3342663)) (node (lf 33537051025421) (lf 139100906021037) (lf 1859751) (lf 3506557)) (node (lf 1876149) (lf 15638012103) (lf 139104664576213) (lf 10604068894)))) (node (node (node (node (lf 1597587) (lf 1876131) (lf 1597587) (lf 1597587)) (lf 12416524455) (lf 7315497035) (lf 66527500640313)) (node (node (lf 25840603750407) (lf 16241942642) (lf 25840603750407) (lf 25840603750407)) (lf 92487031301390908245950482) (lf 16443482325) (lf 3309861)) (node (lf 12416393367) (lf 136902151184565) (lf 139103053766861) (lf 3375457)) (node (lf 10671595673) (lf 106115490054320) (lf 1941613) (lf 86871619387416))) (node (node (node (lf 13355835527) (lf 827438) (lf 13355835527) (lf 13355835527)) (lf 102266058326154) (lf 183623811153934) (lf 1711436585126035516)) (node (node (lf 1812111379) (lf 136354475212896) (lf 1812111379) (lf 1812111379)) (lf 7852204085) (lf 15101272277) (lf 3326259)) (node (lf 32437673615371) (lf 102816351084699) (lf 1843297) (lf 3506539)) (node (lf 12953264273) (lf 1646787) (lf 1990771) (lf 138548666662936))) (node (node (node (lf 2885804043) (lf 136351656640566) (lf 2885804043) (lf 2885804043)) (lf 12684992653) (lf 123709085524113) (lf 3326211)) (node (lf 1220629) (lf 3691405351) (lf 51133398212635) (lf 3522881)) (node (lf 102815008776339) (lf 35738221912093) (lf 893029) (lf 3252619)) (node (lf 434211) (lf 5436416071) (lf 1099011914909499570) (lf 10603487262))) (node (node (node (lf 42333143965709) (lf 123158187999296) (lf 42333143965709) (lf 42333143965709)) (lf 3288719377) (lf 133605361344659) (lf 3490073)) (node (lf 10268893319) (lf 66524279136281) (lf 51133398294557) (lf 3408207)) (node (lf 10478164998020038606860) (lf 106115557073053) (lf 1908841) (lf 85771570872336)) (node (lf 30239724199943) (lf 15638143177) (lf 9298276040563618513076) (lf 376867))))) (node (node (node (node (node (lf 286727) (lf 12483584058) (lf 286727) (lf 286727)) (lf 12282290311) (lf 7181279307) (lf 991287)) (node (node (lf 95118293049483) (lf 136352327729216) (lf 95118293049483) (lf 95118293049483)) (lf 4362477585) (lf 5704933397) (lf 3522845)) (node (lf 100615985488007) (lf 66524816023577) (lf 68725987057741) (lf 3277139)) (node (lf 8117414155484147122316) (lf 7084401006900703232156) (lf 16712016041) (lf 102264245534736))) (node (node (node (lf 1543626759) (lf 16643981347) (lf 1543626759) (lf 1543626759)) (lf 8560118009301034123400) (lf 14027432139) (lf 136905574121688)) (node (node (lf 87420906365063) (lf 123159932829786) (lf 87420906365063) (lf 87420906365063)) (lf 102816619585683) (lf 14161600663) (lf 3326247)) (node (lf 1269787) (lf 7084382990303170461848) (lf 139103322218701) (lf 3539297)) (node (lf 12953313433) (lf 811075) (lf 110016824868412175078228012) (lf 102264782405656))) (node (node (node (lf 22541666230281) (lf 16912449582) (lf 22541666230281) (lf 22541666230281)) (lf 4094042157) (lf 663629) (lf 139104597409980)) (node (node (lf 3422773267) (lf 16242221170) (lf 3422773267) (lf 3422773267)) (lf 12148170901) (lf 15101272217) (lf 3473723)) (node (lf 85231410240267290920763402) (lf 1548349) (lf 193520556802128) (lf 3375473)) (node (lf 1008893188419813520) (lf 1876169) (lf 64329148424243) (lf 102265050841116))) (node (node (node (lf 9597722763) (lf 119859250413626) (lf 9597722763) (lf 9597722763)) (lf 1360113478899417126) (lf 1728595) (lf 3383707)) (node (lf 954862087519248530) (lf 101717107859607) (lf 121510733439179) (lf 3260741)) (node (lf 120409073868947) (lf 106115557187765) (lf 2007269) (lf 3449251)) (node (lf 1417379) (lf 7047094345) (lf 68727329415221) (lf 105563719991326)))) (node (node (node (node (lf 1204359) (lf 1335363) (lf 1204359) (lf 1204359)) (lf 3825541159) (lf 99740291233316286277107722) (lf 8121131113)) (node (node (lf 1171471) (lf 15033172035) (lf 1171471) (lf 1171471)) (lf 97318323159184) (lf 14564368595) (lf 3473695)) (node (lf 6715326495144419672198) (lf 136901614297269) (lf 105181121517887267174711324) (lf 3359067)) (node (lf 157232243359758) (lf 1441187618913452080) (lf 59930565173291) (lf 119856431841296))) (node (node (node (lf 4764917767) (lf 12214255662) (lf 4764917767) (lf 4764917767)) (lf 58827831894059) (lf 14832771277) (lf 136904768684216)) (node (node (lf 86871016292486) (lf 133055537627226) (lf 86871016292486) (lf 86871016292486)) (lf 6863008549520194945170) (lf 14094483606) (lf 3359023)) (node (lf 50029859676187) (lf 33539064422427) (lf 139103053652125) (lf 3178857)) (node (lf 15101075615) (lf 1859779) (lf 130307430383788) (lf 119856968712216))) (node (node (node (lf 900812294115631238) (lf 13087719478) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686315) (lf 794705) (lf 1139544861982818492)) (node (node (lf 10403111059) (lf 16913309820) (lf 10403111059) (lf 10403111059)) (lf 12685058197) (lf 136904298930389) (lf 3326269)) (node (lf 102815008792731) (lf 68723839311931) (lf 15101272273) (lf 3506545)) (node (lf 352291) (lf 1026937276964864194) (lf 134706483716307) (lf 119857237147676))) (node (node (node (lf 11476787339) (lf 12483117114) (lf 11476787339) (lf 11476787339)) (lf 1450033) (lf 14698586323) (lf 3457297)) (node (lf 17044108140551) (lf 828762948696850582) (lf 120960977551514) (lf 3211591)) (node (lf 8043618171440365453450) (lf 103916399665309) (lf 1908903) (lf 3391869)) (node (lf 1876137) (lf 7047028745) (lf 139104933028083) (lf 123155906297886)))) (node (node (node (node (lf 1335435) (lf 15033172003) (lf 1335435) (lf 1335435)) (lf 3825541129) (lf 119860392116362) (lf 8121032761)) (node (node (lf 3154255887) (lf 868419) (lf 3154255887) (lf 3154255887)) (lf 32439284441139) (lf 14832836821) (lf 3195173)) (node (lf 10330573011789929414664) (lf 101717107875993) (lf 123709890977949) (lf 3539291)) (node (lf 10671579279) (lf 1441187618913452080) (lf 1630362445917470762) (lf 136349106503696))) (node (node (node (lf 13355786375) (lf 1597486) (lf 13355786375) (lf 13355786375)) (lf 90068884532266470469812234) (lf 15906480269) (lf 1711436585663037532)) (node (node (lf 10035389090457605734408) (lf 15369764960) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 4094074931) (lf 53332287234073) (lf 3522863)) (node (lf 50031738724379) (lf 1414162721943142426) (lf 9298167940976811278492) (lf 3359083)) (node (lf 12953297041) (lf 630857) (lf 202317388120112) (lf 10201415704))) (node (node (node (lf 2885787659) (lf 15369420854) (lf 2885787659) (lf 2885787659)) (lf 12685025453) (lf 6510223433) (lf 3227907)) (node (node (lf 14161240211) (lf 136355683172466) (lf 14161240211) (lf 14161240211)) (lf 3825655859) (lf 136903761928345) (lf 3440961)) (node (lf 102814874558603) (lf 68723570860061) (lf 1089996469384528034) (lf 3342709)) (node (lf 1400995) (lf 13490512007) (lf 134156727894226) (lf 133051376877596))) (node (node (node (lf 13624500363) (lf 12885450816) (lf 13624500363) (lf 13624500363)) (lf 3288719401) (lf 16309248211) (lf 3211543)) (node (lf 10268893331) (lf 35737953558569) (lf 53332555817037) (lf 3162443)) (node (lf 51129237069837) (lf 139100906021021) (lf 15235342503) (lf 3539325)) (node (lf 1026919682631073954) (lf 13490512009) (lf 139104664576181) (lf 133051511095326)))) (node (node (node (node (lf 873787397950750854) (lf 868387) (lf 873787397950750854) (lf 873787397950750854)) (lf 12416589993) (lf 6241787981) (lf 13872496542763149099064)) (node (node (lf 2080497671) (lf 16643981379) (lf 2080497671) (lf 2080497671)) (lf 102816619602099) (lf 16443416725) (lf 3326245)) (node (lf 14563877015) (lf 136901614280857) (lf 121510733389981) (lf 3408225)) (node (lf 10671595665) (lf 1597507) (lf 8389501035) (lf 10200834072))) (node (node (node (lf 11208417415) (lf 1876014) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 183623811121166) (lf 139104664527069)) (node (node (lf 5570207763) (lf 138553498501216) (lf 5570207763) (lf 5570207763)) (lf 7852236853) (lf 16711885013) (lf 3473717)) (node (lf 50029859659787) (lf 103366643826858) (lf 53332555800657) (lf 3539307)) (node (lf 15100747921) (lf 1679555) (lf 7852679267) (lf 86871887822876))) (node (node (node (lf 5033287691) (lf 138550679928886) (lf 5033287691) (lf 5033287691)) (lf 15906349229) (lf 123159329734856) (lf 3350935)) (node (lf 15944596496403) (lf 3691405335) (lf 1558296054712647754) (lf 3547567)) (node (lf 120407194820755) (lf 68723839311917) (lf 958565) (lf 3277175)) (node (lf 368681) (lf 5973286983) (lf 133605831098546) (lf 10940039198))) (node (node (node (lf 9887797121270329483274) (lf 12885729344) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 4362477613) (lf 8929206032956583854226) (lf 3522841)) (node (lf 12282175639) (lf 35737953542169) (lf 51133398229021) (lf 3457359)) (node (lf 12684861595) (lf 139101174472877) (lf 8121032777) (lf 86871082516496)) (node (lf 10846928731713944436742) (lf 14564270217) (lf 9150688575524852891828) (lf 1335342))))) (node (node (node (node (node (lf 548871) (lf 12885426211) (lf 548871) (lf 548871)) (lf 819747502366670982) (lf 7181393995) (lf 942135)) (node (node (lf 112711552966797) (lf 138551351017536) (lf 112711552966797) (lf 112711552966797)) (lf 106114751766673) (lf 6241853525) (lf 3359007)) (node (lf 10671546503) (lf 94300641405253634983526424) (lf 53332555702301) (lf 3293523)) (node (lf 1302559) (lf 9298010295745849426076) (lf 15638012073) (lf 105562780467216))) (node (node (node (lf 2617368583) (lf 16644333688) (lf 2617368583) (lf 2617368583)) (lf 1400875) (lf 14832738507) (lf 136905574121656)) (node (node (lf 79174434898054) (lf 14630559834) (lf 79174434898054) (lf 79174434898054)) (lf 133603213631667) (lf 14497235142) (lf 3162411)) (node (lf 17044376608787) (lf 9150418326558640242840) (lf 123709890863261) (lf 3195235)) (node (lf 15100797081) (lf 1630403) (lf 139104127393965) (lf 105563317338136))) (node (node (node (lf 40133852274697) (lf 102266795671606) (lf 40133852274697) (lf 40133852274697)) (lf 7315267629) (lf 6510223433) (lf 139104597278908)) (node (node (lf 5570256915) (lf 16643981413) (lf 5570256915) (lf 5570256915)) (lf 16443154611) (lf 16711885001) (lf 3506491)) (node (lf 85232590957988797898440714) (lf 35738222026805) (lf 193520556769360) (lf 3408241)) (node (lf 1008911880251736216) (lf 1745101) (lf 7718330451) (lf 105563585773596))) (node (node (node (lf 10403029131) (lf 123157785346106) (lf 10403029131) (lf 10403029131)) (lf 1360113478899417102) (lf 63228026200147) (lf 3195149)) (node (lf 954862087519273109) (lf 100617327796375) (lf 121510733439131) (lf 3293509)) (node (lf 120409073868939) (lf 106115557187757) (lf 1908963) (lf 3187075)) (node (lf 1482915) (lf 5436416009) (lf 68727597867061) (lf 10603749406)))) (node (node (node (node (lf 1335431) (lf 1597603) (lf 1335431) (lf 1335431)) (lf 7046766631) (lf 120410282221707) (lf 8121131097)) (node (node (lf 1140973575) (lf 15033983072) (lf 1140973575) (lf 1140973575)) (lf 105564995944592) (lf 14832804051) (lf 3490079)) (node (lf 1253401) (lf 106115288719529) (lf 123709890978005) (lf 3391835)) (node (lf 157232243326990) (lf 175926223011896) (lf 59930564976683) (lf 123154966773776))) (node (node (node (lf 4765048839) (lf 12482723886) (lf 4765048839) (lf 4765048839)) (lf 58827026554891) (lf 15906513101) (lf 2072701)) (node (node (lf 1187857) (lf 136354072559706) (lf 1187857) (lf 1187857)) (lf 8929043885775664726162) (lf 1777753) (lf 3408175)) (node (lf 32437539397651) (lf 1414163272303001642) (lf 9298167940976811344076) (lf 3211625)) (node (lf 10537345169) (lf 598083) (lf 7315726417) (lf 123155503644696))) (node (node (node (lf 900812294652502150) (lf 119858981978166) (lf 900812294652502150) (lf 900812294652502150)) (lf 12684992683) (lf 6510223377) (lf 3162371)) (node (node (lf 12013723795) (lf 16241279082) (lf 12013723795) (lf 12013723795)) (lf 16443220149) (lf 136903762026649) (lf 3350935)) (node (lf 120407194837147) (lf 33539064504349) (lf 123709823844560) (lf 3539313)) (node (lf 417827) (lf 1630279) (lf 134706483716275) (lf 123155772080156))) (node (node (node (lf 13624270987) (lf 133053390143546) (lf 13624270987) (lf 13624270987)) (lf 35737416622125) (lf 16309199059) (lf 3490065)) (node (lf 30238650343447) (lf 101167352037526) (lf 120410617757850) (lf 3260743)) (node (lf 8043618172539877081226) (lf 139100906021045) (lf 15637995687) (lf 3416479)) (node (lf 1482925) (lf 14027399367) (lf 136905641320661) (lf 10604027934)))) (node (node (node (node (lf 1597579) (lf 15033720928) (lf 1597579) (lf 1597579)) (lf 7046897705) (lf 1679437) (lf 8120901689)) (node (node (lf 25840603750411) (lf 1597546) (lf 25840603750411) (lf 25840603750411)) (lf 63225878454323) (lf 16443449557) (lf 3227941)) (node (lf 10330573028832560988180) (lf 136901614297257) (lf 139103053766869) (lf 3244381)) (node (lf 10671546511) (lf 12953559225) (lf 1630362445917274154) (lf 138548129792016))) (node (node (node (lf 10134610055) (lf 14630469678) (lf 10134610055) (lf 10134610055)) (lf 102815948431499) (lf 8707854109071898132620) (lf 1711436585663037500)) (node (node (lf 7674638247921714299016) (lf 15033253984) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852171315) (lf 66526963769369) (lf 3162419)) (node (lf 32437673615379) (lf 103916399648939) (lf 9298154428528259072156) (lf 3391851)) (node (lf 15100780689) (lf 696393) (lf 202317387923504) (lf 133051108442136))) (node (node (node (lf 5033271307) (lf 12214681654) (lf 5033271307) (lf 5033271307)) (lf 11879686285) (lf 6510223377) (lf 3260675)) (node (node (lf 14161436819) (lf 138554706460786) (lf 14161436819) (lf 14161436819)) (lf 3825655847) (lf 9150593986187708924056) (lf 3473729)) (node (lf 120407060603019) (lf 35738221977629) (lf 827491) (lf 3162487)) (node (lf 1466531) (lf 1630343) (lf 134156727894194) (lf 136349911810076))) (node (node (node (lf 7453250302387237781643) (lf 13087801408) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 35737416622097) (lf 14698569875) (lf 3375385)) (node (lf 100615985504407) (lf 35737953558553) (lf 68725987057755) (lf 3195211)) (node (lf 51131384569869) (lf 106115557138589) (lf 1630375) (lf 3383707)) (node (lf 1368103) (lf 14564335817) (lf 139104933028053) (lf 136350046027806)))) (node (node (node (node (lf 1105927) (lf 1335402) (lf 1105927) (lf 1105927)) (lf 15637815465) (lf 5436448781) (lf 136905641238745)) (node (node (lf 3154239495) (lf 16644595832) (lf 3154239495) (lf 3154239495)) (lf 133602945179827) (lf 14564352199) (lf 3162407)) (node (lf 14563877013) (lf 136902151184553) (lf 139103053766813) (lf 3473761)) (node (lf 12953313437) (lf 581699) (lf 7315742797) (lf 10939990040))) (node (node (node (lf 13355901063) (lf 868398) (lf 13355901063) (lf 13355901063)) (lf 3288703019) (lf 183623408467982) (lf 139104664527037)) (node (node (lf 1812127763) (lf 868453) (lf 1812127763) (lf 1812127763)) (lf 93091568025198314593337364) (lf 14564368537) (lf 3211577)) (node (lf 50031738740763) (lf 103366643826842) (lf 1585320401323098192) (lf 3178861)) (node (lf 15101075609) (lf 1745091) (lf 7852679251) (lf 10940022812))) (node (node (node (lf 2885902347) (lf 105565599039546) (lf 2885902347) (lf 2885902347)) (lf 15906218125) (lf 114912656949392) (lf 3482023)) (node (lf 46731190542357) (lf 3691307031) (lf 1558296054712647706) (lf 3178821)) (node (lf 102815008776331) (lf 68723839311901) (lf 1876195) (lf 3309943)) (node (lf 434217) (lf 7047028807) (lf 2007157) (lf 10603577374))) (node (node (node (lf 9887797121271134789642) (lf 15369502784) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 3288702993) (lf 5973385299) (lf 3244315)) (node (lf 100615985488019) (lf 66524816023605) (lf 68725718605853) (lf 3490127)) (node (lf 14832345243) (lf 139101174472861) (lf 8121032745) (lf 10939924496)) (node (lf 100616656707719) (lf 8560262142083443769480) (lf 9298262528114529304756) (lf 12214255651))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12886237248) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1384489) (lf 6107521035) (lf 205616728391734)) (node (node (lf 774704907479523466) (lf 14630469699) (lf 774704907479523466) (lf 774704907479523466)) (lf 106114751733905) (lf 6241820693) (lf 3408159)) (node (lf 12282224791) (lf 106115288719541) (lf 68725987057693) (lf 3342675)) (node (lf 1288046537603203086) (lf 9298023808193998979228) (lf 1117020815994978472) (lf 9664225296))) (node (node (node (lf 4764852231) (lf 16912449571) (lf 4764852231) (lf 4764852231)) (lf 32438747504683) (lf 15906480331) (lf 136905573990584)) (node (node (lf 86871083442314) (lf 15369715802) (lf 86871083442314) (lf 86871083442314)) (lf 133602945163411) (lf 14497235094) (lf 3244331)) (node (lf 17044376608779) (lf 9150449853405299277976) (lf 139103322218653) (lf 3309923)) (node (lf 12953313425) (lf 1663171) (lf 138554371768524) (lf 10201096216))) (node (node (node (lf 110512261177481) (lf 105565330604086) (lf 110512261177481) (lf 110512261177481)) (lf 7315365933) (lf 663625) (lf 139104060407996)) (node (node (lf 5570453523) (lf 16644874360) (lf 5570453523) (lf 5570453523)) (lf 12685090997) (lf 14564270233) (lf 3522875)) (node (lf 87421711769747) (lf 35738222026797) (lf 1585320401323098192) (lf 3457393)) (node (lf 1008911880117485712) (lf 1876173) (lf 7718330419) (lf 10469531676))) (node (node (node (lf 11476770955) (lf 12483076154) (lf 11476770955) (lf 11476770955)) (lf 1360113478899384334) (lf 63228026183699) (lf 3244301)) (node (lf 1237015) (lf 101167352135846) (lf 120960977617098) (lf 3342661)) (node (lf 6862900449933387776138) (lf 106115557187741) (lf 15638225095) (lf 3219847)) (node (lf 1417385) (lf 7047159881) (lf 68727329169461) (lf 13087522846)))) (node (node (node (node (lf 1597575) (lf 14630469667) (lf 1597575) (lf 1597575)) (lf 3825606697) (lf 119860459299010) (lf 8121131065)) (node (node (lf 25840603766799) (lf 1876035) (lf 25840603766799) (lf 25840603766799)) (lf 105564995911824) (lf 16443416787) (lf 3522847)) (node (lf 48929945346057) (lf 106115288719513) (lf 123709890977997) (lf 3473755)) (node (lf 1288046537603203086) (lf 175926223011888) (lf 58830516477995) (lf 9664544784))) (node (node (node (lf 10134560903) (lf 12885426222) (lf 10134560903) (lf 10134560903)) (lf 58827831861259) (lf 15906611405) (lf 68727329366077)) (node (node (lf 10035389090457605750796) (lf 138553095848026) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 8929061900174174208146) (lf 53332287332377) (lf 3457327)) (node (lf 50029725442067) (lf 1414163272303001626) (lf 8265136760400524181660) (lf 3309929)) (node (lf 12953297049) (lf 630851) (lf 7315529777) (lf 10201374744))) (node (node (node (lf 1138699) (lf 123157516910646) (lf 1138699) (lf 1138699)) (lf 11611234445) (lf 663569) (lf 3187075)) (node (node (lf 14161207443) (lf 16643981418) (lf 14161207443) (lf 14161207443)) (lf 9002857885867424759956) (lf 136904298930377) (lf 3375425)) (node (lf 102814874558611) (lf 68723570860085) (lf 1859683) (lf 3539315)) (node (lf 811043) (lf 1468213065706651654) (lf 134706483585203) (lf 15369207836))) (node (node (node (lf 11476885643) (lf 136351925076026) (lf 11476885643) (lf 11476885643)) (lf 3288719405) (lf 14295916691) (lf 3522833)) (node (lf 30238650327047) (lf 100617260679318) (lf 1810525) (lf 3293511)) (node (lf 1286173) (lf 103916399599773) (lf 1859783) (lf 3473789)) (node (lf 1876141) (lf 14564270279) (lf 136905641320629) (lf 15369224222)))) (node (node (node (node (lf 1335443) (lf 1876003) (lf 1335443) (lf 1335443)) (lf 11879653543) (lf 6241755211) (lf 66528306077785)) (node (node (lf 2080497675) (lf 16241279043) (lf 2080497675) (lf 2080497675)) (lf 63225878437907) (lf 14564368533) (lf 3260709)) (node (lf 10330573028832560988168) (lf 136901614297241) (lf 121510733455517) (lf 3318163)) (node (lf 87421510402190) (lf 12953526449) (lf 1630361895557480490) (lf 85772107743256))) (node (node (node (lf 11208351879) (lf 15033172014) (lf 11208351879) (lf 11208351879)) (lf 94569476931722) (lf 183623811153990) (lf 1711436585662906428)) (node (node (lf 1543675923) (lf 133055940280416) (lf 1543675923) (lf 1543675923)) (lf 4094107701) (lf 12691900403601361141784) (lf 3309875)) (node (lf 50029859659795) (lf 103916399648923) (lf 9298167940976408625308) (lf 3457387)) (node (lf 15101075613) (lf 11953940565911115726914) (lf 202317119488048) (lf 136349643374616))) (node (node (node (lf 1812062219) (lf 133053121708086) (lf 1812062219) (lf 1812062219)) (lf 15906250925) (lf 123709085556881) (lf 3293443)) (node (node (lf 7748434236364146507923) (lf 138555109113976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3825655831) (lf 1794139) (lf 3506497)) (node (lf 120409073885339) (lf 68723839311925) (lf 860261) (lf 3211639)) (node (lf 1859747) (lf 1646665) (lf 134156727763122) (lf 138548935098396))) (node (node (node (lf 1155085) (lf 119859653066816) (lf 1155085) (lf 1155085)) (lf 4362477615) (lf 16309182611) (lf 3424537)) (node (lf 10671562903) (lf 66524816023607) (lf 53332555816989) (lf 3359055)) (node (lf 10478164998020038606868) (lf 139101174472885) (lf 127558517047462) (lf 83572547584016)) (node (lf 30239724216359) (lf 15638077641) (lf 139104933028021) (lf 138549069316126)))) (node (node (node (node (lf 1006706695) (lf 16241279011) (lf 1006706695) (lf 1006706695)) (lf 12416524425) (lf 7315628109) (lf 136905641107641)) (node (node (lf 3154370575) (lf 16912449603) (lf 3154370575) (lf 3154370575)) (lf 133603213615283) (lf 14564352151) (lf 3211559)) (node (lf 14564139161) (lf 136902151184537) (lf 139103322218709) (lf 3490145)) (node (lf 15100797085) (lf 614467) (lf 7315742765) (lf 10200924184))) (node (node (node (lf 13356032135) (lf 16241279022) (lf 13356032135) (lf 13356032135)) (lf 4094009387) (lf 1712209) (lf 139104664395965)) (node (node (lf 3422740499) (lf 1876074) (lf 3422740499) (lf 3422740499)) (lf 12416622771) (lf 15101272265) (lf 3359035)) (node (lf 50031738707987) (lf 103366643761306) (lf 1585320401323098192) (lf 3244397)) (node (lf 15101075601) (lf 1679561) (lf 7852679219) (lf 10469359644))) (node (node (node (lf 5033385995) (lf 12482797626) (lf 5033385995) (lf 5033385995)) (lf 8707709976289488486540) (lf 123159329734800) (lf 3514795)) (node (lf 10182981059645553156114) (lf 101717107957927) (lf 1558296054712582170) (lf 3195205)) (node (lf 120407194820747) (lf 68723570810909) (lf 1908965) (lf 3342711)) (node (lf 10773348927599370633250) (lf 4899528713) (lf 68727597867123) (lf 100066161770526))) (node (node (node (lf 95117487743115) (lf 12885770304) (lf 95117487743115) (lf 95117487743115)) (lf 4362477609) (lf 6241820755) (lf 3391773)) (node (lf 10671546515) (lf 35737953443865) (lf 68725987057749) (lf 3539279)) (node (lf 12684861589) (lf 139100905971869) (lf 13282196222757233557544) (lf 9664053264)) (node (lf 12282306727) (lf 1663051) (lf 9298276040562678857908) (lf 12215148598))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20da46cc4730949 0x168a46dc78d04f2 0xa0c41748dd8ab2 0x9dc3c248df84f2) (w 0x10da470c8df0efe 0x23c13248e38896 0x239e3ba868491cb 0x1dd436748e98d9e)) (q (w 0x23b6474838e91d7 0xcf2477c13d0311 0x198436c48f18196 0x1b5a47ac39111e7) (w 0x23de34683910cbe 0x21923b0c7630ec1 0xfd426a48f9827a 0x23f626383ca91f7))) (q (q (w 0x1c6247fc7750d55 0x240e0c6890191ce 0x24042a249058a8a 0x1afe3ba86be920f) (w 0x1aaa484c9070311 0xbc417446ab91d6 0x243623984e69217 0x1a3a487c7750e85)) (q (w 0x4f40c589118cc2 0x24563ac873e9227 0x245e0ef85a30d2a 0xedc2d189150dc1) (w 0x19b6390866c8b47 0x89419f49158e96 0x246e47f87429233 0x1a2a48ec2770721)))) (q (q (q (w 0x151248fc6af0e92 0x3e4254492188aa 0x249609e818a9247 0x1f84493c22b04c9) (w 0x18642db49298fba 0x1c643a183910a8a 0xaa400d46198d9e 0x1d9435a492b83aa)) (q (w 0x1ad60ef82990d22 0xe2a496c107032d 0xb242ff492f8696 0x24ce2ba84a89263) (w 0x63249ac91f0315 0xafc155493781da 0x93412886429273 0x24f635f86ce9277))) (q (q (w 0x21dc43c85111109 0x19743578266927f 0x250e0c6868b1283 0x175a4a2c4c90c55) (w 0x23a40c649478bd6 0xd9c4384949871e 0xdcc42e494b910a 0x1c6a4a5c94b06fa)) (q (w 0x150c4a6c76b0eda 0x25463318768929f 0x1b5c4a9c7210e3d 0xe3c4abc54312ab) (w 0x1bee3a486fa92b3 0x1ac437ec7210df9 0x2576480854292b7 0x257e3b5876d0da1))))) (q (q (q (q (w 0x1c7c32f86d7071d 0x5440aa801a92c3 0x25963ba870a92c7 0x197c36249678e32) (w 0x25ae3b686c092d3 0x25a4388496d8d0e 0x200c4b1886292d3 0x204400d496390c2)) (q (w 0x53c0a988119112 0x1da24b1c96302ae 0x228400d496f92ca 0x201c00d48a19052) (w 0x223400d480790ea 0x200c00d4815902a 0x147c1e5480390c2 0x12f447e49718a46))) (q (q (w 0x1abe32e86ae91fb 0x190a4a0c9410da9 0x7c42b085630706 0x640b3497383de) (w 0x206400d4975802a 0xe9c1d484e69033 0x25e6148832e92ef 0x25ee2b085630c81)) (q (w 0x1d32342c90f0d09 0x1b644bec5b70cc2 0x212c3ff801a8db3 0x25fe33086b28fff) (w 0x1daa4c0c5190795 0x197c34649838eda 0x1a3626486268cbf 0x213c43c82f71171)))) (q (q (q (w 0x1af43b38692930b 0xc5c17446bd83be 0x262636e83b6930f 0x262e2b085630c85) (w 0x20a6465882903e5 0x26363ef86030fe9 0x196e0ef865b0d35 0xbba34dc5eb0c4d)) (q (w 0x92c19d498f9266 0x17524c8c3650732 0x26562ae89938ac6 0xcea4cbc3690679) (w 0xd024ccc33d00de 0x23fc38c499b80d6 0x129a4cfc267133b 0x75417749a188ea))) (q (q (w 0x56440849a383a2 0x12aa4d2c16102ba 0x10ea4d3c3a50752 0x1b3c4d4c6630dee) (w 0x26a64d487189357 0x26b642386031105 0x213c4d7c6031171 0x26ce2f585d49363)) (q (w 0xe3a4a8c9510ded 0x1dd437b49b59282 0x1c324dcc719136f 0x17ac31149bb8eda) (w 0x26fe37d868a937b 0xd243eb49c18876 0xd2443649c38696 0xd7442149c58fa6)))))) (q (q (q (q (q (w 0x23dc0c649c78f7e 0xc1635e83049393 0x1af63fd88330035 0x1fee4d389a30035) (w 0x38a4d1c6fb0875 0x158c2e940e38586 0xa6c19d49cb8aba 0x158c31249cd86c6)) (q (w 0x19743a349cf8abe 0x22ec27e88a293a3 0x1dd439949d38f9a 0xd4c11583308eeb) (w 0x79c0f6832493ab 0x276613a839093af 0x1cca4edc9410721 0x257c1c6473391d6))) (q (q (w 0xafc163833c93bb 0x2786367838c93bf 0x1a444f1c7650c99 0x9a24f2c1df000e) (w 0x1aac1c749e78456 0x193400349e984ca 0x260c3a2464d8c9e 0x27ae0ad88148c9f)) (q (w 0x1b06360876d0d59 0x1eda4f6c3430719 0xcc24f7c2f505ee 0x8ac42049f1927a) (w 0x58427449f390de 0x27de1a1891893eb 0x1da2330c6610d8d 0x141c31946c78d7e)))) (q (q (q (w 0x1bde48786f693f3 0x19763a3865d0da9 0x27ee2da890f8722 0x139c4c0c5151301) (w 0x27fe24a85fa93fb 0x1cda500c16309d1 0x28163618a038e92 0x281e32382cd0c81)) (q (w 0xcc2504c22b0b29 0x282e2ca8a05940a 0x191a39ac76d0e69 0x246c1324a0d8b32) (w 0x283e24c86469237 0x28461d383a909d9 0x1c0636e87650e01 0x16d2379c7650de5))) (q (q (w 0x166c31c4a1384d6 0x285e1128340942b 0x13b217cc2f91105 0x166c2da4a1988e6) (w 0x287628783ca9437 0x12aa50fc3530f89 0xf2a510c03b007e 0xfec1e54a238926)) (q (w 0x12fc1e54a25892a 0x94c1c14a278972 0x28ae26783ca9453 0x2172516c1e7064d) (w 0xb242fe4a2f8456 0x2872518c6230c56 0x79c1464a338a1a 0x1774311428d851e))))) (q (q (q (q (w 0x15e4315428f8af2 0xc8a51bc2f1146b 0x25f43594a39857e 0x1ea43ce801a8d67) (w 0x198c3b486388f3b 0x1c4f186dc8cc7 0x11402086dd876e 0x45408b80dd01b6)) (q (w 0x18fc16685fe92fb 0x7860f0801a93c7 0x28ee31185631461 0xd0251ec2a505dd) (w 0xd9419f4a3f854a 0x290e1a186469483 0x1502522c4950c81 0xf14299496192c2))) (q (q (w 0x1c843a545318a62 0x1d2e23984a68a67 0x174a491c8fd1245 0x11c42748a478932) (w 0x188c11086269493 0x293604787809497 0x293e21584310169 0x29460c489010a81)) (q (w 0x294e273812309de 0x13a252ac4731432 0x59a52bc4ed084a 0x176a52cc0d1066e) (w 0x1db43434a5b854a 0x100420386dc94bb 0x297e26084a6880f 0x1042530c25b0c81)))) (q (q (q (w 0x298e27484e700e2 0x17ea532c35d0719 0x1172533c2c50b9e 0xf141e0854d036a) (w 0x198e331870a94d3 0x26e429e4a6b89b6 0x29be2258a6d8872 0x132538c59b0b21)) (q (w 0x87c1f9c03307e6 0x1c3652e870c94e7 0x297609e84df11de 0x137a515c4cb1455) (w 0x1c3a53ac4050256 0x165c26d87370e92 0x241c0c54737880a 0x29de0948188920f))) (q (q (w 0x150253cc4f509bd 0x29f626e8a7b92ce 0x1c7a53fc8e10721 0x9fc2d945338a66) (w 0x2a0615285d48e3f 0x10da38fc57d0e3d 0x632541c5451372 0x16c2542c439137e)) (q (w 0x11142a24a878896 0x2a2625a8540888b 0x1db4545c71b0a81 0xdcc3df476b8ed6) (w 0x150429985b0951b 0x1b9e37383b6951f 0x1efa548c1230311 0x24040c44a9389fa))))))) (q (q (q (q (q (q (w 0x2a5e4798a64952b 0x2a66252803d094d 0x2a4254dc353065d 0x1bdc2d84a919202) (w 0x150a54ec44b11c6 0x24040c54a9f8896 0x2a8e25685409543 0x1532552c44b0b69)) (q (w 0x259c2a14aa78982 0x253e4a786389553 0x1d1c3a4871d0a85 0x1512556c5b11557) (w 0x16c43a387490e3a 0x10bc216854c8e8f 0x20ba558c3cb155f 0x1e7a559c77f037e))) (q (q (w 0xc341734ab58376 0x2ae609e8a7c956f 0xeda55dc0cf05d1 0x29ec26d46e18dc2) (w 0x2afe3058632957b 0x18342d8864f0c65 0x183c31a4ac18c22 0x2b162f586409587)) (q (w 0x20ba563c13d0665 0x2b260cf81ab138e 0x1dfa565c19f0f7d 0x2b3e2278acd836a) (w 0x1352568c13d09bd 0x2b4e25284ab01f6 0x174a372c6e5076d 0xb142ff4ad58a9e)))) (q (q (q (w 0xe3256bc5d30bb6 0x19741c74ad98606 0x39c347818c95b7 0x26e42a1468f8db6) (w 0x20b256fc43915bb 0x2a3609e812b151a 0x1512380c701076d 0x1c843884ae19352)) (q (w 0x2b8e0b284ec8e23 0x1c2a572c4ef0a85 0x23ae1c6870b91d6 0x1902573c5150c81) (w 0x48c26e4ae98a3e 0x2bb64b8864095d7 0x10ea577c0910315 0xbd41c84af1879a))) (q (q (w 0x2444e0818a95e7 0x2bd618886269383 0xaba071c0c901c5 0x74410242af83aa) (w 0x17ee2b185fa840b 0x154a2fec5630bf9 0x754156455383ae 0x11ee1d4847a855b)) (q (w 0x17e211bc1d3046d 0x75415545f98ac6 0x24c62b189308557 0x8e22ffc5630bfd) (w 0x15842d5423983a6 0x10461d384108b57 0x104a207c3a7081d 0x157c2c34413874e))))) (q (q (q (q (w 0x169e2b085a68b0f 0x24e22d4c5610b51 0xe24470493983aa 0x28962b18a2495ef) (w 0x299a4ffc56313fd 0x12644f14a678ac6 0xf3e1ce83ce93c7 0x8ca205c39f0815)) (q (w 0x155c2bf42338396 0x17a62ad85e88aff 0x11a214cc1cd0531 0x72c11844698742) (w 0x7ee0e481fa8463 0x1ad22a8c1cf0aa1 0x148453446b5839a 0x101e1cf840694d3))) (q (q (w 0x1a32bc657000d 0x194400346598cb2 0x194e32980068ca3 0x77a003c655000d) (w 0x1a4c0ef46558d22 0x1a4e34a81de8d23 0x77a34ac69703bd 0x1aec15e41df8d32)) (q (w 0x1a5e36f83b6857b 0x181a1dbc6e3076d 0x1d5c30346998eb6 0x1b7e3ae86068d77) (w 0x181a371c75f0c0d 0x1db433f46078eaa 0x19de3b186768cff 0x19e2335c7490cd5)))) (q (q (q (w 0x1c8434046798e42 0x19be36d866e8d03 0x1a0a33dc6db0cf5 0x1d9437446838db6) (w 0x1a763b2869c8db7 0x181a352c7650d49 0x1d9c39246078eca 0x19963b386648dd3)) (q (w 0x194237ac7670de9 0x1d9c34846518ece 0x1a5e3b386968d23 0x1a4a329c7590ca5) (w 0x1d6437046938eb2 0x1bb63a086ec8dc3 0x1a52003c741000d 0x1d041db46958e82))) (q (q (w 0x1bbe38b86ee876f 0x195a382c7170e09 0x1c5c37246578e2e 0x1a8e36686a28dcb) (w 0x1b2a35cc6cd0d71 0x1b3432c46cb8d9a 0x7460e8801a8cb3 0x6a0f2c1e50035)) (q (w 0x74c00d41d783ae 0x7560ea801a83a7 0x6a0f1c1e30035 0x1f6c00d46cd9016) (w 0x1c86410801a8e2f 0x6a392c7bd0035 0x207400d4741904a 0x6e3be801a8e93)))))) (q (q (q (q (q (w 0x7ca006c00d03e5 0x5c0f940138026 0x7ce40681f2802f 0x15462aa83a30aa1) (w 0x154a3aac8911031 0x123c53345538aba 0x1d662b189e28eaf 0x1b320ebc3ab03ad)) (q (w 0x22440f946cd8736 0x1c5e3f3871683e7 0x1c92390c8990e41 0x22743a047258f92) (w 0x1d2644a87488e83 0x75200dc7890035 0x1be23adc0d507aa 0x25ac197475d9376))) (q (q (w 0x1d8e0998a9a8ebf 0x7523b2c2e11271 0xe323b3c013001a 0xc0c1c8476d8692) (w 0x1e2603782368efb 0xd0419e824d046d 0x1f6e00880d30f7b 0x1652405c8f3071d)) (q (w 0x19742da480d8656 0x1d7c3434819871e 0x20762468a468ebf 0x20862ea848f0bb5) (w 0x10f4412c9bf0315 0x1efc048812b1123 0x278e0df81b70efe 0x2074523c56f0949)))) (q (q (q (w 0x291a533c493091a 0x20ec1e58a478972 0x23bc3ee4a9b9066 0x20ac1528107105a) (w 0x10dc37f89110c06 0x129425383cd01ce 0x21045318835080a 0x12542a6843f0bda)) (q (w 0x2a6c2e9882114ce 0x20f4419883b0796 0x2a6e38684e094cf 0x2be6322825b0b55) (w 0x11b45334ae995d2 0x299e419883b0796 0x196a57dc14b0679 0x271c1c74afd86b6))) (q (q (w 0x25bc26f4aff91c2 0xd4c27e81330c72 0x2b6e1a58ada9603 0x2b52581c4fd14e9) (w 0x2b56270859108c6 0x113c582c9d10b69 0x1dfc470876f160f 0x6ac56481a90c72)) (q (w 0x67c5498ac98c5a 0x2441ae8ab29527 0x24443b4818b0c72 0x4ac53a871312ca) (w 0x13bc2cd8ac90fba 0x237a559c5250f7e 0x2c0c2da87bf036e 0x1be44db89bb0e86))))) (q (q (q (q (w 0x2a4c3ee80910872 0x10fc22b877f0b36 0x237e2028ab30a9a 0x271c27e866314e9) (w 0x27ea331c62d0f7e 0x1dfc4708303089e 0x20bc0d881b50f3e 0x20f446f8a6693f7)) (q (w 0x2a4e56787be91bf 0x176a564c0911599 0x19643944acd8a9e 0x25c0748b098aa2) (w 0x62c0c48a710136 0x1c4c38789111406 0x101427e812b14ea 0x89451f882a9617))) (q (q (w 0x62c2ca86030246 0x1bfc37c89110e6a 0x1bfa586c0910872 0x2c3421c882d1226) (w 0x2b3c0da877f0122 0x130c3cf8b0b0f7e 0x16e43fc88311082 0x130441e84050b36)) (q (w 0x2b3e03582369227 0xd74585c44f1031 0x6a4417877f11c2 0x20f42cd8b0d8356) (w 0x2c3e46f89130fba 0x2b2a588c64f0c69 0x237c48987dd161e 0x1f74331882e91bf)))) (q (q (q (w 0x5c00686bc8cc7 0x118c2eb49138026 0x1e22587c2911597 0x2c4e19e833b0b4a) (w 0x2c5e2918b158c8e 0x244412c8250871 0x12a258dca8d1633 0x180c1e6882b020e)) (q (w 0xe3c36789b7086e 0x1f740d5882f11c2 0x152c1a1877f1636 0x115c2168647080a) (w 0x2104291883d087e 0x152e53388df1086 0x2c6e048844f1049 0x1dfc3df8b1d8256))) (q (q (w 0x6ac0df81b70fba 0x15ec36e4b1f880a 0x25c01180e908fe 0x62426f84e10c36) (w 0x239c4b287610316 0x2a341c686cf0da6 0x2bb432385dd0686 0x20c441c883b1066)) (q (w 0x210c29184150ff2 0x2c861818a6711be 0x1b3c4b2877515a9 0x16641a1863d071a) (w 0x2c5e1528b1695ab 0x2b3614884631599 0x1dd419784e10b22 0xe3436786bf12ca)))))))) (q (q (q (q (q (q (q (w 0x20ac58b882d0692 0x1efc0958ad50c06 0x1014590859913f6 0x2c7c4178303095a) (w 0x130c3cf8841107a 0x299c291854b0a9a 0x138256ac8df1086 0x12ac0cb84630246)) (q (w 0x10dc21c83cd0116 0x180c4158107089e 0xe4436789b712ca 0x1f740d4877f11c2) (w 0x20bc181840515aa 0x1e7c420883d163e 0x148c2a5854d0986 0x152e46f884314ce))) (q (q (w 0x2b1456ac42d154d 0x237c42185230a96 0x3f4174454b94ce 0xa4448548df854e) (w 0x2c5e2cd8b009217 0x191a58fc7350b21 0x108c4864b2186d2 0x152c41a850f1647)) (q (w 0xffc58d4b2594ce 0x295c593c4e70246 0x6ac3bf87dd08e6 0x1efa594c50f037e) (w 0x29c44fd873b152e 0x2b5c2a7882f0b36 0x210441e883b1086 0xf342d68436952f)))) (q (q (q (w 0x39c2a784ab0b22 0x1f7452c81890bb6 0xf5435e45ad8246 0x16b40c8815b0956) (w 0x26dc3ba87610c36 0xe3436786d311ce 0x191c2ee834302f6 0x10342138a9715da)) (q (w 0x295c273830307fe 0x20bc26184730f3e 0x20cc2a684ad1652 0x143c1e2883d1076) (w 0x2104533854b106a 0x2c343df45ad964a 0x2c8c553461b833e 0x20d42d686d38a1e))) (q (q (w 0x12aa2a5ca670a96 0xf5425545ad88ee 0x299e4c186368ec3 0xe3254bc3cd086d) (w 0x25bc26e4b0d91e6 0x18cc4a884369647 0x18da4a8c59b080a 0x18044204b2592be)) (q (w 0x152c595c83f1653 0x2c7e58f86f8965b 0x29ae2cd840514d5 0x188c597c5690949) (w 0xf2c24c848d0926 0x2cc659688331076 0x18da599c70d09b9 0x2c8e1a981331646))))) (q (q (q (q (w 0xe4a59ac6fb0879 0x13721c9c77311e6 0x170e31b87630b86 0x62459bc8e90719) (w 0x16c437b84369673 0x6a40df86629677 0x284e2cc8a128cc7 0x12a259ec3730c89)) (q (w 0x16642d84b3f81ce 0x32c35e4b418c82 0x1af25a1c4a71532 0x139c27480cb00e2) (w 0x11ac5a2c4a71532 0x2c8e27e8b22968f 0x2d260af815b0d79 0x16c25a5c9830c69))) (q (q (w 0x166c3314b4d8b36 0x2cc42a6845d14d2 0x20cc41d83cb0996 0x2be43204663965a) (w 0x210c57cc5f514d3 0xf2c5968b310cc6 0x20d441e88331076 0x2d3e09184ea8cc7)) (q (w 0x2d1c3314b5187fe 0x20ec1e584cb1662 0x139a265cb2d1066 0x4cc2e1466387fe) (w 0x1b641c845c389fa 0x4ac27e84dc8db3 0x23843be879e965b 0x1df60db81b1105e)))) (q (q (q (w 0x1df2598c2cd0bf5 0xf34255477d836a 0x2d5601c84aa96a7 0x2cc63208b310c8d) (w 0x1c1c1e783b508d1 0x15c06286590de2 0x238c26d84df004e 0x2d664a9854496af)) (q (w 0x20ec4894b5b8dae 0x1c0638084689227 0xf3a5aec40509b5 0x10e44718b5f804e) (w 0x19643784b618896 0x119c02b8b63804e 0x137c471843916c2 0x129a5b2c44b09b6))) (q (q (w 0x14ac1e54b6781ee 0x1efc3238b698a52 0x20ec419812b151a 0x2a345b387dc951b) (w 0x101426d84df08c6 0x23cc37f4a8d907a 0x2d842a88b1e96cf 0x1a5c37286eb0e4e)) (q (w 0x2cc42498a44963f 0x10dc3758b5e948b 0x12c429d86970872 0x2dae2cd863296c3) (w 0x6b441788e10c31 0x12d43df879f035e 0x2db62a1854509ee 0x136c1e684630949)))))) (q (q (q (q (q (w 0x33c23d4b6f91c6 0x2ab25b8c4a9094a 0x2ab622585990c22 0x1e7c2568aa91519) (w 0x2a364218841096a 0x2a345b9c3d10951 0x2ab4301882b01f6 0x210425a879f095a)) (q (w 0x166c41e4a8d8896 0x21045468ac1155b 0x101441e4a8d8896 0x10e45af843696eb) (w 0x10145ab8a6e96bf 0x1c644db8965107a 0x1fe4418844b0a7a 0x2c22546ca8d1652))) (q (q (w 0x164402b8027018a 0x2c2621c84df09b6 0x2d7a5abc9530a81 0x1c0c3758469076a) (w 0x9c06280070ca2 0x10e426f84db00ae 0x1c644db8965086e 0x2dd45b04b778a7a)) (q (w 0x13c427988311072 0x26dc38e8b6c96c3 0x210429d8b610df6 0x11b42e9453b951a) (w 0x2d825b6c49516c3 0x6b43cf4b618be2 0x3ec25441ad8606 0x2dee2f985d496f3)))) (q (q (q (w 0x15ec3a34b7d853a 0x166441e8405163e 0x13cc59488311072 0x210429d8a8d09e2) (w 0x6b4470457b8896 0x1c8c479838f071a 0xd0c1be8545105e 0x210c27788410c8e)) (q (w 0x15ec27b87bf09ea 0x6b6546853b0896 0x10dc02d80230cb1 0x109c208453b8876) (w 0x1b8438a850a8af7 0x11d40aa86bc8a17 0x102a370c4e709d6 0x16e21d843700b6))) (q (q (w 0x1d82205c44b0a89 0x47c17547158212 0x12541f7857309aa 0x4042eb85db0956) (w 0x2d0c38a86bd01a2 0x11cc27384e900e2 0x180c300882b107e 0x20d427785391082)) (q (w 0x11d435e4a8d835a 0x2ca62398b44963f 0x12925a2c65b0e61 0x1dac31b4b7f87a2) (w 0xe344aa85409703 0x166c55f85b09707 0x1c6c4e88983107a 0x2a34225853d0e3a))))) (q (q (q (q (w 0x2a5c5694abf9082 0x139c1df83c507fe 0x1cc51f4a9794c6 0x29dc52a8123105a) (w 0x4043ee86bd0312 0x1efc25580e7020e 0x2a5c4c0851d07a2 0x1c8c38c8911136e)) (q (w 0x2afc421844b0a7a 0x20ac41f84730e2a 0x20ec41986030c02 0x6b441a85391082) (w 0x3ec3a54a55951a 0x180c300882b107e 0x295425684b50f3e 0x6b642081ad106a))) (q (q (w 0x8da52ac3ff0871 0x622546c34106e2 0xcfa54bc0e71222 0xd244b04abf86d2) (w 0x2e1e0ab833c970b 0x15025c4c2cd0bfd 0x16643a34b8b8a0e 0x2e3e1ea84a8971b)) (q (w 0xd0419f82c10559 0x2e4e4ae81889723 0x1f6a5cac0d105d1 0x2bfc41747db81aa) (w 0x2ad44e38ad895ff 0x1df63be882f15fe 0x2ad61e083ed16e1 0x2b661e083d116e1)))) (q (q (q (w 0x2cb40c68ac90f7d 0x118c07381070fba 0x20ac1e884a50952 0x1b3c47389650c06) (w 0x210459488350efa 0x2cac2a584bf1086 0x2dfa3bec1ad106e 0x2ab44fd4ac988e6)) (q (w 0x12fc3be8ac90a6a 0x2cac2a583bf0782 0x6b441b88431082 0x27ee1ff84ea8efb) (w 0x118c34389bb1659 0xfb409584a515de 0x12fc594854d106a 0x2b2429a4aad8a96))) (q (q (w 0x1efc3ee877f155a 0x12fc0db81ab037e 0x2cac2a583bf0782 0x6b441b88430efa) (w 0x2ab615282e68efb 0x152c25f8b291655 0x2bfe0d688371656 0x2a125cbc9bf0871)) (q (w 0x1f7441e8091080a 0x116407381070efe 0xf442a684a9087e 0x152c42086031056) (w 0x20d40d688371656 0x20dc2a584bf15fe 0x622542cb2b035a 0x41c3ee812b1666))))))) (q (q (q (q (q (q (w 0x1294254846301ce 0x2104301882b07a2 0x15242778b2b0a96 0x144441a85270f7e) (w 0x1df40d68837150a 0x146c28b83ca835b 0x2a162ee86248efb 0x262257fc105171d)) (q (w 0x12a2379c05b0de6 0x1bdc2da4b2b87a6 0xc441cc4b338872 0x141c1a9894e9733) (w 0xbb415f82ae929f 0x40c1018b9b85de 0x2e7e2568544973b 0x1af437d8b8f0e3a))) (q (q (w 0xffc045806d0872 0x13a4275819708ea 0x2d240ad8b9c9743 0x20ac0838ba102c2) (w 0x112c41a883f0c0a 0x1efa5d0c7dd106e 0x8c41eb894f0efa 0x1cc435384090afe)) (q (w 0x196c3498a710b26 0x84412185e30b76 0x16c42da86330c72 0x20e441d88330b36) (w 0x274438c87750ff2 0x150c38d89830e3a 0x6b4304844b09de 0x1a9e421883d0813)))) (q (q (q (w 0x2e8e1e884c50951 0x6b4302882b020e 0x20cc5d086a71302 0x1f7441b883f1076) (w 0x22c57846a7906a 0xf2a5d0c1970952 0x2e3a5d2c4c50976 0x13341e54ba78212)) (q (w 0x126451844cd89a6 0x2eae2c08a309753 0x12925d6c31f0c55 0xf2c1e6840d163e) (w 0xffc2bc8581153a 0x20cc5a386e11462 0x43c0c64b1f9076 0xd2c1c6410f8162))) (q (q (w 0x2ec6397857e975f 0x150c2838b1f0f7d 0x112c302882b174e 0x2c7e41f81ad1086) (w 0x2ece254856d05d9 0x16c42bc8b471461 0x112c58f871d13a2 0x13a258fc1ad1076)) (q (w 0x1af423a815182a2 0x2c7a370c6e1081a 0xe3a58fc8430b36 0x198c5414bb58696) (w 0x198e25683cd093a 0x177441783110c49 0x141c31c8633138e 0x15dc10186e10f7e))))) (q (q (q (q (w 0x16c45d285790cc6 0x18144e889831056 0x20cc2a2871d0e36 0x12b40d688431076) (w 0x20fc58f859b0896 0x210c41e88330aa6 0x81258fc837106a 0x15dc01d821905c6)) (q (w 0x10345a142058952 0x2792171c4e709d2 0xac404d8b43852e 0x19841c6818b065e) (w 0x2d0a5dbc8f31222 0x162404d85c9052a 0x167c22588e30876 0x12a407d81c4852b))) (q (q (w 0x1bfc3a78295079a 0x20b413f8129176e 0x244c1bd8371105e 0x191c2ee85f70686) (w 0x16dc2cc859f0c82 0x1fe441888390b62 0x20dc22581ad030a 0x15a425442958f7e)) (q (w 0x244453b80e70b13 0xa540b2874d105a 0x1af4027840d09d6 0x1efc171846308ea) (w 0x16042c183cb0dc2 0x2d1c41d88330af2 0xaba14ac1ad174e 0x128c32382ef06e2)))) (q (q (q (w 0xf2c17185a508ea 0xc5448983d10aea 0x18ac31182c9040a 0x18144158b47052a) (w 0x20f4353883f1076 0x2c7c0d688330aa6 0x112c5cf4295906a 0x15e430e8b408593)) (q (w 0x17dc185862485c7 0x9fc1178bb68b93 0x20b40948331071e 0xd0c1bd8371105e) (w 0x244c11d85a50c8e 0x7fc37087bf0b92 0x198c17185770406 0x2744302882b174a))) (q (q (w 0x1c8c38e88f30cc2 0x20ec419844b0592 0x6b43fc88311072 0x20d441f8b1f052a) (w 0x20cc2a986a7106e 0x102441f4295907a 0x18aa171c843107a 0x1a9e1e88409840a)) (q (w 0x14645d286e18b02 0x154c14a82e31302 0x20d40d6883b1066 0xdb43224295906e) (w 0x34415642e38bee 0x28c23a7c33b067e 0x1f72416c3c107ee 0x1d344888aef0c36)))))) (q (q (q (q (q (w 0x13ac2bc81230b62 0x115c2118a310efe 0x20ec41684cb078a 0x166c0d6854d087e) (w 0xa5441a8843107a 0x143c5d584ca8c37 0xa5441a861b0a1a 0x2e3a30dc83b035a)) (q (w 0x244a58fcb490322 0xc441bd862b0b06 0x20ac25480fb0382 0x1f744e08605079a) (w 0x17dc091817b163e 0x1dfc320864709d6 0x20fc22b842d0846 0x14440d6854d087e))) (q (q (w 0x2c7e14a88350c36 0x132c1fb83ed0811 0x14442a68553163e 0xa540d688330c36) (w 0x6b414a84c1106a 0xfde15182ee852b 0xa3c2d8461b8202 0x260c38e89d10c66)) (q (w 0xc2c313428f8e36 0x2d0616685fc963f 0x18aa5a1c5f50c45 0x2d262c18b47862a) (w 0x2ede1e083c50995 0x16da5dcc96909b9 0x29fc4174adb95b6 0x2eee147854294ff)))) (q (q (q (w 0x2efe2258bbd8b36 0xa5427a883d035a 0x244a5e0c8371086 0x2dc21bfc37f0702) (w 0x4f41184bc38bea 0x20c2d54bc58fba 0x11bc1e286bd0306 0x12945b88ba70922)) (q (w 0x16442e284e10246 0xf343a189650eea 0x135c2cc8a9d0b62 0x1814415883d080a) (w 0xdfc323844b107e 0x15e427784f70f7e 0x2aa45b7446f8b06 0x112c237849195ba))) (q (q (w 0x20dc14a883d080a 0x191a237c1ad1782 0x2b641e58a9d8b4a 0x17dc5a4837f1226) (w 0x1814311882b0bea 0x20ec27784f70f7e 0x20cc14a84d7107e 0x11bc0d68bc1106e)) (q (w 0x1246225849088df 0x2f0641e8add880a 0x11be2378837052a 0x2cea549c4fd1525) (w 0x2dc455383cd087e 0x132c2bc859b1566 0x135c41d8bab1462 0x6b414a883d080a))))) (q (q (q (q (w 0x2ace421846f176e 0x23840d589e30fb9 0x10dc4db87430b6e 0x2dc421f8457079a) (w 0x16042658971154e 0x135c41d88330af2 0x2edc14a883d080a 0x278e0d68ab308de)) (q (w 0x10dc47088f50dfd 0xf34553843f08ae 0x8142658971105e 0x18144158ad90622) (w 0x20ec4f1862b05e2 0x20cc2a984d7107e 0x11bc14a883d080a 0x37a237cab3035a))) (q (q (w 0x4ac08b8113056e 0xf7c07381070fba 0x12ac31b86711312 0x119423380070c9a) (w 0x9c02b84630b7a 0x10e453c84db079a 0x26dc4b28983086e 0x1c8c38c871b0cf6)) (q (w 0x1fe441888390a7a 0x20fc302882b09ea 0x1e7c2258b75095a 0x20cc5d284c9082a) (w 0x6b423782951076 0x1aa40838bc4800f 0x171432b84ab0b2e 0x9c02b846308ce)))) (q (q (q (w 0x10dc26f84db079a 0x1c644db89650eea 0x29bc547853d0b3e 0x181441587f91062) (w 0x2e3432540df8896 0x13bc27b87bf06fe 0x160c225883d01be 0x12b414a85790c3a)) (q (w 0x20fc41b80071086 0x1382232c46f035a 0xf745b2459f88c6 0x1c644db8965086e) (w 0x1fe4418853d01be 0x15dc1e68a8281bf 0xbb22dec37f03fe 0x244c0ff85770942))) (q (q (w 0x191c32285a50c3e 0x13bc27b87bf0b7a 0x20cc41d8ba5095a 0x20ac25680df0b92) (w 0x20f42a9844b0c0a 0x1c421829508ca 0x6b4237883f106e 0x130414a8b751066)) (q (w 0x1292003c1ad08de 0x17bc58f40df87e2 0x11964ee8636852b 0x188a237c4790bb5) (w 0x112c5bb45bd8b02 0x2a3a338c7f91062 0x2af247ac44b0b36 0x16e4338491388c6))))))))) (q (q (q (q (q (q (q (q (w 0x20f420289e3800e 0x20dc42184f5095a 0x19141bf87be9567 0x160c1bfc4ef09ee) (w 0x2d6c1c646718ce2 0xd0c1be844b105e 0x13bc27b86450f7e 0x19c431289e305e2)) (q (w 0x12b441e84050b72 0x2acc00381ad0bd6 0x13d45df4671906e 0x278e0d6883d1086) (w 0x2ace4db896516dd 0x2f0258fc5990c85 0x278c2f58a4b06fe 0x20dc0d680070ce2))) (q (q (w 0x17a41da857e86ff 0x1a5434887510e5a 0x84415d82430ce3 0x260c2da86330c72) (w 0x14f438e871b13a2 0x16e4225859b11ea 0x23d607681888ea3 0x278e217842709cd)) (q (w 0x18243fc88390ea1 0x1c0d684ad107a 0x20e628c8ac48ea3 0x2e944f187511086) (w 0x6b441d883308e6 0xdfc41a8837000e 0x2cee07384aa8ea3 0x48c25686631212)))) (q (q (q (w 0x5343ee844b09d2 0x141c3df847309d2 0x20d441b80071086 0x198e3a884ef06fe) (w 0x1f7623989e31749 0x1d442778663158a 0x20d40d6883b1066 0x2eea331c00706fe)) (q (w 0x166c2258b2909de 0xcf23a8c83d1086 0x1d440034b65854a 0x37c4c04751835a) (w 0x20ec4198b2908e6 0x198c3a885eb0c46 0x6b4003837f106a 0x112c5a640df906e))) (q (q (w 0x17bc14f85d686ff 0x2e943ee88388cc7 0x37c2c0854a8ea3 0xe623eec1ad000e) (w 0x1bfc21d483386ca 0x25943ba8b08906f 0x25443198769136e 0x20c441e859b080a)) (q (w 0x177442185b90ff2 0x152c26787dd0c46 0x20d40d680df000e 0x20bc4e384648ff3) (w 0x152c2678ac89073 0x37c3fc81ad000e 0x6d40df88388ff3 0x210c3fc844f0efe))))) (q (q (q (q (w 0x18ac17886230bba 0x37c2a584cf0fba 0x29fa3fcc1ad000e 0x20e62a68459036e) (w 0x6dc36a88e11609 0x166c2a6883908b2 0x1f7431582f1107a 0x13bc0d684cf1526)) (q (w 0x37c2a584fd0f7e 0x1fe44218835000e 0x133c3fc84ef1652 0x6b406f80070a96) (w 0x1f76004810a8f7f 0x133c3df85eb0b79 0x6b400380df0a96 0x37e1a985c2800f))) (q (q (w 0x18a20d6caf90795 0x14cc2da45c385e2 0x1fe63be84ea8f7f 0x12aa41cc7570c91) (w 0xf04297483b88c6 0x9ec13f865a907b 0x15e413585b29087 0x288a4a8c6250732)) (q (w 0x40425349c7884a 0x17b42e94a7f88ee 0x11e40b184ec9527 0x2be623b84a69593) (w 0xd02584c2c10555 0xd45c74b298552 0x54623c815096df 0x18aa23cc48b08f5)))) (q (q (q (w 0x16aa5bac5830642 0x14cc2db4b77878a 0x2eae22a8921171b 0x189a4b4c9690661) (w 0x17cc3224bb78bee 0x2f0637e87389777 0x190a5e2c31d0c55 0x18c0434bc784ae)) (q (w 0x2f2e24a85fc9793 0x1efc4904bcd8c4a 0x141c5c047bf88aa 0x2e365c68544979f) (w 0x16da5e8c13309b9 0x33c0e84bd38af2 0x4140cb4bd58076 0x2f6626184a897af))) (q (q (w 0x21625edc1a70f01 0x1b6c1e74bdd8606 0x2f861a4838e97bf 0x2ed25f1c06f03a5) (w 0x216a4abc4f512ae 0xd4c31c4be586ba 0x2fa632e8a1a97cf 0x2e0a5f5c4051099)) (q (w 0x9925f6c4b50606 0x4e432c4bef8d56 0xae431b4bf1826a 0x195a15cc357071a) (w 0xf2a5f9c1370276 0x15345fac5250a42 0x2fe627b8b8497ef 0x9b6136827103bd)))))) (q (q (q (q (q (w 0xd02138c16109d9 0x1ffa5fdc33f0582 0x2ff642980170026 0x14942918be50f81) (w 0x2ffe0ab833e97cb 0x1f7a5fec00d17f9 0xdcc19f4c01833e 0x28762498a1c9807)) (q (w 0x301627580d309cd 0x1ffa150c2a10bb1 0x10e2603c15d02b2 0x214c5fe4c099372) (w 0x302e154833c97fb 0x212c3ff892b08dd 0xa7c2f785d488df 0x185e30b8632981b))) (q (q (w 0x303e1b2836317f9 0x304619f80d10675 0x2752609c27904c9 0x4ac0c54c158266) (w 0x261426487ac982f 0x1b1c50a498585ea 0x13a2363c35313aa 0x2ea43114c199302)) (q (w 0x12945ea84a89753 0x281650285969837 0x99a60ec97f04c9 0x8ac48d4c1f8d66) (w 0x124c274491b9436 0x27c41c74c218796 0x309616083869847 0x752613c4790951)))) (q (q (q (w 0xb141554c29819a 0x176a615c5db0ba6 0xb142ed4c2d88e6 0x2792617c4730ba6) (w 0xaac2ed49e5847e 0x3082618c473185e 0x2fa45da4c2194ae 0x1b041984be98506)) (q (w 0x26164c2884e9867 0xcb24f5c15f13d5 0x3fc3ce46c18d82 0x30de1e883ca986b) (w 0x151e50d85330a8d 0x1914321842f0a5d 0x30ee2ea83371873 0x1e0a61ec5070d8d))) (q (q (w 0x2c442d94c3f84f2 0x18ac31385790bba 0x31064e788c69623 0x2bca352c6a50ca9) (w 0x1aac1314c4384ee 0xfe41f884a8988b 0x194c333807a988f 0xb1c1ca832280f7)) (q (w 0x2d02333c6271496 0x97403a4b418c7e 0xf446104c4984a2 0x312e4d384ab094e) (w 0x129a626c34313d1 0x9d45da4c4f89aa 0x53428e84ea98a3 0x2a36546833c98a7))))) (q (q (q (q (w 0xe6432182570b55 0xb9c0818c2898ab 0xd3c1964c5785da 0x97c00942938526) (w 0x194434f81fa98b3 0x31762f58a8098b7 0x317e049809f0ef5 0x1d1a630c44f0b6d)) (q (w 0x30242a247478896 0x9dc4e44c098896 0x31961ae87cc98c7 0x243a633c0ed1391) (w 0x112c21c490f84ee 0x31ae04f87e298d3 0x8c611886570d51 0x230c009800d0e41))) (q (q (w 0x4c006880298db 0x1d7421c4c6f90d2 0x31be00b8c6e98e3 0x11ea639c15d067d) (w 0x1c5a63ac4e5091a 0x31de3f7800d0026 0x31da37bc6f70871 0x201a63bc7ef002e)) (q (w 0x21f40068013002e 0x1754410893098f3 0x5640ae880698f7 0x31fe163833a98fb) (w 0x8da507ca0f0bf5 0x9442d5493b9276 0xf1424c86471903 0x13bc2754c839276)))) (q (q (q (w 0xafe15f8c7e990b 0x1f5a2fcca0f0bf1 0x16da507c4f509ee 0x13041934aab9556) (w 0x12d43cb4c7f838e 0x12d43d54c878faa 0x26dc21c4c89915a 0x196c39485509917)) (q (w 0x323e2028436991b 0x309a648c4050871 0x1042649ca21007e 0x1c3a64ac4ed14ae) (w 0x2cd626d83cd166a 0x289a64bc1070ff5 0x28c3fd4c99884e 0xcfa64dc1070142))) (q (q (w 0x2940cb4c9d82c2 0x313a650cc29193f 0x313e1df83c508f6 0x283c3e58507115d) (w 0x329624986449947 0x16aa653c5eb0c85 0x17745654ca9885e 0xefc1e085349597)) (q (w 0x274e65189d29957 0x1912656c59b0fe1 0x1efa654c6431952 0x2a640854caf896a) (w 0x11641e54cb1894e 0xefc230445988ae 0x1bc19e445f88be 0x2ffe1b98bfe88c3))))))) (q (q (q (q (q (q (w 0x2ee2659c3690731 0x1c40b34bb98266 0x32de30287de996b 0xb1c3124cb98fe6) (w 0x32f618e86249977 0x32ee2fb8cbb0c95 0x137a65fc4050fd1 0x55c2744cc1880a)) (q (w 0x8841fc85869987 0x77414c42218c42 0x195c35086b703f6 0xcb419880250186) (w 0x23fc35f826304ca 0x30e115838b0d9e 0x1afc13280570661 0xe2c06186cf11fe))) (q (q (w 0x8ac2c940c38456 0x188627a87e883bb 0xf2a35bc4770bb5 0xc444194cc58b02) (w 0x33260d587f4998f 0x1e62665c3110c55 0x3541574ccd896a 0x1172667c2c50b9e)) (q (w 0x1534668c3c1078a 0x2342518cba91462 0xb141734cd3880a 0x335e66782e899ab) (w 0xbb417380cd055d 0x336e2d5864a99b3 0x24b40ae81590ff5 0xfc43154cdd820e)))) (q (q (q (w 0x140fd4cdf894a 0x1cac396869d0d2e 0x162ab820d0afe 0x3386142828717f9) (w 0x36414885dd059d 0x260c0bb832f0c6e 0x3661a9867f12d6 0x2872167c34912b1)) (q (w 0xeac2a9467f897e 0x25661d48bd48aa7 0x31d250ec4991681 0xe9c4e34b4181a6) (w 0x2b9e2f88ae6938f 0x1d6a3b3c0170ecd 0xfd455a475b8752 0x26161c48984956b))) (q (q (w 0x248a5eac4c519bd 0x25dc5314923801e 0x2b5e4e58ad698eb 0x2e72380c3a10e01) (w 0x72c1184b9d8016 0x31fe08f8c7e8463 0x2a2610ca111841 0x1d9a053c0a70012)) (q (w 0x275c41940a983e6 0x275e4348c6e8ecf 0x31be41085ff0ba9 0x59a5aac03516a9) (w 0x11920b3c0090016 0x11343ca4cdf86ba 0x3396183839899c7 0xbb2673c4051601))))) (q (q (q (q (w 0x260c50a4ce9806a 0x67c3e24ceb8e36 0x33be2cd859299db 0x33c600981f303a1) (w 0x33ce3f581bf0ef5 0x153267ac44b089e 0xf041e2848d08ba 0x33e604680b099ef)) (q (w 0x17525a2cb450afd 0xb343124cfb8ae2 0x33fe227878c99fb 0x340631282c505d1) (w 0x3400980170e81 0x3f45ca4d03918e 0x341608389a6972b 0x165a683c40509c1))) (q (q (w 0x123c2534d09880a 0x2e5e2028b969a17 0x1e2419e4187830e 0xd8c0f689cd0f13) (w 0x34362888b20939b 0x31ea687c0fb05d1 0x10146454d11854a 0x34560ff8aac9a27)) (q (w 0x289a68bc1b30f75 0x15e42bb4d198a4a 0x230c2ef88ca9a37 0x177c6364d1d918e) (w 0x4c00b87411142 0x97a68ecd1d001a 0x2c2044c5a70112 0x5c0eb45a7922a)))) (q (q (q (w 0x24562ae800d0026 0x74268fc29b0151 0x123c2fe4d21802e 0x349622787909a47) (w 0x174a364c6950d91 0x11cc54c4d2788e6 0x49c09286589a53 0x34ae6758a9e824b)) (q (w 0x13aa696c0eb0cb1 0x193c50d4d2f82ae 0xdbc68f464f942a 0x347a698c341067e) (w 0xcea699c285050e 0xec1744d35854a 0x31da69bc2a5155a 0x6cc1454d399322))) (q (q (w 0x17e62fc86429a77 0x34f63ab8b410c89 0x12ac4d383ef1445 0x15e46304a23894e) (w 0x3506032825e9a7f 0x17ea6a1c44f1435 0x2dde65485f916ee 0x33a26a2c9e30b55)) (q (w 0xa6c2fe4ce9806e 0x113c3274d47854a 0x2ddc12b85f89a93 0x353613c877a9a97) (w 0x347a6a7c10105d1 0x354617482ed03fe 0x31da6a9c7431435 0x35561b2836303fe)))))) (q (q (q (q (q (w 0x2b2e26e8acb0c6d 0x31dc1868d5505cd 0x332a6aac36506c6 0x4241764d57979a) (w 0x160c5e68b489ab3 0x1fcc18686010fea 0xa941b2836318ee 0x18043fa4bcd86d2)) (q (w 0x2f365e68d549ab7 0xc742c18aa30c55 0x28543b88953131a 0xd0c3f585070fe2) (w 0xda43fb83670f76 0x2f341b2836318ee 0x18945e5862a9547 0xc745e6c5831797))) (q (q (w 0x32f418c89149aab 0xc5448a4cbd8c4a 0x94411b4d5d8616 0x35861b6833c9abf) (w 0x358e03780731431 0x189a6b2c1a90eed 0x41461a4d678646 0x4c00b879c986b)) (q (w 0x35a63d8800d0f62 0x19126b5c7db0bad 0x343a44a6194c2 0x35b645f80170026) (w 0x35be00b800d03a5 0xc44186891518dd 0x24c2028a6c9ae3 0x35ce09487ca94db)))) (q (q (q (w 0x2a126bac18b124a 0x4a43e84a858af2 0x25ac196832f0456 0x18926bbcd750d0e) (w 0x8ac5054d798bd6 0x1e0c27b8a6c9417 0x21ac3e1886510c6 0x35ee20288a294db)) (q (w 0x29726b9c13d1ae5 0xda419d4a5d880a 0x35fe1b486429afb 0x3606422822b10a9) (w 0x1c9440a84f71021 0x3616302884e9b07 0x4c00b800d1029 0x234c30288589b0f))) (q (q (w 0x180430188569b13 0x18043da4d899b12 0x363630088b89b17 0x4f43dd4d8f916e) (w 0x18044564d918266 0x1f0a6cac8ab1b27 0x324442a4d978256 0x99448f89249b33)) (q (w 0x361e4598d869b37 0x22da4cec99d04c9 0x5c6364d9d8c02 0x9944ad843898db) (w 0x367e300886e92b7 0x233a6d0c08f1b35 0x29b26d1c8cd0c02 0x29b63c18539089a))))) (q (q (q (q (w 0x36826d2c08f1249 0x11cc6254da78456 0xfc41fc88d89b53 0xfb41fa88d887e3) (w 0x20742b388d887db 0x28641f883cb138e 0x11cc2748a571422 0x2a7c04f89029b57)) (q (w 0x36b604f843c9207 0xe326d7c277071d 0x8342bf4db185ea 0x36d618882e69b67) (w 0x250a5e2c5831789 0x27c0c64943813e 0x9d404789c89b6f 0x17a435c87529b73))) (q (q (w 0x188a14cc2b50532 0x316215ac5630abe 0x21fa35cc06b00c6 0xa2262cc8d1125e) (w 0x166c0ee42898436 0xea41de8ad69b77 0x8d469a4dbd8756 0xa942eb4dbf86ca)) (q (w 0x370e06684a69b83 0x137a516c1ed1459 0x239c33a496992d2 0x37164bc82ee8ceb) (w 0x2bf26e3c4ff0dc9 0x13fc3734afd86ae 0x12c42224dc98a06 0x371e2818dc6888b)))) (q (q (q (w 0x3362360c6c104c5 0x17946464dcb8b72 0x29241e545df8bbe 0x99401281fa8bcb) (w 0xf9c2a2402584c6 0x14f2229c4530b62 0x112c50d46178c2e 0x29261c786d513a2)) (q (w 0x92646c14f0679 0xe2a6e6c6550d3a 0x1d1447989831586 0xe4c31a438b8e9a) (w 0xe2c2d9860b0c26 0xe4e4ee86348717 0x2a822d1c41f0b45 0x150a4eec5430246))) (q (q (w 0x1bc41e74ac389ea 0x183431b4dcf8cb2 0x1dc430a8b569ba3 0x2e0a3b8c63708ca) (w 0x1dc63b8860f0c1a 0x1dd41988b510b2d 0x4e43264b518d7e 0x17a63a985e896af)) (q (w 0x2b2a3a9c28318c1 0x2a7a565c9831376 0x25b40c74b838e32 0xc643134dd38662) (w 0x11545614dd58bde 0x8c1f086dc9587 0x10740288489016e 0x6242a085430c6e)))))))) (q (q (q (q (q (q (q (w 0x1da40bc81770316 0x1afc340865f12a6 0x4a4283832f0d8a 0x13d45c9405186a6) (w 0x1c3453a4177827a 0x239c3678db087c3 0x13dc5e8441d91ea 0x1a06094832e8913)) (q (w 0xcba6ebc5eb0c89 0x2bba6ecc38d05a6 0xb641964ddb9222 0x16640ee4ddd84c6) (w 0x23fc35f8ddc9bbf 0xb4c16a86c09bbb 0xd2c6ee86cf125e 0x24be09a8b568d83))) (q (q (w 0x99a5abc4f50c6d 0x26043224ddd84d6 0x26404a86569bc3 0x26606a82aa812b) (w 0x16d42d983e30afd 0x15da6f1c243048e 0x247c1324de58aa6 0x13d409e8aca9bcf)) (q (w 0x1a626f4c13d12f2 0x3ac5f843b7876e 0x1a5c38484b69bd7 0xd2c13b8a48896f) (w 0x2926115832c8e13 0x35e46eb83f916d1 0x24c21c4ded8d36 0x37c6202895a9bdf)))) (q (q (q (w 0x18aa6f9c5f71951 0x134e18b858109a6 0x24926fac60b0b65 0x13f45654df7813e) (w 0x28262028a089bf3 0x366a6fdc5f719b1 0x30cc4934d9b813e 0x92403d4c338456)) (q (w 0x3a4075842100a6 0x29dc0bc83310c72 0x244434186611306 0x4a41a987230e36) (w 0x9d4049826480a7 0x5e61a1880a80f7 0xe1a124c1531a61 0xe1e19e8341049a))) (q (q (w 0x516329867d0289 0x10860c6891f04d1 0xd82341cacb0d0d 0x19c0c146c98d92) (w 0x10541e5480b867e 0x299e2ee8a669bfb 0x37fe419824b1481 0xcf2528c12b14a1)) (q (w 0x12646a34e0182fa 0x38162c186249c07 0x1f7a703c0931be1 0x27c6314e09813e) (w 0x27bc5ee87a09c17 0x27bc17c87a497bb 0x7cc0098d6e85f3 0x5c009816893df))))) (q (q (q (q (w 0x383613b89609adf 0x383e1b8836d1b0d 0x384607886510ce5 0xc0417e835903bd) (w 0xc0613b891d071e 0x230a528c4f714a1 0x1e2419d4e139396 0x31b64618c6c8f13)) (q (w 0x385613a809313d1 0x9d43c982f70f01 0x15ea17bc38f071a 0x9dc552457b80e6) (w 0x385e0e882e6954b 0x2a7a70cc0930f09 0x31aa70dcaa50a66 0x112c5554e1d84ee))) (q (q (w 0x29e62028a789557 0x387e3ca84f50f15 0x1fda710c2771555 0xb7413346218c42) (w 0x2472711c6cf11fe 0x2132712ca9f12aa 0x38a64568e278c06 0x38ae46b860310b5)) (q (w 0x13dc716c3e1182d 0x27bc6b783409c5f 0x38ce30187d49c63 0x305a71ac6010f21) (w 0x180446a4e379222 0x38ee30087f29c73 0xbb271ec1ff19b1 0xe440fa8e3f85e2)))) (q (q (q (w 0xd2c6f44e4184ce 0x38cc3e04de992d6 0x390e1488d0e9c67 0x3916004800b02d1) (w 0x35860098d1f1ac1 0x1f4a718c0a91c61 0xd7446b4e478a0e 0x2c0b64e498faa)) (q (w 0x4f4422416d8012 0x385e0ea8e169c97 0x250a726c9f3119d 0x3c2727c2d505ae) (w 0x1b3c6ec40f18ce6 0x19ce34388e712d6 0xc26184829d1a1d 0x37661ce839f1121))) (q (q (w 0x314329867d0285 0x50e38584da818b 0xdfa329c20303ad 0xa7c19e467d8af2) (w 0x2f4e3a18bd29ca3 0x4c00680170e49 0x38161908e049ca7 0x22a272ac51d0c8d)) (q (w 0x268a72bc8d109ea 0x17bc31249a3879a 0x396e2e686249cb3 0x1f12563c22b158d) (w 0x13dc53a4e5d89ee 0x8ac09983309cbf 0x39864eb8d6d1ca6 0x62a731c24b13dd)))))) (q (q (q (q (q (w 0x38dc3894e658252 0x399e04f8e2e9c6f 0x2c72734c09f182d 0xdec7304b1d880a) (w 0x36943c74e618686 0x3992735c86b0fe2 0x21ac3f887d1013e 0x1fa404f8d749cdb)) (q (w 0xddc48a4e6f90c6 0x8ac4674e7186f6 0x257460b4e7390de 0x160c7384e7589ee) (w 0xdec1bb8d029cef 0x7b41bb8ca89cf3 0x99c0c58d4c9cf7 0x22b273ec97f1222))) (q (q (w 0x233c46b87d5182a 0x4a44ea4e7f90de 0x21bc46b87d50fea 0x3a0e60b8e6e9d03) (w 0x1e0c3c7891b0f29 0x1fc433e87f69d0b 0x33fc049891a8cfb 0x38dc5814e878f1a)) (q (w 0x7a40f6828a9c6f 0x3a2e04f87e09d13 0x3a363f0891b0fed 0x240a5accb590d61) (w 0x9e46304e8f8a0e 0x3a0e74187c29d23 0x2114749c60310dd 0x307439185409d2b)))) (q (q (q (w 0x3a5e0fa8222983b 0x1de274cc507153d 0x3a6e13c87830252 0xd4c0c681290ebd) (w 0x3a760ff82e68ebf 0x29da735ce6b1151 0x37dc3cc4e9f81ce 0x2042750c7ab0f46)) (q (w 0x204600b8013001a 0x27c2258129120d 0x39b2751c7970f46 0x1c8c4888e6f080a) (w 0x3a962258c090a8a 0x37dc3c54ea7813e 0x72462d4ea98f06 0x9e42db82670afa))) (q (q (w 0x22b409e886e98b7 0x204645388109d57 0x37dc756c4b510dd 0x1dda750cc891d42) (w 0x150c2268793096a 0x19bc0874eaf8a82 0xc2c5db410f9222 0x3ac64f78d7c976f)) (q (w 0x235a759c19b0f09 0x39b275ac7b9096a 0x1c8c4888d911982 0x3a0a736c71912ca) (w 0x2444741c7e11d16 0x39b626b87231cda 0x1f52756cead0f45 0x13d46714eb78a0e))))) (q (q (q (q (w 0x37da75cc5450a82 0x31da75dc7231222 0x3aec3fb87bb01b2 0x135c5078e831b22) (w 0x36639189110e36 0x283e75784f51d69 0x3ae275bceb711ad 0x3a643cb4a0f941e)) (q (w 0x3ae63008c6c9d33 0x85c10e8aad1aad 0x1f5a75dc30d03d2 0x24c3c54e699cd2) (w 0x3af413c82669d7b 0x1c346604ebf8f16 0x39c4814ec18316 0x3b1662080a89d87))) (q (q (w 0x241662f844b1209 0x38f2763c0a91365 0x39540e14e3d83d2 0x39561cc828504ae) (w 0x191a764c0351479 0x333c0e1851d1a8a 0x79c1cc8ca9050e 0x6244808a9e9a8b)) (q (w 0x139c09184ef1203 0x3b362b885da9d97 0x159472d4ecf9b6a 0x332c2b488d89cb7) (w 0x3b4e2ba84aa9da3 0x12842bb4ed585da 0x3b4430e82e51daf 0x11cc7678e5b1a4e)))) (q (q (q (w 0x3b3676682e69da3 0x14da765cecb09d9 0x12b448281b30926 0x15bc2f24ed98a72) (w 0x31d476c88d907a2 0x30a4765840d00e2 0x39c7688dbd1d9a 0x11cc38a89cb1daa)) (q (w 0x30a65b68ad68bcb 0x15bc498849511b1 0x3b2e2398c7b0bae 0xf442b78b6d09a9) (w 0x3b4617084ab094e 0xc4429c84731d96 0xf1424c8c749db3 0x3b642f24edb9262))) (q (q (w 0x9e448d45e5821a 0x3b7604784551db3 0xe141cc82870385 0x39ba1c2c1e703d2) (w 0x1c8c4888e8311de 0xe6412a81829dbf 0x9641cc425586f2 0x70a12cc285016a)) (q (w 0x964296825584aa 0x23ec1df83c30152 0xfc01884a909aa 0x5b40848ce905da) (w 0x274c76f8a9e8063 0x9e4754416d8a72 0x15145078c889d53 0x112c0c588e70e32))))))) (q (q (q (q (q (q (w 0x60c09181b318be 0x3ad40bb8c889dbf 0x6cc22589051d5a 0x15ac6654ee182da) (w 0xc441748db5093e 0x127c2b582ec9dc7 0x3b8c6678af50c4a 0x2cbc6654ee58622)) (q (w 0x3b9c30e8ed69dcf 0x3b341728e5b0ba6 0x3ba61888ee51daa 0x283c70f8c891241) (w 0x2a2473f4a0f9d5e 0x1a1c473896b0e32 0x39ba544c53913a6 0x2a247508e831572))) (q (q (w 0x2a26086853913a6 0x7b41668d3b19c9 0xb9c2b88c6f0baa 0x4f425a8a7c9573) (w 0x275c7628d3b89ea 0x1d273fc8111052 0x92c296817d084a 0x6cc1cc8edf014e)) (q (w 0x75473f83790106 0x2ae414e80e10062 0x11dc6de810d0a72 0x3ba42318a8908da) (w 0xa1452740318bca 0x3a840c689050116 0xefc391804d1222 0x3b7c277852d153e)))) (q (q (q (w 0x39c08481e30106 0x35c42b8837905de 0x3846de853918f6 0x34ec68140a7860e) (w 0x2ae6408882913ae 0xefc2c38af10aed 0xde429c8edf0a5a 0x1c644db844b18be)) (q (w 0x311c2bb4af1941e 0x20c1e5875b1a77 0x2bc2042c1ef010a 0xb8455c80850366) (w 0x38405385d105be 0x36f40868031060e 0x118c544846d08ee 0x3a12018c5e51dd2))) (q (q (w 0x24141358723021e 0xe6462f844b141e 0x2a40b683790366 0x3b5476680e7053a) (w 0x272c2f28ee9021a 0x2a46b840858062 0x125425240a7860e 0x31ec2eb856f0bfe)) (q (w 0x14e404283071da2 0xc60188ee9021a 0x317c042c44b0875 0x5b62b984aa821f) (w 0x24123adc4950bb1 0x2f141c284ad0366 0xbb40738ee10a72 0x18921c2c30d03fe))))) (q (q (q (q (w 0x3aa41334a89999e 0x283c391897f1222 0xe140184ab998be 0x22ba018c5e5021a) (w 0x1e4a1c2c871027a 0x12d42f2c8cf1dba 0x151a578cead1d6a 0x20c0c14e7f84f2)) (q (w 0xfec254437986f2 0x2ada539c04d14e6 0xf1426a4ab783fe 0x35c61838d709d53) (w 0x3b3e1528ee31d9d 0x32c768c10903ad 0x24541b28dbf067a 0x27347678edf98de))) (q (q (w 0x15c46884ecf854a 0xa941748a3d0622 0x3b42767cecf1dc3 0x2adc7674ed18202) (w 0x3392018c031054a 0x7b414581c306ea 0x2e64135894286eb 0x15ac6ab8625059a)) (q (w 0x3b8e6da81f50622 0x3a3e4688e8f0fa1 0x3ba628381290d8d 0x200c45087490e4a) (w 0x39c0188ee29007 0x295c2068a529dc7 0x3644888e6e94a7 0x294c4e985410e46)))) (q (q (q (w 0x6cc4018015174a 0xc444e7853906ea 0x127c57a84ad03da 0xb041628af50212) (w 0x43477180cd055e 0x340a06cc0e70062 0x391c46a48039d72 0x391e38c840a94a7)) (q (w 0x230a737cdb711ce 0x3a02771cc410c02 0x39bc34384b512d6 0x3a060d98e8f1b6e) (w 0x1e44747c6010f25 0x2bc60868af09dd7 0x2d2776c0e7120a 0x3a047764eef87e6))) (q (q (w 0x355a06cc0d901ce 0x15ac680c3111a02 0x3bb618882ed1d03 0x317c22589a9141d) (w 0x2a422d82589353 0xf4426a83c9078a 0x2ac25584a707e6 0xba4157801101aa)) (q (w 0x3adc02987d484b3 0x21bc44d882311ae 0x116e04f8c0887e7 0xabc08780d516a5) (w 0xdd629c82e906ea 0x2e6c17780d51895 0xe7462d8e3496a7 0x9a4087805d1c9a)))))) (q (q (q (q (q (w 0x200c0f78b5303ea 0x62c0918375060e 0x25fc48889b713a2 0x3ac39187190e3a) (w 0x112c482854501d2 0x3bb41688af118be 0x43e086803101b2 0x2e6c17780d116a5)) (q (w 0x1f4c283805286eb 0x225c436881f11aa 0x3ada029c3f30c02 0x14c54f840b096a) (w 0x36477680ad0366 0x35425540538062 0x7d41e68b9b05de 0x14c0878ab91352))) (q (q (w 0x43401880d91dda 0x21bc2f288d680a7 0x21c411588d081b3 0x1df41eb83ce821f) (w 0x2fc427587d50de2 0x3ac45681230252 0x6346fb818b0876 0x1c8c38c8911136e)) (q (w 0x112c22d854507fe 0x208c463889b013e 0x179610187fa87e7 0xfcc43749a99736) (w 0x2ae621384ea87e7 0x14c578c30d1c79 0xf3441d40538062 0x273614d89cc9077)))) (q (q (q (w 0x2fc668f8d33198d 0xc444e6856b1aad 0x24145f88db518b7 0x355e18889cf01ce) (w 0x355c1888c5b05d9 0x347c69988329aaf 0xb9c4c88cf09067 0x3b8c4e68cf19066)) (q (w 0xcf4548840a9c6b 0xc1c170880306ca 0x241408481011c6a 0xc40298d5701ce) (w 0x25fc6ee83989523 0x15140e1872306ce 0x377629c8c5f0896 0x7d46ee8ee31065))) (q (q (w 0x15da71ac2e905da 0x1fec1ea8b8f0442 0xcfc15182df046a 0x62c0918ee3867a) (w 0x102c3918911013e 0x38d4183880306ca 0x14c6ab85531522 0x36d2548c10d0062)) (q (w 0x2fc618889cf17e2 0x35446abc0e71cdd 0x3bb618681eb03ce 0x33ae2838ceb0a81) (w 0x2a460298eed1521 0x3bc638c844d1915 0x27342fe848f1dcd 0x3bce25683110c4e))))) (q (q (q (q (w 0x258c37d8a5509d5 0x13d475b868b1912 0xca4481818d09de 0x258e225809f1d6a) (w 0x322402784750ff5 0x2a7c28384f5028a 0x26dc48887190316 0x12a41e6843b0dfe)) (q (w 0x39c07480eb094e 0x2e9c04f844b12c6 0x3bcc75a889b1046 0x14c1948031021a) (w 0xc654884b5095a 0x14e0be84e51c89 0x4c0f9800d1a41 0xbb424f85d2828b))) (q (q (w 0x35e434d856b0aca 0x22741f944e58bd6 0x258e2398ed487e7 0x2a252ac40508b5) (w 0xefc1e18c5506f6 0x3b545b08ccf09aa 0x7fc2ba85710952 0x355c17482ed053a)) (q (w 0x1352548c53909ca 0x12ac1f7856f16c2 0x48c73e4b61894e 0x317c2a283790e46) (w 0x315629c844b0386 0x6cc05a808b1d49 0x191c1cb825d18aa 0x3244735425d86f6)))) (q (q (q (w 0x25fc48889b71d7e 0x1c8c38c844b18be 0x13bc29785410366 0x158c1df801304ba) (w 0x29cc2ea84d511f6 0x80c2b881d11266 0x269c18682ef03ea 0xc1c23680e108e6)) (q (w 0x14e41888b6108ee 0x32a41be8ea684bb 0xf2c1e88d3a94e7 0xdec3228643085e) (w 0x17446678a7303de 0x11b4239825d05be 0xc446ab89a716c2 0xc408685391522))) (q (q (w 0x29ce1bd8e5484bb 0x13525e3cbc71951 0xfbe25384ab07de 0x1bbc37d840316bd) (w 0x181c36f868b1312 0x24cc1764c55831a 0x112c62a80e71a43 0x226c46288cf013e)) (q (w 0x12b42dc82d109ca 0xf446fe89889a77 0x2d84254864d08da 0x13c07380e901d6) (w 0x27c22581e318aa 0x233c6818ba714fe 0x227444d8823118a 0xc1c188830d118e)))))))))) (q (q (q (q (w 0x43429c82d11a76 0x12cc25784ad0b72 0x85c1cc4c55896a 0xc462a825c9a77) (w 0x189c2b58dfa84bb 0x15ac5444c559996 0x355c17682e91daa 0x16ac246864a9513)) (q (w 0x313c23d81ed06ee 0x192e06a8ccf055e 0x336e0f6837719b5 0x2a412c80d104a9) (w 0x125c2498cdb055e 0xfbc1e483c5092a 0x80c1748e3d094e 0x2f1c672425585da))) (q (q (w 0x35466782af06ee 0x14e41748a8904aa 0xc46ab825d021a 0x204452a8d6c84ab) (w 0x9a42c781dc84b3 0x1dd422d88cd10da 0x1c64300808b12fe 0x16642a08c490e46)) (q (w 0x190c2778b4109c6 0xf0c009837b0c8a 0x17ec0fa893309aa 0x11d42358b9b1352) (w 0xf241ba44e38a72 0x138c25583ef0aea 0x4f443644e38a72 0x13bc6ca860114fa)))) (q (q (q (w 0xbbc49989ff0c8a 0xdec29c84630c96 0xfbc4ff8ca48b1f 0x9641bd858f094e) (w 0xc4418683f309c6 0x43429c8255060e 0x9566ab803104ba 0x62a1f9c4ad18a9)) (q (w 0x197c373818d1bd6 0x249c4ad86b10806 0x27c225839904d6 0x208c4628e4d119e) (w 0xfcc7568e791136 0x12cc257810d1c7a 0x2e5c7504403896a 0x31d2271c09f1912))) (q (q (w 0x191c2fd85a5091e 0xf4459f458f8c8a 0x13bc4c089030c97 0x233c22584e30b1e) (w 0x340c73c88c7113a 0x100c1838311061a 0x95425a84ad021a 0x17ea12ac25d0062)) (q (w 0x62a12ec9ff1a16 0x15043918911013e 0x48c6af8b2109de 0x34d4152833d00de) (w 0x40386d2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648783038509220282407),(3,46),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(18,91284746309640615218200616),(24,623980117222848017455126929433),(40,2535548817783202240660741470543901),(41,995411526730080391),(45,100957481266341228285886534),(61,1360122824748253201),(66,183624951971854),(68,5111672356482256937004587633737866),(74,122406174417886809864421391),(76,950361788171845811),(83,623995230455957841328267952296),(84,1026919683100868776),(97,155186539079191546771280519075977541050402),(98,1683603422718953213516427619811334),(108,623996740063485145301492555807),(111,940939013525403965817992208413),(113,116560246309013),(120,14462490561363849658374),(135,1135009369000632363),(146,123615100178952994481725446),(161,1445706064028385354),(162,1026919682631073959),(168,1094495670428213395),(179,837756402579759239),(182,124808663982230),(187,37782510941179011878084630),(188,238056951521328),(195,32342123342417759926665230),(214,76473745596115677668245698),(232,873790146729820294),(233,873792345753075846),(234,873796743799586950),(235,124804368777350),(238,13355929156955920621615),(239,14905419600110310195234),(240,873791246241448070),(241,873793445264703622),(242,873797843311214726),(249,107214464712872),(253,1324087979945549830),(258,1044959372861030585),(272,15638143161),(280,163425616307353245215308726278),(281,10994736881380184383498),(283,11544125578),(284,12483649674),(292,68915671624569631903293579),(298,477901076966988819415974535193),(300,539796265136745077594583851039),(302,1117027414004105366),(310,122105197422654854925770786),(312,986403780672577695),(324,105565532856492),(326,12886352016),(327,106696891032385978261798992),(329,11585118260682304167978),(330,1121529912375042229),(332,36272091640008663909163026),(336,9003105606938620502163),(341,837769598330101906),(342,1089971177462849682),(343,1089973376486105234),(346,16711983320),(348,14020966716625669070901),(350,128150416794022560659816468),(351,102816753819818),(356,23624097889),(359,29319845686888028321480733),(369,1139547609687875765),(379,96723215973965195295293487),(380,1116998270905163831),(384,1000352270272718893990199705629),(386,2434136757675242939008448914014232),(388,133602945179801),(442,73148424788373261883064470),(444,66498041301226114029617291),(447,1657393389530579041),(450,9298140900131283918875),(451,76169411027718040785748122),(453,4612231013360290201648),(457,4612208495362153349176),(475,297140067504077441804152619062),(487,179225227747334),(496,10588913034053053308957),(502,133605361328329),(503,9150593983438795243670),(504,133606300934345),(505,626472924439766858435518718041),(507,842273746773524627),(513,5132051326920536014973744630325279),(515,247615514018863101733507317766),(516,1121523865732448454),(517,23623114840),(519,14631403723),(520,13691871370),(521,14631395466),(526,2398346975798534291481),(528,1734183115005848895502),(546,193522167455817),(553,1657518184167383113),(556,8412728724089973784721),(557,436897547333001247),(559,15034097808),(560,846779546229629067),(562,4612208486566060326968),(564,1522279351851835410),(567,601707171482019217629267410998),(572,1089990971155439762),(573,1089990970819895442),(580,12765583798204147130397),(584,972830852000735306),(603,297135835857880420980431011864),(613,123708749971502),(614,9187505488733100589209),(617,136902688039065),(625,337596333221375515987958303821543541956639),(626,1139547611231355063),(645,2515266406971510306941989988876316),(664,1135030266232520860),(665,3023201),(669,1012735900393173226457181380626),(675,37782879903088682849665072),(677,133605763907630),(680,23757471843),(681,1982691),(701,15906463915),(703,1621361843598065704),(707,136355079848104),(708,15638134934),(711,626472622208433570110374314157),(719,1558361475654434842),(721,2515288693821595332952751874785324),(723,13614057440757258764296),(724,16913375404),(725,15906472108),(726,133603951558803),(734,136905573990601),(737,1121530463204868153),(740,1139547610493149365),(751,309521584144376938896866738210),(754,824250551097245834),(756,15053083660431359901748),(764,9335169527061367193780),(765,1117027414004367540),(766,1135041812513849524),(767,1135043461982617780),(771,213863065600054),(779,7708187196958688130282974519984208),(780,15200662105623265550384),(781,102816619479187),(784,9298140884736309698590),(805,14497161239),(806,14351864145614343323654),(807,4612167954170420625456),(808,14499438098204019736582),(809,1022417731935420554),(810,14315123789751604543522),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(814,3023169),(815,3514655),(816,3547451),(817,1121529911972421813),(818,3219725),(819,9187577545776375971992),(821,3481873),(822,3514641),(823,3547409),(824,2434178864865653355518960026845218),(825,10588723865274370416666),(826,2351385),(827,3449113),(828,3514649),(829,3547417),(830,13577938673460035985438),(831,8412728729038447386818),(832,11584825526706189361181),(833,710651031360953757292124667930),(834,3023135),(838,136905573728409),(839,238054401105934),(840,14499591230488700059682),(841,14647165183078376472610),(842,14794739135668052885538),(843,14499591248083033849922),(844,219910379552822),(845,1139547611231617208),(846,3186983),(849,3350823),(850,11031603344631304355874),(851,1121523865732448457),(853,2629935),(855,3481903),(857,166582991585328),(858,282280554095039643588122443794),(859,133605830836371),(860,584376614251204040031361687691),(861,215512333041718),(862,80273610948654),(863,3383611),(864,37781330205429361757511722),(867,37782879880552540019073050),(868,2515266397298923014271456770277404),(869,3350845),(870,80273610948675),(873,1121529912979316941),(876,468418346074177584),(877,3187015),(878,2028448957264014187361744988487686),(879,222109402808374),(880,136904366031049),(881,224308426063926),(882,14942313105852063088706),(883,15052993570294320398402),(884,3219811),(886,3285319),(887,3318087),(889,55497419007053436558229601451265015874),(890,3219787),(891,202865264640014),(893,3481935),(894,3514703),(896,34458075586179676921987090),(898,3318099),(900,4612167956918193053743),(901,2842945),(902,2842911),(904,3514715),(906,14094360711),(907,711649014735487006),(911,1657391190574112809),(912,1089951383434608754),(914,702641815480746012),(921,2974017),(922,3416427),(923,3948044635120968810538),(928,1116972981198831736),(931,59380608016472),(932,80273610948714),(933,133605361385622),(935,8929070911221921120426),(936,76473745663674071132086466),(937,202317119365137),(938,125903880405126),(939,136355885244595),(940,136355885326525),(941,8966135552649935339698),(942,2842959),(943,37781108803954885181751310),(944,14094090375),(945,11585118278274758623261),(946,837771247530205330),(947,74960522101592658407694488),(949,209463475404888),(950,1441187618846343197),(952,4612231007314788229180),(954,3383659),(958,8412710713539151020189),(964,103366643826860),(974,684627416971264024),(990,102816283836554),(991,486442091975933969),(1005,14161502355),(1006,6715326495144419672203),(1020,68916852301775236653883546),(1021,824241204979908742),(1023,819735405792378934),(1025,1117025760575848616),(1027,864771402066083904),(1029,66497856896835771717288075),(1030,109411771653769707727052827),(1032,981883686357368922),(1034,1008886590141939808),(1036,486432744583692336),(1038,133605831188693),(1040,133605831123122),(1042,360328654200455182),(1044,1135006073687965820),(1046,76171514204266814009647305),(1049,564558995484840857727816499345),(1051,237499880882190),(1052,76473708738656327737770163),(1053,10067009607),(1054,8265136760399987286172),(1057,15089887047994768236578),(1096,333304857412976654),(1104,1134987379708313724),(1132,133605361385670),(1133,123154966773809),(1134,13429788191944845393964),(1135,1094475876803010707),(1136,12886081585),(1137,183624952004678),(1138,11142049619144025038865),(1139,3383583),(1140,2629919),(1141,190769629986872),(1142,157784281153584),(1143,1288079525166702614),(1144,846779546229465235),(1145,3547457),(1146,1288059732078313497),(1147,157784281120816),(1148,8264979067335235330075),(1149,9150593986187708997784),(1150,1026940025743884441),(1151,3383599),(1152,436899743470403606),(1153,436899744544186390),(1154,47757882973968626272690198),(1155,3579064711049407315982),(1156,3579064711049407315990),(1157,100615380738099),(1158,133605428519114),(1159,202864257859631),(1160,3547423),(1161,7784962898852928225354),(1162,124806650757288),(1163,2515288693821595256373964144181282),(1164,103366643630123),(1165,37782879826509344557883406),(1166,175926222979119),(1167,2482463),(1168,193520556769297),(1169,1026932878515314823),(1170,1288079525166702606),(1171,11142315338119512449038),(1172,91280762281327490861613070),(1173,8965991420966902775942),(1174,100615985512590),(1175,117570471193471488694116358),(1176,1135043461982617785),(1177,14496882838),(1178,166578092195854),(1179,1288059732078305294),(1180,837771247731761298),(1181,139104596877450),(1182,2629947),(1183,8154325639884241059904),(1184,1445681871819423758),(1185,216198623187427350),(1186,136904768422041),(1187,1139547611231568050),(1188,2398346971950243561486),(1189,851266649557827642),(1190,3121505),(1191,4612172460518827057181),(1192,111230362982079015998128236),(1193,3514721),(1194,2892097),(1195,37782510941179012280967216),(1196,116009685147786),(1197,2951812344557387202574),(1198,157786428899408),(1199,3121473),(1200,3579082729848245289008),(1201,1094495118323802262),(1202,3383643),(1203,2892123),(1204,27808651491857247890653210),(1205,3416379),(1206,2580767),(1207,3121499),(1208,9335079445721964413122),(1209,1139536612692541596),(1210,878304192523108507),(1211,14765744323),(1212,1414228693312036890),(1213,16980418780),(1214,3122240455364105195389349438561857214248787978),(1215,3547439),(1216,9335079443522806939842),(1217,3416445),(1218,8265118726203019632697),(1219,1121496924475826326),(1220,14315123807345938333762),(1221,16980418748),(1222,136351656951838),(1223,118759538180246),(1224,869297544769192109),(1225,133606032556210),(1226,16309330098),(1227,1139516821147631770),(1228,103366643826827),(1229,842270997189091467),(1230,1589797059895312398),(1231,1589797059895279630),(1232,120411019985043),(1233,233659576221710),(1234,842260551895662682),(1235,1597590),(1237,176476985540622),(1238,136352328237120),(1239,136354475016247),(1240,136354475720800),(1241,1139547611231699122),(1242,2398346971951317434382),(1243,3383631),(1244,2892111),(1245,3416411),(1246,1139547611231748312),(1247,2744607),(1248,360326455177199633),(1249,1134992872366907451),(1250,8929061886975671803965),(1251,1026942225639629000),(1252,2398328957551734079502),(1253,16309330130),(1254,106115422937269),(1255,16711983288),(1256,3481969),(1257,1135030266030686301),(1258,94905289007684416478355482),(1259,837768498281513018),(1260,1441187618644942865),(1261,2398328957552807952398),(1262,5718927562596719779854),(1263,102816753819802),(1264,226503757889592),(1265,130306826453197),(1266,16616688737389691836617105506075492358),(1267,11142315338119445266446),(1268,2398346971951317467150),(1269,8265127720761850642528),(1270,175934544551992),(1271,1026919682631098536),(1272,1445688469694529562),(1273,1116994970223206443),(1274,990912328639144095),(1275,102814672461867),(1276,14020088509751603503133),(1277,120960977158219),(1278,76472970792326687528386754),(1279,1117027414004408500),(1280,990912328639144083),(1281,3481963),(1282,32342381569829139229523994),(1283,139104060407989),(1284,13355929156955450859567),(1285,32644945066126123295170586),(1286,139102986403949),(1287,106394770402113081545195617),(1288,14698438810),(1289,202326045761616),(1290,1711436585058926652),(1291,102816283836459),(1292,133605361270938),(1293,1657393389530382384),(1294,134706416558269),(1295,7084252354570109820987),(1296,14094229639),(1297,1026942225169875094),(1298,1103501219409182857),(1299,1026944424662892738),(1300,7084401006900703273116),(1301,9187505493132019597506),(1302,1116998273120706712),(1303,7084387452663326171179),(1304,623997044361371761363683836048),(1305,8412728729038447247554),(1306,136903694680169),(1307,136903694032953),(1308,7084382990303103352984),(1309,9298280542513307254996),(1310,1094477526070509718),(1311,1094477526070542490),(1312,869297544030929050),(1313,139104060407869),(1314,9335169527061367455961),(1315,124809670992082),(1316,11585037196439035723823),(1317,136905573990569),(1318,6715263390866586460175),(1319,8154384215269987958920),(1320,3579078226246335963158),(1321,9298248970028995846237),(1323,120410617782426),(1324,6973675491067398676618),(1325,1094498968359362743),(1326,3948017612971300872214),(1327,136904298872982),(1328,139104597278893),(1329,990912328639283394),(1330,1441220604597829661),(1331,1878135743177261116),(1332,139104597278924),(1333,4612167954171159003196),(1334,539798077935070602788583456815),(1335,436899747296002062),(1336,1630371791766306890),(1337,626465367804844038512287400088),(1338,12765628834750780399645),(1339,1288061931101593622),(1340,12765709907790813421594),(1341,190771777732696),(1342,3579082731499056414746),(1343,133605159788691),(1344,1099011914909311159),(1345,436897547735875654),(1346,136901546647657),(1347,202317388120161),(1349,228704928890968),(1350,1139513522008572042),(1351,3984965147614998364240),(1352,344406134539327314661301004348882730475551),(1353,1121529913046376658),(1354,194065882890262),(1355,238054401105946),(1356,14497235079),(1357,1292583126337929242),(1358,1139531665762648237),(1359,23623114844),(1360,194065882890254),(1361,8265010643666361106462),(1362,1657384043010334767),(1363,136904298954960),(1364,190771777732688),(1365,57181114957872),(1366,1094477526137757862),(1367,130307229155533),(1368,71637267540893067799756994),(1369,15237983435736090370122),(1370,133055538405577),(1371,106115154460841),(1372,1067474072664383642),(1373,950360688727310483),(1374,3579082731499056414794),(1375,1139516821147566234),(1376,4612231013362102378576),(1377,1585335794821455889),(1378,1139547611231781084),(1379,94904624852840169098043423),(1380,1094495119531794579),(1381,1032515441575152628765896966170),(1382,133597307232307),(1383,11544125583),(1384,12765561280205473407007),(1385,74961665912330613857763511),(1386,1121526614444441805),(1387,9298276039463033012434),(1388,133055538462921),(1389,4612154436773462106160),(1390,972836349894426715),(1391,436899746759131150),(1392,436897547735842830),(1393,986403780672577675),(1394,193528878342224),(1395,1139544312226996437),(1396,9335151503315935338700),(1397,1558330689396105298),(1398,76473561164708137047490754),(1399,157232243359761),(1400,1089977225179488425),(1401,1441187618577842201),(1402,1121530462130938039),(1403,9664208945),(1404,133605159518355),(1405,846779546229530781),(1406,123617277192009961460531234),(1407,14496817287),(1408,4612172457219889520669),(1409,12765709907790410276893),(1410,233653469315120),(1411,233653469052945),(1412,851282596369686674),(1413,486424497910841361),(1414,238048629981240),(1415,134156726722611),(1416,75263602093181566812913712),(1417,9335119967121279770802),(1418,9335043405927614472370),(1419,4612167953620262150173),(1420,360328654200455185),(1421,40684010815505),(1422,481935189988319249),(1423,139104597016685),(1424,1139540462862344379),(1425,4612208486017445355549),(1426,1445724207648047164),(1427,8117553796209719894033),(1428,1094477525197996179),(1429,118760745910407),(1430,12765709898993713274909),(1431,15638134994),(1432,9335169527061367455956),(1433,486432745187573774),(1434,7342218522535402225678),(1435,157784281153592),(1436,2398346976348290105366),(1437,14094483479),(1438,1139544860908806301),(1439,14497136663),(1440,133055739748507),(1441,1139547610493419733),(1442,297137347420929252496962289698),(1443,1121523865061089449),(1444,136903694672041),(1445,1878069771875745852),(1446,1657393389530579024),(1447,120960977551387),(1448,1022604971449958754996294475818),(1449,599231895866353761346064171158),(1450,14094033031),(1451,14020088509750865256508),(1452,166582521888848),(1453,176478126538832),(1454,1558304301117038674),(1455,1504381501306388552),(1456,76473708770183724085215382),(1457,98832305488410670100766730),(1458,1094478076094898330),(1459,2744641),(1460,9335079443521531822237),(1461,1711436585663029340),(1462,133605831155925),(1463,14496686215),(1464,1089990971088339142),(1465,14497161366),(1466,136903694557337),(1467,9335169527058145902764),(1468,118760544854169),(1469,1139544311555596466),(1470,1139544311555612853),(1471,14497235145),(1472,4612208489316651565116),(1473,27649646684),(1474,29319845722916825340444701),(1475,986391685037965469),(1476,1135043461982617789),(1477,1585335794821431325),(1478,468427693466714160),(1479,14496743559),(1480,8929066404872709161106),(1481,3579082725447916797974),(1482,828762947421692051),(1483,1292591923034980366),(1484,1121502422705299632),(1485,8929061901822569136274),(1486,1089973376687267975),(1487,193528609906768),(1488,12323397906179002908752),(1489,16711753878),(1490,1121521666105114818),(1491,14497013895),(1492,76171514204269013838307544),(1493,468427693466451985),(1494,1121523865061171353),(1495,1441220604597854264),(1496,1819520227202367528),(1497,1049457472782655638),(1498,1441220604597854256),(1499,1139547609419407541),(1500,11621863147636018077725),(1501,1139544311153000629),(1502,75263601827459292455469136),(1503,9187451394953526911068),(1504,2974031),(1505,76473745672688966901104838),(1506,136903694753961),(1507,139104597016753),(1508,774704907479539853),(1509,9298280542513306992820),(1510,9298280542510085734569),(1511,4612208489316382900253),(1512,12765561280206010277917),(1513,226515032342576),(1514,136903292166328),(1515,87421510336647),(1516,123708346933398),(1517,869294794311385104),(1518,1116992773347090489),(1519,213859844022278),(1520,1441187618846277661),(1521,873792346357121158),(1522,68010231737541454230691894),(1523,14020088505352482938909),(1524,4612167947572344217617),(1525,981884781506158646),(1526,4464548965583463874585),(1527,1445681871819456526),(1528,75262753556496864920256657),(1529,122407096840658888262115334),(1530,8412728729037172129949),(1531,68917073725758914401157277),(1532,29319808829428677921341469),(1533,102816485294234),(1534,819754099772031030),(1535,1139531114798727325),(1536,1013409982253023262),(1537,1139513521471725722),(1538,120960977551507),(1539,6899902026121131114550),(1540,53332220133390),(1541,1094478076094660755),(1542,1121529913046163637),(1543,7121294495598012334134),(1544,103366643761299),(1545,1360112928807854094),(1546,94905289007702009469853725),(1547,1288079523287638030),(1548,76472970792326687394119834),(1549,972886384183664778),(1550,29319845722907478686253070),(1551,3837283081693209870350),(1552,8412701705241055789210),(1553,2398346977998698528794),(1554,9298023808193931870364),(1555,8929206032405955264658),(1556,9298276039463033053394),(1557,8966135548799832473746),(1558,133605831172274),(1559,133605831172277),(1560,8966135553747634798738),(1561,32340979549718945017839630),(1562,716155913770188824),(1563,1026937276964856002),(1564,76473561110659443088392348),(1565,42041784876348427154792627861454028955),(1566,37782879903070538155925530),(1567,837748699420827695),(1568,15369437304),(1569,1441187618577834009),(1570,1445681871819456550),(1571,15638012054),(1573,1026941125657837718),(1574,6973162020229423120398),(1575,614091407762758543865824854162),(1576,11806479192865622056977),(1577,1139531115805270173),(1578,626472924439870445075373162679),(1579,7158165463547197513866),(1580,96723363592932890121797680),(1581,76171514204247570609791143),(1582,9335174031210079281335),(1583,86871082655759),(1584,202317119225873),(1585,2398328957001978265614),(1586,8264843975289668640829),(1587,19647110851798349423779854),(1588,183624952004622),(1589,864777994169081871),(1590,1089970077414260850),(1591,9298276039463032750258),(1592,190770636734478),(1593,846779545692659851),(1594,120960977617100),(1595,810742502202261534),(1596,864790096045736000),(1597,9298276039463032791218),(1598,7084391984856363483200),(1599,65591310097082835581239440),(1600,15906472107),(1601,1139527816330961034),(1602,120410080493661),(1603,9150287705671201398812),(1604,9150566928848098377817),(1605,227054520451086),(1606,846779546229514387),(1607,1504261105521393734),(1608,1504261105521393678),(1609,8929206008213478195335),(1610,120410617364618),(1611,824246152782233734),(1612,8744783635362990350530),(1613,824246152782291087),(1614,986391685037899935),(1615,5866758252255289360518),(1616,58639506901844915804782726),(1617,1135026963334570077),(1619,1139547611231781052),(1620,139104597016748),(1621,1135028616763613340),(1622,86869808095262),(1623,4464598507927002882065),(1624,7969939295830436675730),(1625,1139516821147680944),(1626,7490215850328657715346),(1627,100066162270238),(1628,133053122068510),(1629,9335174027362191507637),(1630,9187577554575019221164),(1631,981871587366625310),(1632,1558304301117038618),(1633,990912328639144093),(1634,9187528012779088347330),(1635,9187347846252058771629),(1636,1117016415599001630),(1637,1121523865061171383),(1638,5829855740962542395422),(1639,134704335896755),(1640,14295900304),(1641,138546787344459),(1642,1103483076057931942),(1643,9039854957905986379926),(1644,8929061902373466046630),(1646,842273746303697030),(1647,4612208486566060294173),(1648,7121262966551994310710),(1649,1134986279256858705),(1650,869298094457921712),(1651,4612172466017123393565),(1652,101167351849095),(1653,4612167956919736565789),(1654,1013415479945461788),(1655,1630371791766306858),(1656,37886912847968799182903890071195361414),(1657,869281595943796752),(1658,106113475944478),(1659,1013428677710078096),(1660,10035389090457605701639),(1661,134156727500967),(1662,1121523863249158325),(1663,123154966773841),(1664,76171514204269011489185942),(1666,13087727775),(1667,1558304301049856026),(1668,1630361895557619754),(1670,9335115474518849102011),(1671,101167352135833),(1672,76171477315281164759933111),(1673,1860045476083662862),(1674,1094477526137757865),(1675,869281599232131100),(1676,8412728729038312980637),(1677,124258102853737),(1678,76171477310752275358351477),(1679,8412557571359201657000),(1680,118759605330070),(1681,1135041812513841332),(1682,133050571571281),(1683,134156727894235),(1684,133605361385607),(1685,563008783803711548),(1686,1012654900665982928595003260938),(1687,990912328102273181),(1688,68915671624569631903293594),(1689,68915893003520062491336849),(1690,1094478076094898346),(1691,1094477526137757831),(1692,477901379235436334950831603742),(1693,869298094524932263),(1694,76473708765672976156090523),(1695,202325776269329),(1696,71333560125763489681858699),(1697,1657393389530120209),(1698,344402978150197307550632928392936607170712),(1699,9298262511619103187123),(1700,4612167954169078349841),(1701,9335169527058145902769),(1702,711647909250457630),(1703,101167352135827),(1704,8412557571909225906326),(1705,1855551773134684208),(1706,9298280542510689714345),(1708,101167352037511),(1709,136350045986846),(1710,1121521114201645228),(1711,15906201738),(1712,626466575550026989830371754123),(1713,133605361016971),(1714,1013397337533513744),(1715,616567892008974100318041473176),(1716,810742502202212376),(1717,1099011912291991699),(1718,98967590600810),(1719,564566551012904980684949651611),(1720,76171292622637906039029932),(1721,981870484633411611),(1722,10552519480646496935950),(1723,539789007449265799107937820686),(1724,1139547611231748280),(1725,1008926170479853643),(1726,1139516821147631786),(1727,1139544861982597307),(1728,837769589873303595),(1729,67707889381477186628796509),(1730,123157517066336),(1731,1008905284121591904),(1732,16644980918),(1733,133051108499480),(1734,136354475171936),(1735,136355684024416),(1736,711654509138894875),(1737,136354072518746),(1739,6862891406993494630427),(1740,12323244746403310125070),(1741,3357573160184586780703),(1742,133055940337760),(1743,136351925035066),(1744,27505239328232134907518993),(1745,16644980842),(1746,10551947470166701629457),(1747,32342123247851515010080785),(1748,1094500068474699926),(1749,1094502817858281626),(1750,1504242962169978911),(1751,175926223011887),(1752,1441187618913443865),(1753,1621361843598065703),(1754,1121502422369714342),(1755,157233317142550),(1756,2398328957001978265617),(1757,13356005718149585920047),(1758,138555110088899),(1759,8965986917367544127627),(1760,1099011913835569335),(1761,118761350127763),(1762,94907429095759373452927002),(1763,122408351372412926619615298),(1764,123315045737123898500644930),(1765,6863017558368784269427),(1766,50180385215554181418736295569766285346),(1767,21763284487978060213207046),(1768,14020088512499308765244),(1769,18136064199188363872485390),(1770,1121529912375124149),(1771,1139547611231649980),(1772,36835720118286),(1773,238046348001297),(1774,32071418664516670931527112566797361190),(1775,13356510121307851415599),(1776,76473561128674390548431036),(1777,13578425000090875043880),(1778,133056477839526),(1779,1292559484488859662),(1780,1032515439619671655611617468447),(1782,626472924476817976968210743453),(1783,1504246260973297681),(1784,32342123342427107184951310),(1785,1139547607540342956),(1786,1657391191178444848),(1787,1288079525166833695),(1788,1032515441575152628214060523546),(1791,869297544769151130),(1792,995398884292706461),(1793,9298262516566905512115),(1794,136905573605529),(1795,32342123342427107184951313),(1796,819741997224288271),(1797,292764765259030550),(1798,3579082729848245289007),(1799,9335061411529963667552),(1800,163424406938721689829441093638),(1801,15369650290),(1802,292766964282376209),(1803,7158165463545855164550),(1804,864770297587687439),(1805,486442092244508719),(1806,864777993162448911),(1807,9298140877039728304144),(1808,468427693735026735),(1809,11843057419692470886414),(1810,436899745752350767),(1811,119858982232154),(1812,136354073067610),(1813,138555109589116),(1814,3948017612969421807630),(1815,3948040130967558660110),(1816,564566551271195428713596698780),(1817,136351656935452),(1818,2698652898083905182595931165400637339450671151),(1819,4612167953617376223246),(1820,138554706460793),(1821,133051511152670),(1822,1089973376754573481),(1823,100616455241785),(1824,792372905794208187097280798734),(1825,101167351930931),(1826,981871590655615111),(1827,27649646680),(1828,9298275991627162460221),(1829,6863008500583537827867),(1830,136351925076011),(1831,256735418551492639),(1832,1094478076094881946),(1833,8412526040113757782044),(1834,5132004293057282381513105211637912),(1835,1135026959979126877),(1836,1121529913448792245),(1837,1121529913113247923),(1838,7084252339178893434944),(1839,12765628837499559469085),(1840,427436694312932699690832079605617425866799),(1841,1026919682966642856),(1842,1288061931101593614),(1843,3948040130968632418333),(1844,86447493964088853303517215),(1845,86446239720618525130047535),(1846,106694566481440953827287087),(1847,436897545520930838),(1848,1139535513248047272),(1849,1116994970222714923),(1850,3579078221848289452046),(1851,9335174025712588300477),(1852,9335169500120178032760),(1853,139104597057717),(1855,309517352166102489904456261649),(1856,76171514204247570341224598),(1857,86446239720618525934960687),(1858,623978000163466346395756265486),(1859,554640663541524446173131571247),(1860,12148154512),(1861,837756396002205711),(1862,5111627781571352946620957666295822),(1863,136349106462736),(1864,202317119217681),(1865,136351924568119),(1866,136351925583930),(1867,8560118009301033877543),(1868,12987210473004667248664),(1869,56220806644776541534543899),(1870,101167352135849),(1871,1288112510515535901),(1873,460560848329373528753512374296),(1876,9150593986187239162008),(1877,9150566947541339070491),(1878,9150422813660022513722),(1879,12987624804171660402780),(1880,626466575771405937512113602728),(1881,864778550166159376),(1883,9298275991627162722397),(1884,1089970077414260857),(1885,76171513983567890065268905),(1886,981863889644150799),(1887,11142815284410213326886),(1888,3948017612969421783054),(1889,680096876221292575),(1890,6789212565475876470904),(1891,626472924476817994559859818664),(1892,8965959893569615552647),(1893,9298276039462563029170),(1894,1094490170521477298),(1895,9298253493974487982248),(1896,124806851911818),(1897,14094229654),(1898,115461070446742),(1899,1044959372927877271),(1900,37782879826509344490528782),(1901,9298276040562074861753),(1902,37782879903070538155941905),(1903,41875712506503752274132822042978091159),(1904,9298253493974487982230),(1905,559605724170429321940976222358),(1906,1121512318645518519),(1907,1121515068565495991),(1908,37782879903070538155941917),(1909,136355683368976),(1910,477901379198493262671920881695),(1911,515043206896254624415253381260),(1912,1589823999741927438),(1913,76171514204247570609791065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575397,get4 s2575397 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575397 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12d453f8ba70e81 0x357c2018ca7095a 0x34d4152833d00de 0x14c0e9440386d2) (w 0x100c12a40539642 0xa1c67844038062 0x39c0848101120a 0xa8c23d4905939a)) (q (w 0x35441748ed51caa 0x2e645e385f5120a 0xda44c585390622 0x9745118644920b) (w 0xcec55f82e11a7a 0x17e465985a504a2 0x24144d4cd4b16ee 0x24164e683691316))) (q (q (w 0x95c698817d1641 0x2fc468f81c30496 0x2f14665856b1b6a 0x29561b4898b1732) (w 0x2afc1708d3d094d 0x17e465982510676 0x12b452a8d4b16ee 0xda429c89cd120a)) (q (w 0x34cc0fa8ddc920b 0x347a544c2e905da 0x32cc17482ed042e 0x24125f8c3691316) (w 0x100c0188255021a 0x253c68b8d4c8063 0x1f843f8859b1436 0x2744018844b0fee)))) (q (q (q (w 0x3a343f842558e3a 0x100e2258d4d18be 0x100a12ac255153d 0x95428387bb0366) (w 0x1dea12ac0310fee 0x1392201cd4d0f7e 0x317c4944c498622 0x17dc6f049299a9a)) (q (w 0x315463b84c506ee 0x38f43f387ef14e6 0x137a62ac3111892 0x1fa420284f71b22) (w 0x24a40d987bb18aa 0x1c8c38c897f12ca 0x1fc43f0844b0a8a 0xc429c810d04aa))) (q (q (w 0xc4412a8c4907e6 0x31dc1a18d4487e7 0x3b34148829d1492 0x1fc43f08a7308e6) (w 0x1fa427b8e6c853b 0x6cc3dd829d14e7 0x1c8c4bf86611252 0x12d408685390a8a)) (q (w 0x112c3f883f30fea 0x97a14ec03104aa 0x358c03f854f1bbe 0xb840808717185a) (w 0x29cc2398b610e2a 0x24a40d982850f76 0x1c8c38c897f0eea 0x1f8408685390a8a))))) (q (q (q (q (w 0x1fc41f987f5096a 0xc3463b837b0896 0x95414e83070062 0xc41f987f51c76) (w 0xba40658be280ff 0x34dc551833d0676 0x254212ac7e7054a 0x285414ec5dd0686)) (q (w 0x1c6c4e889830c66 0x1eec28385410e3a 0x100c6ad859b0366 0x9543fb87f30b36) (w 0xc403f87f10a72 0x273423585fc87e7 0x13bc31087bb1986 0x17743fb863313f2))) (q (q (w 0x1dbc4e8837e8807 0x189c2bc859b0806 0x12b425a87f51996 0x9543fb87f107e6) (w 0xfce29c803100fe 0x36fc6888ed11dc1 0xc1c63b86010fe6 0x1fc18887f5061a)) (q (w 0x34e21f9c03107e6 0x12842bb82e503fe 0x2954256861d1512 0x27345e385531a96) (w 0x9541b48cb30fde 0x14e4086807f07e6 0x3b445b044038062 0x33043f48c2d08e6)))) (q (q (q (w 0x13bc2a0871912ca 0xcf46af81231642 0x14e41528dbf1a6a 0x1fd471d87f106d2) (w 0x94406980528bfb 0x36fc69a8a5b067a 0x17f2029c369054a 0xc343fa8c77096a)) (q (w 0xfcc20183070622 0xc6086803100fe 0x1ddc77481b30f2d 0x1e8c3dc87b31dba) (w 0x24821f9c03100ff 0x1e3c094808f1542 0x1de2201c86b0fa2 0x166c3df87831dd2))) (q (q (w 0x23c4ce89208bfb 0x17f443887950456 0x100e13581b90806 0x3a7a3b7c1af1732) (w 0xa4439182e91222 0x1f4428380510a82 0x224c40d88bd035e 0x1de2494c86b11a2)) (q (w 0x9e474d8783187a 0x9e461945fd8bfa 0x1f5c3ca8129011e 0x6e42fec5fd10e2) (w 0x1dbc1a18929035e 0x173476b476f87e6 0x160c1768db50c4a 0xe6252ac1ff178a)))))) (q (q (q (q (q (w 0x3a0a201c1af0806 0x198468782911492 0x274c2a087231222 0x24a41a18539035e) (w 0x258a1f9c3f30806 0x1c8c4888db701ce 0x267a1f9c3f30816 0x100e047892104f2)) (q (w 0xa2a028c29100a1 0x4ac431496384ae 0x29ce0c58d750f86 0x1f4a544c6010f6d) (w 0x207c460886d00a2 0x1463008d0f112e 0x33643ca81f50805 0x14606c8e8900a2))) (q (q (w 0xe641a185fd1251 0xc403f81af00a2 0xc403f876f0372 0x100c3c9405187e6) (w 0x1804201879081b3 0xb345cc43f381b2 0x3ec69045fd9d12 0x144256803100fe)) (q (w 0x1ecc76e877680a3 0x286a03fc7a30f72 0x7fc054476f88aa 0x3ec687830905da) (w 0xc40d787989253 0x390c5244aa180a2 0xd4c50a87730cc2 0x1fc455087bb0a0e)))) (q (q (q (w 0x1f843fb80310f32 0x2ecc4a2405180a2 0x2a8e2648aa181f6 0x1fa5d9c7f31ab6) (w 0x14418787990366 0x37442a0407f8062 0x1b1435f89530ed2 0x1ecc1a9850713aa)) (q (w 0x1edc03f87970252 0xc443cc87a30f72 0x1460188051061e 0x1ecc30886b3124d) (w 0xe6413587a31522 0x1ddc22a8799011e 0x1ec46f687b70366 0xdf40d780310f52))) (q (q (w 0x2f4c665407f80a2 0x100c13384ad11fe 0x11540478cd903ea 0x3a2403f87b51512) (w 0xe640d9826b0eee 0x1441be81af0f32 0x1474486407f8062 0x369c4ad87ab07fe)) (q (w 0x1ed404787b30456 0x1ddc13c84550c02 0x1fc18887b70366 0xc40d787990f46) (w 0x3124028407f80a2 0x1a2c4d188d88807 0x27c225818b09c6 0x2a443d984e3895a))))) (q (q (q (q (w 0x1e6403f87970252 0xc420180510f46 0x2bd42568ea28807 0x70c1428d690bee) (w 0x1e6402885390732 0x100c0188e3d00fe 0xdec1bb8d688d67 0x100c0288e3d0d66)) (q (w 0x100c3da8a890062 0x138c75144038062 0x1fc3cb81290f66 0x100c18887a30f32) (w 0xc443db8d8b0062 0x962201c0310806 0x11cc2568c3906f6 0x7fc499846d199e))) (q (q (w 0x343c18482ed1daa 0x1fc187853901f6 0x2eaa12cc0510806 0x2f1c1cc430984f2) (w 0x3b5473c8ccf09c7 0x38f407d8d0f1546 0x23bc3e546b3861e 0x96435949a394ee)) (q (w 0x9a2359c0510806 0xccc36186af013e 0x4a4176829103ea 0x1f4c07d8d0f0456) (w 0x1fc300886d119a 0x1acc12c8403061e 0x9661878aa280ff 0xdec27146b38806)))) (q (q (q (w 0x343c4948ed5199e 0x1fbc271c30f01f6 0x14435987f51c76 0x35a2028c07f0806) (w 0xa9452a89cd1322 0x3bcc3df407f8622 0xe640d9826b0eee 0x1fc2cd831106ce)) (q (w 0xc43dc80510f66 0x12b47768e348807 0x112c481828f01ce 0x1fc2cd83111d32) (w 0x1e5c28380510f66 0x1edc01887b90806 0x4c4ac407f8062 0x31044c889cd1d9a))) (q (q (w 0x2ab40ff82a505d2 0x3642568932851f 0xbb40f381f51066 0x310407d8d0f1aa2) (w 0x1fc12c8051061e 0x1ed468a8ece80ff 0xc403f80510c02 0x1fc7678d8a81b3)) (q (w 0xc402880d9061a 0x27342b88c6e81b3 0xfca12cc2a5155a 0x7d44998833095a) (w 0x343c6a882ed03ce 0x96430088c301f6 0x1fc06c8609061e 0x24d4132407f80a2))))))) (q (q (q (q (q (q (w 0x9663e78e5281b3 0x92c590817d157d 0x70c659828b12c6 0x144482807e87e7) (w 0x14e41f98217155a 0xfce028807f1966 0x2c8455f84ef13b9 0x258c2258c5f0496)) (q (w 0x14403f8cb30516 0x352c08d8bc48807 0x7a41b4898b1aa2 0x32cc10b8aad03ce) (w 0x1fc028840307e6 0xa1c4e68d688237 0x32cc08d81b9050a 0x46e03f80510062))) (q (q (w 0x28f2143c27901b1 0x2c842b884ef1d86 0xda469a805304a2 0x35a43db8d8b0f52) (w 0xc1c1878311061a 0x144018807f0236 0xc3c12a8bb280ff 0x14e402880310f32)) (q (w 0x1460ce803180fe 0x1fe75b860114a5 0x2f3a08dc59b195d 0xd4c13c85b7150a) (w 0x21ac468878f0fa2 0x1de40498ed884ab 0x28521f9c44b0a0e 0x286c13583990686)))) (q (q (q (w 0x39fa1f9c44b07e6 0xfcc3c187c30a0e 0x24c60943f38896 0xfcc201c795021e) (w 0x25fc4e8898304aa 0x1514391871d0e36 0x3b9477342558896 0x9560288255095a)) (q (w 0x141c1a9860b0c6d 0x1e3c3e888cf0612 0x1c744e883f310d6 0x112c2a2871b1306) (w 0x1514391897f0806 0x41c69043f38896 0xc412a83f3095a 0x166c4a7425580a2))) (q (q (w 0x21bc13c811a87e7 0x21c43d1878310d6 0x100e2b58cd88237 0x315a359cbb90ec5) (w 0x9523b1ce170406 0xc212ac031034e 0x15cc3ad4833820e 0x29fc17784ab07de)) (q (w 0x14e43fd82a708ee 0x20cc12a8311061e 0x1f2c50487d08eb7 0x234450488ae920b) (w 0x1c643ba890517ce 0x36a2494c71b1306 0x24d6239815f1396 0x2566177857118f5))))) (q (q (q (q (w 0x20446b68c150f9d 0x35024eec0131052 0x7bc35c892d00de 0x24a4330859913ba) (w 0x24d44e98a0f0e46 0xc1c01885390236 0xc3c028830d0622 0x20cc12a8397072a)) (q (w 0x17442bb40518eb6 0x2e9c1ea87150442 0x40c12a820305de 0x29a028c03100a2) (w 0xc341888dbd03c6 0x69c02840a78eaa 0x37c45640518062 0x21bc46b87d511a6))) (q (q (w 0x7d445f83748d73 0x1c8c4bf8267124e 0x3bac75782790126 0x674083811b00fe) (w 0x954187831100a2 0xd4c3e9407f8062 0x38e4300863710da 0x25944c186b90c16)) (q (w 0x1c6438d83090cc2 0x274c2a08eeb0e46 0x1c64507411b8a72 0x129c2318bd112ca) (w 0x12b46438ead1912 0x41c03f89d30236 0x144018819d0a72 0x69c12a830f0622)))) (q (q (q (w 0x24c3c940518062 0x46e049879080ff 0x36aa12ac0f71869 0x334478430f8abe) (w 0x157e0f48d5486eb 0x20b2305c51f15d1 0x155c5a246b98786 0x1d6e2458cf68eab)) (q (w 0x35aa2efc1cf0bbd 0x15642d1482d8552 0x1fe650887f88b47 0x182a419c1db1bc5) (w 0xfd435c460b8be2 0x177e2ad85de87eb 0x27e235cc44d0871 0x20a468e82590b36))) (q (q (w 0x67452081ff1ada 0xa6c38d898305da 0xa8c67481d100d6 0x341408382ed05d2) (w 0x321450748f1925a 0x74403688f1153e 0x69c682892d19d2 0xba415182ed0346)) (q (w 0x324c66e48f1820e 0x24a6083819302c2 0xbb417482a311e2 0x41c1768c5b020e) (w 0xcfc7718ace91e3 0x154c4eec92d020e 0xce40448802941f 0x5644948c4f05de)))))) (q (q (q (q (q (w 0x14e4507816102ba 0x68c0d3819d020e 0xc441cb8307061a 0x14401888f1072a) (w 0x2d5401c8c268113 0x80c0ac80a69007 0x35c41b28dbf067a 0x2241528a3d05d2)) (q (w 0x1460188051020e 0x3ac2044c25113dd 0x3a246a540a78152 0xddc7448ce491e3) (w 0x294e13c8926941f 0x288a125c24b046d 0xe6421789dd1682 0x23c42fc85530c8a))) (q (q (w 0x262c507810704ba 0x5642f245f986d2 0x28f469a833d00de 0x41c1b485f9054a) (w 0x34465045e5834e 0x23c615785f98022 0x1c8c4bf809304cd 0x7d477582791242)) (q (w 0x41c5ce88f105de 0x17940d38a0f1a0a 0x263a4eec03100a2 0x27742568b9d11e2) (w 0x69c5078d05020e 0x23c601880510bca 0x3afc26a83c31cc1 0x7d40ff89331872)))) (q (q (q (w 0x283c17482ed0b9e 0x263e5b0846d08e6 0xefc482852f1419 0x24cc75f84d50912) (w 0x30e43ab82ef03ea 0x25943ba898f072a 0x1c8c38c897f0cc2 0x11b42258a6d0a8a)) (q (w 0x41c5b0846308e6 0x17940d181a7033a 0x14447885390062 0x259438c8eae931f) (w 0x11cc644848909ee 0x321c75684a708c6 0x1794478898f095a 0x69c0ce810700a2))) (q (q (w 0x1f42244c0310346 0x24a46ff48f18266 0xbb41748bf10546 0x2c2fc4929820e) (w 0xba46828929055e 0x69c50781070622 0x144244831109ca 0x166c45a42af8062)) (q (w 0x13960d9878c8913 0x32c029857105dd 0x2c8428881690032 0xcf4037823704a2) (w 0x17e61b482a51a6a 0x13a427382a71969 0xea42e949298bb6 0x8ac13c878e931f))))) (q (q (q (q (w 0x295609987d693bb 0x2a1643184fd0f85 0x1f5c548c08f182d 0x2ba63fb8795115e) (w 0x1e444558a910fa5 0x7446da4a918fe6 0x3b140068013002e 0x18241b18ebb03e6)) (q (w 0x361298311139e 0x246a00bc11b124d 0x4a406c41f3889e 0x2eae09986c6968b) (w 0x236a342c6851435 0x2b4a5d9c1a70356 0x61a5dcc3a5077a 0xf3459f41878256))) (q (q (w 0x2f3e0478cc8967f 0x24445e9c0e71b6d 0xcbc5878bd097cf 0x36a2587c6bf12ca) (w 0xabc6ce4bf18246 0x113c342818c9827 0x3bac46687f304f2 0x3ae2342cc5f0c02)) (q (w 0x12e423d81651bfe 0x7fc4e689331daa 0xa8c17682030ff6 0x6fc34280e705d2) (w 0x38e40038c130356 0x24440918aee9267 0x113c50d874d1dc6 0x233463687f304f2)))) (q (q (q (w 0x1a1407386011dd6 0xabc6ce81ab037e 0xe5418683070aa6 0xc1e49980071c72) (w 0x21b40f9c27903e5 0x317c3008eeb119a 0x36740d581bf1c72 0xc1e1838007055e)) (q (w 0x3b8455b89cd1dbd 0x3a1c45a430d854a 0x22ec499c8650d0b 0x2ade0d581a71766) (w 0x13bc4e983ff1219 0x4a42cd86c71416 0x21943f588b506a6 0x113c7464a0b8f9a))) (q (q (w 0x317c3f88d4d0ef6 0x1d345f38ed4982b 0x113c4318a1b08e6 0x21ac61f8783163a) (w 0x37e44544be78f86 0x4a46bb89d50522 0x35d4343896b06a6 0x1f442cd8904984f)) (q (w 0x35d43438735184e 0x1a061a98680984f 0x1a043e88a530ef1 0x1a1c345896b0d5e) (w 0x3b3407382911b6e 0x2f9c61384731daa 0x2eaa529cc5f182a 0x1fc43dd87e909fa)))))))) (q (q (q (q (q (q (q (w 0x37d43194be78fc2 0x1a1c345898313a2 0x218c2cd808f182e 0x21ac61f8783150a) (w 0x6fc5294a858f86 0x1c1578ab71416 0x362529c307061a 0x6fc3ca8279011e)) (q (w 0x22ec619c7f70252 0x294c43887d7021e 0xc3400382af156e 0x2ecc4994a53860e) (w 0x2bba55bc1ab034e 0x3b2c48882e117e2 0x113c50d8a850e9a 0x1e0c61f886b10d2))) (q (q (w 0x12aa542c007182a 0xb842e98bf18ade 0x309c2398ecb1db6 0x6fc60a8a8518be) (w 0xabc55b8a531416 0x282e183830d000e 0x43c45d81ab1865 0xabc50588710fae)) (q (w 0xc1e183830d000e 0xc340db8c13000d 0x236c3424a0b860e 0x6cc342c8651176) (w 0x1c1578307036e 0x2dfc1e543079416 0x5cc0b8864e9417 0x24443378aef015e)))) (q (q (q (w 0x9e42278a1b0e9a 0x1f543fa8c5f0f26 0x294e0db81ab037e 0xabc45c8841119e) (w 0xc1e18388d71082 0xf3a542c1bf0f25 0x2b5a224c6f10892 0x40fd4ab7903a)) (q (w 0x73434886b50d3e 0x15542ac81dc8003 0x90c15982090002 0x249c563833104d2) (w 0x25ac39a86af0456 0x73609e86870d16 0xda44c589cd1351 0xace288858e8413))) (q (q (w 0x3622aac5111251 0x1f543c98129179e 0x15522c7c0071c9a 0x9e42c7455588e6) (w 0x33922c7c0070f26 0x259c660469186ee 0x1ad627b8a9f0d3f 0x35cc3f449298266)) (q (w 0x2c7445649a99b22 0x233c3fa87d50f26 0x2dfe0998cc0958f 0x12aa5e7c209060d) (w 0x14c2b78ed10b96 0x179400382af111a 0xcf403782371276 0xda45e782a51a6a))))) (q (q (q (q (w 0x24c4934053860e 0x1c1578d8e8bcb 0x24c6bd895a9277 0x1e3467f8473179f) (w 0x41c0d38bb316c2 0x27c0e68df69827 0xccc1a68000984f 0x6cc3e681290662)) (q (w 0x99413988db04de 0x1a1c345896b0d5e 0x2d84073818d0842 0x27c61388a308e6) (w 0x16e42718c130fd6 0x2194458822b1276 0x1c15788b51166 0x618382d100a6))) (q (q (w 0x6ac18385f90411 0x218a029c001036e 0x275c58e837b0566 0x21ac3f087c30f06) (w 0xace71d87f48413 0x3bac3e982791689 0x8ac159858f0c02 0x8246d1800718be)) (q (w 0x6fc50781b715e2 0x14c00081ab060e 0x144459384e88413 0x1e0c58e886308e6) (w 0xace43587e10f86 0x1fa4239851109cd 0x35344ad83ff080a 0x6ac0df8c5f19ea)))) (q (q (q (w 0x35cc143878a869b 0x1c476884aa850f 0x155427484e70ade 0xa1a271c4730a22) (w 0x6dc115834d184e 0x6ac0df8c5f0b72 0x7ec34e873c850f 0x99c01688dd0afa)) (q (w 0x89c2008c610b6a 0x2c6c4e886af1382 0x1a2c13c844f1b42 0x233c3f8878f027a) (w 0x138c14388a91cd6 0x1c1048c5f0566 0x6ac0db81bf00a6 0x4183862d05a2))) (q (q (w 0x1fa42278df08003 0xb662f877b1a9a 0x2ee2029c2a31a9d 0xfba104c3b90752) (w 0xa9c08085d7092a 0x2682143c47714fe 0x387413442b38202 0x3ec3fd434d84c6)) (q (w 0x75c6888e1689c7 0x3545cd45559b7a 0x112c647457d85de 0xcfc1b88d608b1f) (w 0x17e411a8d608bf3 0x1a762cc86488bf3 0x2840358c03038d 0x894626473d832e)))))) (q (q (q (q (q (w 0x1c9249dc341067a 0xe3a392c1590296 0x23cc48e49a1988a 0x2e34391861313af) (w 0x16da593c2770a8a 0x9dc3088615121e 0x2ee60ad8c96968b 0x16da601c4f7153d)) (q (w 0x175a609c3910c26 0x138c3ce4c3388da 0x30d6151834089c7 0x7840f2810d064d) (w 0x82610484e31c2e 0x13a2271ce5d10ed 0x341c43b4c3d8a3a 0xd245f64c4590fe))) (q (q (w 0x31264798dae97db 0x249a626c49b0305 0xd2c3b84c4f84ea 0x1dda62dc4f518ab) (w 0x2a32627c7b3189e 0x35455d4c6d83aa 0x221428387c481ab 0x2ee60af8bb89577)) (q (w 0x321e06880d30bb5 0x24b2649ccc10fe1 0xcba652cc9d00d6 0x1b5c362838d1216) (w 0x32be1488a489217 0x27c611589f117c1 0x13aa401c00b1005 0x17c46194cc9881a)))) (q (q (q (w 0x1ade15386b69867 0xad2667c2a31519 0x10342734cdb8982 0x33c617889d699cb) (w 0x33de1d483a50949 0x385c17780f5064d 0x7940f081d103aa 0xfd61fa845c83cb)) (q (w 0x3322681c0d11259 0x5942754cc982be 0x38c1754d0b881a 0x247413b894081c7) (w 0x75c76885ac9283 0x11d450045ad8aa6 0x33966728c749403 0x266a68bc2770b65))) (q (q (w 0x266e66e82a502ba 0xf2a68ec1f50aed 0x130425f88c7113a 0x34e62608cf69a43) (w 0x211469ec44f17d1 0x350642d88550f02 0x21bc0f9c09303e5 0x235c46787931082)) (q (w 0x21e03280869083 0x351645486c710c5 0x352e1e2847118e9 0x193a57cc0ff15f1) (w 0xd7450a4d558506 0x236467b8c369aaf 0x292c51c85d4986f 0xc8c4e74a398c4e))))) (q (q (q (q (w 0x1e026afc1f103d6 0x355c4384d618ea6 0x375a6b5c7c310d6 0x35526b8c5eb0cce) (w 0x646154d8b86ba 0x1b626c7c3ab0752 0x43c7034d9584ee 0x36764688795115e)) (q (w 0x22ba17cc2f9108d 0x22ba6d0c8d11982 0x10942074a5594aa 0x368e50a88a8881f) (w 0x260c4dd8da109ba 0x1c0c10786949b4f 0x2ed415c823d0ab6 0xe3431b848108d2))) (q (q (w 0x156e2cd8ce68903 0x1f1443b887f110a 0x1fc42ad87ba8d2b 0x31c240455b8fd2) (w 0x1c0e30188ce818f 0x1e52673c13d09b9 0x1c346734dab8122 0x1bdc50d4dd191de)) (q (w 0x1e026eec44f0def 0x24c03f8ddf8c06 0x136c389897f124e 0x1c0c42a4de3880a) (w 0x1fa44e488768e07 0x29740bb88b49bd7 0xd2c67f8d5482ef 0x355643c88b50f1a)))) (q (q (q (w 0x2b446f6c96f1429 0x22d46bd87eb0696 0x242a6f8c8791146 0x33026fac0e70e22) (w 0x21f45fa4dfb92ca 0x36444b44dfd8d2a 0xd4c4b44e07880a 0x38762028e178266)) (q (w 0x1c4a71ac19d0a61 0x2b4409e878d1bb6 0x20326edc7eb0366 0x33042028a150b36) (w 0x260c38c877512ca 0x368a71cc5410e36 0x1e3a71dc8770696 0x38ea71ec2830336))) (q (q (w 0xa0c579476b8ed6 0xcc4060848095e7 0x4f44778ce70696 0x38e43f8881b10fe) (w 0x244433089651306 0x1c8c38c871b11e6 0x256a240c76b0a82 0x43814e438126)) (q (w 0x10144068cc09ca7 0x24da406c77512ca 0x2e643c5884d0122 0x6cc2258a1b04d6) (w 0x274439189110302 0x25bc5814e558e3a 0x21c443587c31ad6 0x397630187fe92df))))))) (q (q (q (q (q (q (w 0x8ac70b8e150ef1 0x314270bc34b080a 0x1f443c78bd10e16 0x8ac703470b9c2e) (w 0x37dc148868298a3 0x1fc4341c09f1aee 0x31461a58d9118a2 0x27c4ea896d1ae9)) (q (w 0x6fc5744d759ae6 0x25e64bc8aca95d3 0x35de1df83c10a59 0x29242cb8acd09b5) (w 0x259435f84050456 0x3bc42a14acd8eea 0x1e92703c44d0126 0x118c55e84b50332))) (q (q (w 0x21e44d68107094e 0x385e43b84051106 0x338c3ca82751b39 0x37bc3ca4d9d8652) (w 0x1afc4bc4ce399c6 0x37da4bcc6cf0da2 0x37be00386cf11ce 0x24f6197893d175d)) (q (w 0x26c452e8df51981 0x22b26fac13d116a 0x3156451887718aa 0x1e4a55bc54f156d) (w 0x350430188cf1a7a 0x1a69ec329135a 0x67c23186950e16 0x13bc69e8107094e)))) (q (q (q (w 0x282e4e58a0a8e17 0x282a385c1a90e15 0x14941a58a6b08c6 0x156c3f187f10a42) (w 0x1a385c4ef0e16 0x1a628c4ef18a2 0x39c0c78d3d813e 0x15745fa83d10952)) (q (w 0x18dc14885dd0baa 0x1a1c3308769065e 0x339c6d3871312ca 0x14842928a0b08c6) (w 0x614277834b18a2 0x28240034c51827a 0x166c660870f1406 0x1c2c09e8c5110fe))) (q (q (w 0x2bdc5da470b89de 0x35140034c518352 0x35061948d730f96 0x3ec3d58303175d) (w 0x35045fa83d10952 0x23cc7148c510fd2 0x21dc71d88ad0ee6 0x1c2e277870b114e)) (q (w 0x26dc628c3cd191d 0x28542318769094a 0x1c0c6a0c44b14d6 0x316c6aa4d459362) (w 0x13bc194819b1082 0x166c2258ac09083 0x2a7a62dc7f10fea 0x120462d8de90e36))))) (q (q (q (q (w 0x14c42dc88411be2 0x2b04240484189de 0x21fc225859b1c2e 0x13bc42088791106) (w 0x1c2c62a85310b72 0x6dc719448189de 0x394c2cd84051602 0x1d52385c4810002)) (q (w 0xf9c10886171046 0x1da429e85b11436 0x166c40687190e86 0x1c0c1a783510896) (w 0x21060008d451362 0x2102560ca031411 0x1c2e24084ef0e16 0x1c2c420c0011c51))) (q (q (w 0x11dc15544818902 0xad466286228e17 0x2ed2580c5210a4a 0x316e1a5897904ee) (w 0x351650a8acd0ed1 0xd2c62d81330fa2 0x316e2778cab1bfa 0xf446aac5cb0811)) (q (w 0x2c045fa8a0b0b02 0x1c62d85210a4a 0x1d5262dc481056a 0x1c240034dfd87ce) (w 0x37b66f68cc09c2f 0x369c19880c7065d 0x2a7c391871b0cc2 0x30aa063ca9f129a)))) (q (q (q (w 0x129c53881070a9e 0x29ac3b484630eea 0x2be41948405142a 0x112c71e8956929b) (w 0x21e24a6c94d116a 0x25364a6887f1a82 0x14f41bf82111bf9 0x112c38c87431436)) (q (w 0x21fc43c859b101a 0xd2c1a78351100a 0x2036304894d0423 0x1fc409e8979018d) (w 0x35042dc881b10fe 0x14c4108880d1be2 0x120430484ef18b6 0x1d960668764818f))) (q (q (w 0x2a7a406c3171a1d 0x6ac063494d92a6 0x1a4bcc0c71c6a 0x156c6c884ef0d06) (w 0x166c560870e8ab7 0x156c1a987d11982 0x1c4bc84ef1b22 0x174a2adc0c7036e)) (q (w 0x22d2341c6230ace 0x39c66081770896 0x26ec6738463094e 0x317c09e89250d0e) (w 0xca400381b3182a 0x2b06076890282ef 0x156c29884ef02ed 0x1c2a063c979018e)))))) (q (q (q (q (q (w 0x189c2e985d50632 0x9dc003417795ea 0x1292385cbb50ab7 0x123424c89798d06) (w 0x1dcc479870a982b 0x31c43b84ef1c76 0x6ac6ba8be68e17 0x6dc3e580071152)) (q (w 0x1c2e38580c70652 0x12042778bbd1151 0x31c38588a30896 0x25a40878006818f) (w 0x29544e188d1080a 0x31c457832909de 0x41c6e887f68903 0x16046aa470b81ce))) (q (q (w 0x12a43858e2b1602 0x2fd450583d108c6 0x13bc24085210a4a 0x120606388af1196) (w 0x1a385caa915a1 0x1c2c3fb819b1b3a 0x22ec22588d1080a 0x13bc2408531115e)) (q (w 0x2ba2240c0c7110a 0x368438989110356 0x6dc00384ef14aa 0x2342240c481018e) (w 0x13bc24088bb15ba 0x1524063c0c7115e 0x295600082aa8903 0xd2c3b88df50fd5)))) (q (q (q (w 0x29ee53d8ad09553 0x21e443f87e3080a 0x2a2a554c4ad1552 0x220c45c87f51bd2) (w 0x13bc25681991552 0x35dc24984d50a62 0x13bc62a80c70902 0x351445a4a8b8902)) (q (w 0x21fc13b89569553 0x8445548e390896 0x1dae3b588a28423 0x18243b58211000d) (w 0x31c25684ef1516 0x2d743f842118902 0x2a2e0be892c8ed7 0x376a554c0011361))) (q (q (w 0x22d420284ef033a 0x1352574c5311146 0x35dc2988b5d835e 0x84406384810926) (w 0x3156049801a977b 0x1cb262dc59b1411 0x2b043f846658cca 0x1dd462d87b310aa)) (q (w 0x1c225853d0e32 0x350401880069a83 0x14c425684ef033a 0x1502018c4c915d2) (w 0x22a40ce87e91caa 0x2ef426480310f56 0x14c425684ef15d2 0xc610880c70902))))) (q (q (q (q (w 0x1faa108c40514e1 0x1fda574c8a31bee 0x23442028a7b0332 0x13bc26a88af1176) (w 0x124c6bb8531095a 0x2ef62408031018e 0xbd408a848308d1 0x196442d80e70e0e)) (q (w 0xf34013892d0956 0x118c53788e30116 0x4f409f84db0fee 0x368420281230282) (w 0x227c41385b911a2 0x26dc391867b115e 0x1ee42a0871912ca 0x2ef427784ad0992))) (q (q (w 0x120401888bb110a 0x29ec3fb4483818e 0x234420284ef033a 0x22ec24184ad115e) (w 0x31c01884810a62 0x31e1a48e148063 0x41c7148de30e05 0x118c00384a911c2)) (q (w 0x13bc0d48a0b07a2 0x25cc4b8851f0a46 0x120601883290a4e 0x38a43818a5d1319) (w 0x23cc1a48dae8907 0x374438987bb0fc6 0x382a53dcd9109ba 0x1eac43b87e90606)))) (q (q (q (w 0x39c0038a7b115a 0x282c1e884630952 0x39c07d848294f7 0x120453d83d10952) (w 0x25c428f852309de 0xc4194852712e6 0xf4e1e989228903 0x38a47198b7f0e05)) (q (w 0x24a44d8448392ca 0x242a491ce330e06 0x2a7c43c87cd0692 0x13744b287110e32) (w 0x71c050892d0246 0x41c253820908c6 0x29ee57f8af91246 0x8ac099834912d1))) (q (q (w 0x2dfe45a87cd1af6 0x1f545decb45164d 0x35065bf844b059e 0x351643f89290f89) (w 0x6844708d4110f2 0xb3a53dca7b000e 0x1f2c451844b0ab6 0x12042778a7b10ee)) (q (w 0x1c0c56e89b094f7 0xc0c0cc87b095bb 0x22cc463887d1c4a 0x12a400383d116d2) (w 0x35062778add020e 0xf4425481071c51 0x12046a088a716d2 0x278253dc03114f6))))))))) (q (q (q (q (q (q (q (q (w 0xd246fa49e18692 0x350643c87cd0fd6 0x1f444678bed0f65 0x2a7c38c89651982) (w 0x35564b28b8297db 0x3ec253846309ba 0x248c6a08d4517da 0x242c7144bed9b22)) (q (w 0x2a7c5c9895301ce 0x1fa41a48d730896 0x2fb443b87cb1146 0x2fb653d848109de) (w 0x1fac5b4864b14b9 0x192e27788b3116a 0x35543b5cce70ed5 0x14a450584630c96))) (q (q (w 0x192e27780310a56 0x29765f68a7b0902 0x23cc4e8855b1825 0x112c54f87230e3a) (w 0x297445688771146 0x20f2240c4ef0902 0xaac2ea483d877e 0x29ee0848b2a94bb)) (q (w 0xad4595c58112e1 0x16225f6c5eb0c46 0x3dc1914589820e 0x159c61c84a9058e) (w 0x162449c89b31866 0x17ac52586230d36 0x464254458995f2 0xc5c49c89b30ace)))) (q (q (q (w 0x1a6c4bc8477038a 0x2fb42c485eb0c46 0x46619480310902 0xad408c858116d1) (w 0xc424085eb0c46 0x175423b8a548233 0x25c40f8855d1396 0x24e656e8e288903)) (q (w 0xaaa52ac00109de 0x339e25385d701e6 0x464194848114a9 0x8ac39b4a558062) (w 0x33408547379ca6 0x129c54c85d719ce 0x153c39b8e2899cf 0x118c23b82ab0baa))) (q (q (w 0x39ec194800719ce 0x295441e81ab0002 0x1cde08c803109de 0x1cdc293819d0c95) (w 0x471480310232 0x6ac41e464b8232 0x44918e288e6f 0x464325856312e2)) (q (w 0x46439b89238062 0x9942d784388e6f 0x1c1158a09013e 0x280c729898d080a) (w 0x1c4c387897f0df6 0x118c7148d9109ba 0x248c00083bf1416 0x17c408c84ef0e6e))))) (q (q (q (q (w 0x31a22d7c0310c96 0x394c4c684051a7a 0x1dac38786fb1552 0x282c231819d1c52) (w 0x149c2f8811909de 0x192c01885af0a56 0xf2a2d7c1190002 0x147c29184810ac6)) (q (w 0x38cc733898c8903 0x38a4325c9b10e06 0x248e2bc8a868e6f 0x4fc6348b6316bd) (w 0x324c2028c8f0282 0x1dac1d087d90fe2 0x1234252476b8896 0x10bc2c085670796))) (q (q (w 0x292c0bb8e71194e 0x16bc2f582b50c46 0x46601883290232 0x21e22d7c4bf12e1) (w 0x120c38c4a5596fe 0x101448944838a82 0x13bc52a80069227 0x25ce4b985ae94ab)) (q (w 0xca4018811914aa 0x1de435b8c9a94ab 0x48c099854f125a 0x330411585971c0e) (w 0x9dc5fc4b63880a 0x2d8a5bfc87f0fa2 0x150438c89650eea 0x1a7e34f854096c7)))) (q (q (q (w 0x1c5bf8b631b22 0x12b42778a550906 0x156c5c244838232 0x120c43b88a30f96) (w 0xc419484ef12e6 0x256a241c119095a 0x2a2c0458c9b19fe 0x295461387ea94ab)) (q (w 0xa1c00382770456 0x22d46bd89b10c06 0x21e447e88b90b72 0x14ac29381191166) (w 0x165a52ac0310906 0x1ba432885510396 0x9c3758141027e 0x238c5af8cc1073a))) (q (q (w 0x1c644db89650eea 0x10142258a6f0a7a 0xcac4ce413f8e06 0x112c53e853d12c2) (w 0x22c64d846311c2 0x13bc0838a8b1446 0x25946fb876a8283 0x1c8c38c8911136e)) (q (w 0x50627781410a82 0x29bc0458a8b18d5 0x1c0a0887f080a 0xf0c1eb813f050e) (w 0x12b42dc84ef09aa 0x244c45f41418926 0x13bc0a088fd1396 0x14ac2938119095a)))))) (q (q (q (q (q (w 0x50652a80310906 0xc0c143ce25000d 0x228c47e87ab0657 0x50445388ad10ee) (w 0x13bc24185270a56 0xe420a0c1190062 0x12fc240448397ba 0xc408c81411552)) (q (w 0x68c32544818652 0x135429c8001000e 0x50408c8493107a 0x4fa29ec4810a72) (w 0x2da41eb80010b72 0x13bc29e837d1316 0xc40a08119095a 0x21040a0413f8902))) (q (q (w 0x8ac003413f827e 0x1f346bd813312d2 0x1c620a0c4c1116a 0x4cc5874481959a) (w 0x150438c84810fa2 0x12b42778141000e 0x17ac2498c390686 0x46409f84c10062)) (q (w 0x21dc2ad89608283 0x30e41a184ad09de 0x228c01885eb0926 0x46409f84c10282) (w 0xc742c18d788903 0x120473d837b1022 0x13042498c390282 0xc409f85eb0232)))) (q (q (q (w 0x136c475887c8283 0xbc4202834306fa 0x273c45f898b08c6 0x5045b488a71396) (w 0x4fc262803109de 0x152467b40318232 0x4661dd83bd0a5e 0xef46de8d390a59)) (q (w 0x149c569413f8776 0x174c08c813f0bd6 0xea41d283bd1b1e 0xca401883ab0772) (w 0x1b3c6fd87028063 0x38cc4c6838f0256 0x2f943018e488233 0x4664d681190283))) (q (q (w 0x1dd456b854f0421 0x35ac535876908c6 0x21c43e1885d06ba 0x355c719431d90d6) (w 0x1b444c18e2b0e06 0x12064d68bdd071a 0x13bc24081411359 0x32b404f893a8283)) (q (w 0x260c56586390246 0x120613b838f0da2 0x23443fb83e11cd1 0x4ac6f643e18fae) (w 0x120443f87c50fc6 0x118469a448187c2 0x15544cd84810686 0x50453f8ba7054a))))) (q (q (q (q (w 0xc418e854b0a6a 0x1524655853109de 0x13bc08c41418a62 0x3ec4ac8d0e8233) (w 0x6944708119054a 0xc740a085350376 0x46627785310062 0x4642468a471039)) (q (w 0x36bc2a541198a62 0x1f2c1ae85311956 0x1dcc4798877115e 0x1f2c1ae84ef1b46) (w 0x46608c8877115e 0x21bc18386031089 0x377a0a0c1190062 0x38cc4c68a53163a))) (q (q (w 0x6ac0df83e11ca6 0x32ac298854b09de 0x50608c8141061a 0x4640a083071c51) (w 0x1f4459687f08233 0x1f820a0c4db080a 0x362a183c85d12de 0x21743c1830d889e)) (q (w 0xc7643588710f86 0x1186202844f1c85 0x1206470887f0f0a 0x337c3e884610ef1) (w 0xbc403a82250902 0x64431585db1942 0x17742b4856f032a 0x2bfc4bc84a5094e)))) (q (q (q (w 0x34fc311446191c2 0x18dc20285dd0f1e 0x25944c189d109b6 0xe3c36786d10daa) (w 0x27dc535453d86ba 0x14f443f8c7d0902 0x50c48e455591c2 0x1e5c20282f50287)) (q (w 0x15543e887c50f82 0x118657f846108c6 0x113c0498c8b0d9d 0x1ee43ca84051886) (w 0x118444288d110b6 0x41c4cd87fa88c3 0x2bfc18e84610aab 0x13040d281a915f2))) (q (q (w 0x25e453386d0863b 0x14f41ae8463071e 0x14f62028ddc88c3 0x1e12325c7d10ef2) (w 0x118443f87e3163a 0xf844708c5f0c96 0x1dae1ae8dae88c3 0x18dc23185dd12f1)) (q (w 0x1b444b289830282 0x18de1ae876b0d9e 0x27c07682f518c5 0x18dc3dd87c10f2e) (w 0x1f8c6358e368c6f 0xf8431b87c510fe 0x293c1298d348c6f 0x5a46b7806900de))))))) (q (q (q (q (q (q (w 0x29fc5d38387009a 0x18dc5a48295054a 0xc7418384610376 0x32ac01884ef0a96) (w 0x14d4218840f056a 0x14c408c84c1182a 0x94e4af8dae809b 0x22a41ae8d570a96)) (q (w 0x13445787cb10ee 0x1362988cab09de 0x1f0c3f08b1d0f05 0x894594429590d6) (w 0x118c091802d1962 0xb60a08cc114ea 0x1bec60b8cf50871 0xb4389870f1222))) (q (q (w 0x502016cc5f080a 0xf344dd84a508c6 0x4ac0c589c10d0e 0xb43c787f1089e) (w 0x9e4325402d98be 0xb662f802d0ef2 0xa540168311051d 0x2ba016c60907c2)) (q (w 0x2444337818b02e2 0x9e42da864f0e9a 0x1fa43c5859b089e 0xb445787cb1152) (w 0x6fc260854b18be 0x13bc02681ab037a 0x14c408c8cab0062 0x1362028e06805b)))) (q (q (q (w 0x2e3a08ccdc31961 0x234062414181f2 0x10e426d8cc100ae 0x150c38c89b712ca) (w 0x1f643bd8405089a 0x1ef2046c7f10fca 0x118c59a40c59256 0x28f20b8c4a70952)) (q (w 0x74a147c2030212 0x34d45b2806f029e 0xc1c1a18770860f 0x218c4568e29051e) (w 0x18cc38f85de863b 0x274450187690422 0x136c1ad870f12ca 0xf862cd840514d6))) (q (q (w 0x14842928d191415 0x1da430b837e881f 0x1ce43ba89530e86 0x842230c44b0b36) (w 0x103c4328461156e 0x217443783e108c6 0x13bc434886b10e2 0x1c3c501821087c3)) (q (w 0x38ac381840509b6 0x118623184ef0a9e 0x14d61478181060d 0x103e2ae840f08c2) (w 0x26b413286ab0905 0xcfc4708c5f044a 0x5f40cf81b1036a 0xc1a230c0070302))))) (q (q (q (q (w 0x11841478a810eb2 0x13bc56e440f881e 0xc401683e1081e 0x1c0c2028c0888c3) (w 0x26c44c6809f0a97 0x12b424984d50332 0x103c6bb800708c2 0x14d4018802d07c2)) (q (w 0xf86018802d07c2 0xad42e586e117e9 0x14942608b011416 0x253439c440f8a42) (w 0x53c0e9833a88c3 0x118410845219256 0x1186435887110ca 0xcec19f81531255))) (q (q (w 0x24c712878c8a4b 0xe4436788ff04ca 0x32c40cd88e10902 0x173431482f10642) (w 0x24541ba82371332 0x89400384a70cc6 0x24ac64681d28643 0xc1c2928321046a)) (q (w 0x118425285671532 0xc4016840f0a9e 0x2472190c3e109de 0x21e44c282110e66) (w 0x1eca292c8bb116a 0x342443f88551886 0x1c8c38c88f30eea 0xcfc11285250a82)))) (q (q (q (w 0x12b42a781d702a6 0x14d40a78c0a8a6b 0x103c2778307000e 0x8443f8414f8992) (w 0x24443ba8db70fee 0x14942a087230e32 0x12ac0738105000e 0x12b40a783d5051e)) (q (w 0x103c2a784610642 0x13bc018802d07c2 0x215456087b2829f 0x149624488ba8643) (w 0x11840a785d11c01 0xb41f0840f0a9e 0x324a0a7c4ef0062 0x1ef2190ccc10642))) (q (q (w 0x118665881190022 0x14d61528d5d1d39 0x53e0168181029d 0x1c2efc59b1c35) (w 0x21ac438885d10ca 0x94e1298a148c2f 0x390a31bc28f060d 0x22d43c6840519fe)) (q (w 0x98c1788e968c97 0x1c8c479897f0722 0x160c325844b0a86 0x89411a848113de) (w 0xa3447080491256 0x6640cd833d067e 0x1482024c0070296 0x173c51c448182a6)))))) (q (q (q (q (q (w 0x27bc5ba8cb10a43 0xcf419f892b046a 0x30341e384811816 0x1b8616a83908d57) (w 0x185c60680490d55 0x1aae1e384ef081e 0x3e40be85210679 0x185c3558a99171e)) (q (w 0x185c31b84ef081e 0x14860c084ef081e 0x319a355c4810189 0x1fac3d68277013e) (w 0x1c7e43c884f130a 0x3732399c0ed1b6d 0x155c15b824705aa 0x2aac7128e1b1b5e))) (q (q (w 0x21fa3b4c1c904ee 0x7d43b4857718a2 0x25fc4db844b069a 0x1504391871911e6) (w 0x27bc10385830e3e 0x120419f8225046a 0x12b40038c0d0d56 0x303402484c9060e)) (q (w 0x15044b383208093 0x12b4091814b0e3e 0x22c60e864a8643 0xcfc4708197044a) (w 0x3662355c19b020a 0x27c481876985ba 0x112c0fa85770cfa 0x19f448c834c8cfb)))) (q (q (q (w 0x1c744bf89b713a2 0x1c7c2a087230e32 0xa3c00383210d56 0x103c277804907aa) (w 0x60426484ad078e 0x207429686170a42 0xf842078d77029e 0x126016803109de)) (q (w 0x389a0a7ca7b1c4d 0xff2190c8ad060e 0x113c2c2878b008e 0xdbc3278811087e) (w 0x53c190834306d6 0x2fd41e8883504ee 0x22bc45384ef1a32 0x11e45688a910ee))) (q (q (w 0x13bc023831d1145 0x11e43b8863115e 0x103c4518e1b1069 0x21dc454859b008e) (w 0xc42778049115e 0x14474a4047805a 0x1182024c865000e 0x124c5ae414f835e)) (q (w 0xd9c19e85d1029e 0x6bc26a8adc829f 0x1204277814f103a 0x1241b38307033a) (w 0x11c01881b71aee 0x6bc192414f805a 0x8dc14f81e71bfe 0xd9c0be833f067a))))) (q (q (q (q (w 0xc4024828f0012 0x53c023802d036e 0x20d40288e288093 0xb402481b71146) (w 0x1d0c4914049808e 0x1e8c4db84ad175a 0x3a2c5608c6914de 0x144422819d0fc2)) (q (w 0x2194202859b000e 0x192a028c86b10e2 0x1da46db414f91b6 0x25fc48889b704d2) (w 0x2342a187230e32 0x8940a7408d98be 0xd9c0be81b3067e 0x112c112808c829f))) (q (q (w 0x13bc0be81b3067e 0x1c0a7836702de 0x1441b38637033a 0x1fa2028c40f09de) (w 0x20d44268ac1033a 0xd9c0d786370f56 0x103c02888631146 0xc427780470092)) (q (w 0x52c5eb402d805a 0x123424c8dc0808f 0x14617a8e248093 0x12643318a4b1acd) (w 0x28dc555408d891a 0x2fb4749414f9c4a 0xb443485af108a 0x3a2c717429f8062)))) (q (q (q (w 0xbd4586431d8fc2 0x30e43d187230686 0x12b424984c90a82 0xa1a190c86509de) (w 0x13bc190869b05e2 0x17ac42e8865108a 0xc865d285bc850f 0xa1c192c52b16d2)) (q (w 0x21a40168e950bd6 0x3a52143c031053e 0x15940bb436b8062 0x69c53641778c46) (w 0x1c18e8177095a 0xb42f5886310d6 0x17ac19280310f86 0x21a4016828706d6))) (q (q (w 0x5de018829f10ca 0xa1e3e28e2d10fd 0x120a14fc603118d 0x393c4e4436b834a) (w 0x23cc1b587f5013e 0x101413b84db0e26 0x180c45688cf1106 0x282c254846301ce)) (q (w 0xa7c4b885af07a2 0x1c28f852309de 0x36dc3ef43e1805a 0x1c4c479891106d6) (w 0x12a423180e709b6 0x16bc13b83d11416 0x2154423840512e2 0x1c1f0884d10a6)))))))) (q (q (q (q (q (q (w 0xb428f852309de 0x2af407b883a86d7 0x12b424984d51506 0x1c0c56e84050896) (w 0x20f42778e291362 0x180c45643e186d6 0x2a7c4b38e5e881f 0x26c43818e33131a)) (q (w 0xdac27783e1081e 0x304c13b882a87c3 0x1c8c38e88f313a2 0x213c423844b153e) (w 0xdac27783e110b2 0xfe468e826286d7 0x17343678a0b11fe 0x2bdc32184830b9e))) (q (q (w 0xcf40cd82251902 0xdcc0a58199067e 0x38921f0c00707a2 0x180c3fa82771c9e) (w 0x14ac27783e1135e 0x262c5b485270a52 0x1c016836b06e6 0x2d1422d440f82ee)) (q (w 0x10141f087df0896 0x213442c884f10aa 0x14a42958007081e 0xdcc4c58b690a4e) (w 0x26b4016836b02ee 0x32a45e3876686d7 0x135449c43e186d2 0x68c27783e10be2)))) (q (q (q (w 0xdac1b4898b12e2 0x1c39b802d02ee 0xdac1b4898b12e2 0xcf2207c02d02ee) (w 0xf8408585cf1c8a 0x11dc0d581bd06d2 0xf041e88a0b0952 0xda44c583bf144e)) (q (w 0xdac0bb840f107a 0x28842bb440f805a 0x2d8408c810b07f2 0x302c19e85cd0b9e) (w 0x149c1b483e102fa 0x2da40ce81af07a2 0xdac20783691316 0x1fc208cc177005a))) (q (q (w 0x13045f6417d997e 0xa1e143887686d7 0x782046c4930119 0x2d405081e18146) (w 0x24546bc8289043e 0x1cf40f042898aca 0x30ec054849f032e 0x199c14489b30ba6)) (q (w 0xdc41b68d5f038e 0x17ac41685eb1872 0x23429784310856 0xb408c836b02ee) (w 0xb408c836b038a 0x78648a8ec6811b 0x25e42468c3906e2 0xad434d8a4b0636))))) (q (q (q (q (w 0x5dc1b5808d0992 0x23601681190bd6 0x25c4722810b188d 0x12344bc42898356) (w 0x2afc60882891872 0x292c18c831f0112 0x10bc5d2869b0c46 0x2341b48d7f1316)) (q (w 0xb408c85eb02ee 0xdcc4c583208113 0x262c5b4852b0bd6 0x5dc08c808906e6) (w 0x118c0a14089805a 0x1e8c1818a0b000e 0x21ac437885d080a 0x6ec0d28294811b))) (q (q (w 0x148c28f8973011a 0x118c569408d89de 0x238c26d8493079a 0x1c644db89651566) (w 0x219420284ef153e 0x224016808d107a 0x236018886b10c6 0x1244263832b0f45)) (q (w 0x1014432885d10de 0x2342938b6910d6 0xc4277886910c6 0x29ec5f1408d805a) (w 0x25c42d78b651a6a 0x1adc54085630eb2 0x101463884da8233 0x21fc63187f08287)))) (q (q (q (w 0x5dc0a18dea82ef 0x10fc22c8c5f11c2 0xdb448a821f07fa 0x3ec1788a2d1952) (w 0x172c556800701ce 0x29fc2aa84a908c6 0xf4450585710aca 0x15744b885af051e)) (q (w 0xb427785230232 0x46604680890092 0x1be5b2806f1a69 0x4c55683130389) (w 0x18fc1b6837119f6 0xa3c2aa820900de 0x14bc1e382a5005a 0x22404681190092))) (q (q (w 0x1adc2b785ac8233 0x22408c800b0022 0x8dc1e98a2c8233 0x262c0378d370796) (w 0x14ac1b983071a6a 0xb404680490232 0x23a46d740498112 0x4660d987c2811b)) (q (w 0x12604480010091 0x30e439183431891 0x162425684930a82 0x17ac2778007063a) (w 0x1f0c431802d0092 0x21ac018885d10ca 0xc4016804906d6 0xb402485eb064a)))))) (w 0xa1c03110d2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16644579511),(2,36271648783038509220282407),(3,46),(6,76171513983568989845381297),(9,1026919682631073931),(11,747788929053632133517843759151),(13,657604719695413264),(18,91284746309640615218200616),(22,1135040711592984770),(24,133605495619643),(35,842260552029945991),(36,1117026313083502786),(38,3948040131521341153297),(40,3579082717203190374425),(41,102816686727315),(45,100957481266341228285886534),(55,1094478076094898315),(61,1360122824748253201),(63,1116971880478531599),(66,183624951971854),(67,774704908217745549),(68,1094496220117221558),(70,157784281153583),(74,122406174417886809864421391),(76,950361788171845811),(83,76472970675220451356410024),(84,1026919683100868776),(97,155186539079191546771280519075977541050402),(98,8965991420965225054342),(99,2398342467801598631953),(106,116010826260627),(108,1771099123350428139534),(111,940939013525403965817992208413),(113,64079857665644473118539925),(120,14462490561363849658374),(135,1135009369000632363),(140,869296992395149340),(141,1089950282311655439),(146,123615100178952994481725446),(159,1135040711592984771),(160,14496768135),(161,8966113035200279085242),(162,1026919682631073959),(167,75263601701350254404042799),(168,1094495670428213395),(179,837756402579759239),(182,124808663982230),(184,7969669030370274263054),(188,238056951521328),(190,119857371242526),(195,32342123342417760127991822),(214,76473745596115677668245698),(230,5821333838919109726230351664373774),(232,873790146729820294),(233,873792345753075846),(234,873796743799586950),(235,124804368777350),(238,13355929156955920621615),(239,14905419600110310195234),(240,76473745663674068514472104),(241,873793445264703622),(242,614076899472173896322188918918),(249,563008781253206033),(253,1324087979945549830),(258,1044959372861030585),(264,1630371791766306907),(272,15638143161),(280,163425616307353245215308726278),(281,10994736881380184383498),(283,11544125578),(284,12483649674),(292,68915671624569631903293579),(293,11879669898),(297,4612167954169413992495),(298,87421308977176),(300,810742502202245148),(302,1117027414004105366),(310,122105197422654854925770786),(312,986403780672577695),(323,65893541421333718189203470),(326,12886352016),(327,133603213631623),(329,11585118260682304167978),(332,36272091640008663909163026),(334,111230362752390482434555965),(335,16644874295),(336,9003105606938620502163),(341,837769598330101906),(342,1089971177462849682),(343,106115153797167),(345,120411020255379),(346,16711983320),(348,14020966716625669070901),(350,128150416794022560659816468),(351,102816753819818),(356,23624097889),(359,29319845686888028321480733),(369,1139547609687875765),(379,96723215973965195295293487),(380,9150449851754151936057),(384,1000352270272718893990199705629),(386,2434136757675242939008448914014232),(387,73449401725068868234485894),(388,468427693466443793),(390,4612167954169413738513),(391,133606300934298),(422,11142698198513597366310),(442,103366643605651),(444,66498041301226114029617291),(447,1657393389530579041),(450,9298140900131283918875),(451,76169411027718040785748122),(453,4612231013360290201648),(457,4612208495362153349176),(475,297140067504077441804152619062),(487,179225227747334),(496,76473708774670279739097240),(502,133605361328329),(503,9150593983438795243670),(504,133606300934345),(505,4612167956919199686685),(506,9298280542511763652752),(507,842273746773524627),(513,8929273572655531221172),(515,247615514018863101733507317766),(516,1121523865732448454),(517,23623114840),(520,13691871370),(521,14631395466),(526,2398346975798534291481),(528,1734183115005848895502),(546,193522167455817),(548,1837513182952955910),(553,1657518184167383113),(556,8412728724089973784721),(557,436897547333001247),(559,15034097808),(562,4612208486566060326968),(564,1522279351851835410),(567,601707171482019217629267410998),(572,1089990971155439762),(573,1089990970819895442),(577,11807033199947460124720),(580,123153691811936),(603,297135835857880420980431011864),(613,123708749971502),(614,9187505488733100589209),(617,136902688039065),(625,8043645193034236928064),(626,1008912429939949584),(645,2515266406971510306941989988876316),(658,138553498378336),(664,1135030266232520860),(665,3023201),(666,75264598411050421000175785),(669,1012735900393173226457181380626),(670,4612167953618516975630),(675,37782879903088682849665072),(677,9150404769024540606478),(680,23757471843),(681,1982691),(682,8965959893569145815174),(685,532529),(687,1135044011536949417),(701,15906463915),(702,8929174493463661822102),(703,1621361843598065704),(707,136355079848104),(711,1504261105924137030),(719,1558361475654434842),(721,307042076882487431396084695084),(723,13614057440757258764296),(724,16913375404),(725,15906472108),(727,9335079445721964552386),(737,1121530463204868153),(740,1139547610493149365),(751,4612167956920005042223),(754,11142315338119512449041),(756,15053083660431359901748),(764,76472970648196653763477643),(765,1117027414004367540),(766,9187582036731216961680),(767,1135043461982617780),(771,213863065600054),(773,1139544311488749772),(780,15200662105623265550384),(781,102816619479187),(784,9298140884736309698590),(806,14351864145614343323654),(808,14499438098204019736582),(809,1022417731935420554),(810,14315123789751604543522),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(814,3023169),(815,3514655),(816,3547451),(818,2957581),(821,3481873),(822,3514641),(823,3547409),(824,2434178864865653355518960026845218),(825,10588723865274370416666),(826,2351385),(827,3449113),(828,3514649),(829,3547417),(831,8412728729038447386818),(832,11585118260681968443421),(833,9187577560621595115719),(834,9298167921730390851631),(838,136905573728409),(839,238054401105934),(840,1139516820879220912),(841,14647165183078376472610),(842,9298140903431966556219),(843,14499591248083033849922),(844,219910379552822),(845,1139547611231617208),(846,1139544860908814445),(847,3948040131521341489178),(849,3350823),(850,11031603344631304355874),(851,1121523865732448457),(855,3481903),(857,37782326473739374294351901),(858,481938492549734426),(860,1504255606821888014),(861,215512333041718),(862,80273610948654),(863,3383611),(864,37781330205429361757511722),(867,37782879880552540019073050),(868,2515266397298923014271456770277404),(869,3350845),(870,80273610948675),(873,1121529912979316941),(876,468418346074177584),(877,3187015),(878,2028448957264014187361744988487686),(879,222109402808374),(880,1441187618577842215),(881,224308426063926),(882,14942313105852063088706),(883,15052993570294320398402),(884,3219811),(886,3285319),(887,3318087),(889,55497419007053436558229601451265015874),(890,3219787),(891,4612167947572948107278),(893,3481935),(894,3514703),(896,34458075586179676921987090),(897,16644489322),(898,3318099),(900,4612167956918193053743),(901,29319845736435871566487583),(902,2842911),(904,3514715),(906,14094360711),(907,711649014735487006),(912,1089951383434608754),(914,6899798441129537486876),(921,1288059733152096281),(922,3416427),(928,1116972981198831736),(931,59380608016472),(932,80273610948714),(933,133605361385622),(935,8929070911221921120426),(936,76473745663674071132086466),(937,202317119365137),(938,36271648728982117673140258),(939,136355885244595),(940,136355885326525),(941,123709354041488),(942,2842959),(943,37781108803954885181751310),(944,14094090375),(945,7158165463546727645322),(946,102266997989527),(949,1441220604597755933),(950,1441187618846343197),(951,13577366647034033340433),(954,3383659),(958,8412710713539151020189),(964,103366643826860),(974,684627416971264024),(990,102816283836554),(991,486442091975933969),(1005,14161502355),(1006,6715326495144419672203),(1020,8412701696994047139994),(1021,824241204979908742),(1023,819735405792378934),(1025,1089990966658588807),(1027,864771402066083904),(1029,66497856896835771717288075),(1030,136901480038553),(1032,981883686357368922),(1034,1008886590141939808),(1036,486432744583692336),(1038,133605831188693),(1040,133605831123122),(1042,360328654200455182),(1044,1135006073687965820),(1049,1657522583018905645),(1051,237499880882190),(1052,76473708738656327737770163),(1057,15089887047994768236578),(1096,333304857412976654),(1104,1134987379708313724),(1132,133605361385670),(1133,123154966773809),(1134,13429788191944845393964),(1135,1094475876803010707),(1136,12886081585),(1137,183624952004678),(1138,11142049619144025038865),(1139,3383583),(1142,157784281153584),(1143,1288079525166702614),(1144,702619822093459483),(1145,3547457),(1146,1288059732078313497),(1147,157784281120816),(1148,8264979067335235330075),(1149,9150593986187708997784),(1151,3383599),(1152,436899743470403606),(1154,109415830158160997132918812),(1155,3579064711049407315982),(1156,3579064711049407315990),(1157,129361814882671981649944602),(1158,133605428519114),(1159,202864257859631),(1160,3547423),(1162,124806650757288),(1163,2515288693821595256373964144181282),(1165,37782879826509344557883406),(1166,175926222979119),(1167,2482463),(1168,193520556769297),(1170,1288079525166702606),(1171,11142315338119512449038),(1172,481938492549980189),(1173,8965991420966902775942),(1174,100615985512590),(1175,117570471193471488694116358),(1176,1135043461982617785),(1177,67706708735801725997678639),(1178,1094495116645810315),(1179,1288059732078305294),(1182,37781330209935160945033242),(1183,8154325639884241059904),(1184,292764765259087886),(1185,216198623187427350),(1186,136904768422041),(1187,1139547611231568050),(1188,2398346971950243561486),(1189,851266649557827642),(1190,28790497372),(1191,4612172460518827057181),(1192,111230362982079015998128236),(1193,3514721),(1194,2892097),(1195,37782510941179012280967216),(1197,2951812344557387202574),(1198,157786428899408),(1201,130304007536784),(1202,3383643),(1203,2892123),(1204,27808651491857247890653210),(1205,3416379),(1206,2580767),(1208,9335079445721964413122),(1210,878304192523108507),(1211,14765744323),(1213,16980418780),(1214,3122240455364105195389349438561857214248787978),(1215,3547439),(1216,9335079443522806939842),(1217,3416445),(1219,1121496924475826326),(1220,14315123807345938333762),(1221,16980418748),(1222,136351656951838),(1223,134156727894211),(1224,869297544769192109),(1225,133606032556210),(1226,16309330098),(1227,1139516821147631770),(1229,8965959893569145757830),(1231,1589797059895279630),(1232,2398346971951317467174),(1233,10552519480646496935958),(1234,842260551895662682),(1235,1597590),(1236,981871590654828571),(1237,176476985540622),(1238,136352328237120),(1240,136354475720800),(1241,1139547611231699122),(1242,2398346971951317434382),(1243,3383631),(1244,2892111),(1245,3416411),(1246,1139547611231748312),(1247,2744607),(1248,360326455177199633),(1249,1134992872366907451),(1250,8929061886975671803965),(1251,1026942225639629000),(1252,2398328957551734079502),(1253,16309330130),(1254,106115422937269),(1255,16711983288),(1256,3481969),(1257,1135030266030686301),(1258,94905289007684416478355482),(1259,238048629948463),(1260,1441187618644942865),(1261,2398328957552807952398),(1262,648550785223090219),(1263,102816753819802),(1264,1855518784564428829),(1265,130306826453197),(1266,16616688737389691836617105506075492358),(1267,11142315338119445266446),(1268,2398346971951317467150),(1269,8265127720761850642528),(1270,175934544551992),(1271,1026919682631098536),(1272,264938815665515144167096033306),(1273,1116994970223206443),(1274,990912328639144095),(1276,14020088509751603503133),(1277,120960977158219),(1278,76472970792326687528386754),(1279,1117027414004408500),(1280,120960977428627),(1281,3481963),(1282,32342381569829139229523994),(1283,139104060407989),(1284,13355929156955450859567),(1286,139102986403949),(1287,1139516820879220880),(1288,14698438810),(1289,202326045761616),(1290,1711436585058926652),(1291,102816283836459),(1292,133605361270938),(1293,1657393389530382384),(1294,134706416558269),(1295,7084252354570109820987),(1296,14094229639),(1297,1026942225169875094),(1298,1103501219409182857),(1299,1026944424662892738),(1300,7084401006900703273116),(1301,9187505493132019597506),(1302,1116998273120706712),(1303,7084387452663326171179),(1304,623997044361371761363683836048),(1305,8412728729038447247554),(1306,136903694680169),(1307,136903694032953),(1309,9298280542513307254996),(1310,1094477526070509718),(1311,1094477526070542490),(1312,869297544030929050),(1313,139104060407869),(1314,9335169527061367455961),(1316,11585037196439035723823),(1317,136905573990569),(1318,6715263390866586460175),(1319,8154384215269987958920),(1320,3579078226246335963158),(1323,120410617782426),(1324,6973675491067398676618),(1325,1094498968359362743),(1326,73753441132027985081565330),(1327,136904298872982),(1328,139104597278893),(1329,990912328639283394),(1330,1441220604597829661),(1332,139104597278924),(1335,436899747296002062),(1336,1630371791766306890),(1337,10552519497145680912398),(1339,1288061931101593622),(1340,12765709907790813421594),(1341,118760746180743),(1342,3579082731499056414746),(1343,133605159788691),(1344,1099011914909311159),(1345,436897547735875654),(1346,1117016415599001616),(1347,202317388120161),(1348,136349643333656),(1350,1139513522008572042),(1351,3984965147614998364240),(1352,708174850526816272957429399599),(1353,1121529913046376658),(1354,194065882890262),(1355,238054401105946),(1356,14497235079),(1357,1292583126337929242),(1358,1139531665762648237),(1359,23623114844),(1360,1121515066820583577),(1361,136901547188377),(1362,1657384043010334767),(1363,136904298954960),(1364,136354475810912),(1365,57181114957872),(1366,1094477526137757862),(1367,130307229155533),(1368,71637267540893067799756994),(1370,133055538405577),(1372,1067474072664383642),(1373,9298023790046486437952),(1374,3579082731499056414794),(1375,1139516821147566234),(1376,3579082711705095233561),(1377,1585335794821455889),(1378,1139547611231781084),(1379,9150566932150593126520),(1380,1094495119531794579),(1383,11544125583),(1384,12765561280205473407007),(1386,1121526614444441805),(1387,9298276039463033012434),(1388,133055538462921),(1389,4612154436773462106160),(1391,436899746759131150),(1392,436897547735842830),(1393,986403780672577675),(1394,193528878342224),(1395,1139544312226996437),(1396,86446461225662594498912303),(1397,1558330689396105298),(1398,76473561164708137047490754),(1399,157232243359761),(1400,1089977225179488425),(1401,1441187618577653777),(1402,1121530462130938039),(1403,9664208945),(1404,133605159592083),(1405,846779546229530781),(1406,123617277192009961460531234),(1407,14496817287),(1409,12765709907790410276893),(1410,233653469315120),(1411,233653469052945),(1412,851282596369686674),(1413,486424497910841361),(1416,75263602093181566812913712),(1417,9335119967121279770802),(1418,9335043405927614472370),(1419,4612167953620262150173),(1420,360328654200455185),(1421,40684010815505),(1422,481935189988319249),(1423,139104597016685),(1424,1139540462862344379),(1425,4612208486017445355549),(1426,1445724207648047164),(1427,4464548963385447292975),(1429,76473745618638075261067458),(1430,12765709898993713274909),(1431,15638134994),(1432,9335169527061367455956),(1433,486432745187573774),(1435,157784281153592),(1436,2398346976348290105366),(1437,14094483479),(1438,1139544860908806301),(1439,14496096279),(1440,133055739748507),(1441,1139547610493419733),(1442,544984488548507695),(1443,1121523865061089449),(1444,136903694672041),(1445,1878069771875745852),(1446,1657393389530579024),(1447,120960977551387),(1448,1022604971449958754996294475818),(1449,599231895866353761346064171158),(1450,14094033031),(1451,14020088509750865256508),(1452,166582521888848),(1453,176478126538832),(1455,1504381501306388552),(1458,1094478076094898330),(1459,2744641),(1460,9335079443521531822237),(1461,1711436585663029340),(1462,133605831155925),(1463,14496686215),(1464,1089990971088339142),(1465,14497161366),(1467,9335169527058145902764),(1468,118760544854169),(1469,1139544311555596466),(1470,1139544311555612853),(1472,4612208489316651565116),(1473,27649646684),(1475,986391685037965469),(1476,1135043461982617789),(1477,1585335794821431325),(1478,468427693466714160),(1479,14496743559),(1480,8929066404872709161106),(1481,3579082725447916797974),(1482,828762947421692051),(1483,1292591923034980366),(1484,1121502422705299632),(1485,8929061901822569136274),(1486,1089973376687267975),(1487,193528609906768),(1488,12323397906179002908752),(1489,16711753878),(1490,1121521666105114818),(1491,14497013895),(1492,76171514204269013838307544),(1493,37782879880570133010571293),(1494,1121523865061171353),(1495,1441220604597854264),(1496,1819520227202367528),(1497,106113543176241),(1498,1441220604597854256),(1499,1139547609419407541),(1500,986388934379659398),(1501,1139544311153000629),(1502,544988886595018799),(1503,9187451394953526911068),(1504,2974031),(1505,76473745672688966901104838),(1506,136903694753961),(1508,774704907479539853),(1509,9298280542513306992820),(1510,9298280542510085734569),(1511,4543799525417410410631884586696721),(1512,12765561280206010277917),(1513,157240296595487),(1514,136903292166328),(1516,123708346933398),(1517,869294794311385104),(1518,1116992773347090489),(1519,213859844022278),(1520,1441187618846277661),(1523,65893320069447221395185694),(1524,4612167947572344217617),(1525,981884781506158646),(1527,1445681871819456526),(1528,15235432598),(1529,122407096840658888262115334),(1530,8412728729037172129949),(1531,68917073725758914401157277),(1533,102816485294234),(1534,819754099772031030),(1535,1139531114798727325),(1536,1013409982253023262),(1537,193520556793885),(1538,120960977551507),(1539,6899902026121131114550),(1540,53332220133390),(1541,1094478076094660755),(1542,1121529913046163637),(1543,7121294495598012334134),(1544,103366643761299),(1545,13578244856656811270192),(1547,1288079523287638030),(1548,76472970792326687394119834),(1549,972886384183664778),(1551,3837283081693209870350),(1552,8412701705241055789210),(1553,2398346977998698528794),(1554,9298023808193931870364),(1555,34458333872108710631170079),(1556,9298276039463033053394),(1557,8966135548799832473746),(1558,133605831172274),(1559,133605831172277),(1560,8966135553747634798738),(1561,139104530112690),(1562,842273747041992851),(1563,8966144560948903051468),(1564,76473561110659443088392348),(1566,1139531116342124698),(1567,837748699420827695),(1568,15369437304),(1569,1441187618577834009),(1570,12766128789284396204058),(1571,15638012054),(1572,238048629981231),(1573,1026941125657837718),(1574,74054823978158554413744268),(1575,747761728222470101590587146254),(1577,1139531115805270173),(1578,5387097863744825712655),(1579,7158165463547197513866),(1580,96723363592932890121797680),(1581,13356005718149116157999),(1582,9335174031210079281335),(1583,86871082655759),(1584,202317119225873),(1586,8264843975289668640829),(1587,19647110851798349423779854),(1588,183624952004622),(1589,864777994169081871),(1590,76471716269583697118838918),(1591,9298276039463032750258),(1593,846779545692659851),(1594,120960977617100),(1595,810742502202261534),(1596,864790096045736000),(1597,9298276039463032791218),(1598,7084391984856363483200),(1599,65591310097082835581239440),(1600,15906472107),(1601,1139527816330961034),(1602,120410080493661),(1603,133605830647955),(1604,9150566928848098377817),(1607,1504261105521393734),(1608,1504261105521393678),(1610,120410617364618),(1611,824246152782233734),(1612,8744783635362990350530),(1613,824246152782291087),(1614,986391685037899935),(1615,5866758252255289360518),(1617,1135026963334570077),(1618,66195625441946408410366091),(1619,1139547611231781052),(1622,86869808095262),(1623,11585361481450796834863),(1624,7969939295830436675730),(1625,1139516821147680944),(1626,7490215850328657715346),(1627,100066162270238),(1628,133053122068510),(1629,9335174027362191507637),(1630,9187577554575019221164),(1632,1558304301117038618),(1633,990912328639144093),(1634,9187528012779088347330),(1635,9187347846252058771629),(1636,990912328303370379),(1637,1121523865061171383),(1638,5829855740962542395422),(1639,9334894775043001311370),(1640,14295900304),(1641,138546787344459),(1642,1103483076057931942),(1643,9039854957905986379926),(1644,8929061902373466046630),(1645,16711983329),(1646,842273746303697030),(1647,4612208486566060294173),(1648,7121262966551994310710),(1649,100954603745421208274419759),(1650,120960977617035),(1652,101167351849095),(1653,4612167956919736565789),(1654,1013415479945461788),(1655,1630371791766306858),(1656,238056683085871),(1657,869281595943796752),(1659,1769667),(1660,10035389090457605701639),(1661,134156727500967),(1662,1121523863249158325),(1663,123154966773841),(1664,76171514204269011489185942),(1665,824257148771000462),(1666,13087727775),(1667,1558304301049856026),(1668,1630361895557619754),(1669,990912328303599755),(1670,9335115474518849102011),(1671,101167352135833),(1672,76171477315281164759933111),(1673,1860045476083662862),(1674,1094477526137757865),(1675,1657384043480096815),(1676,8412728729038312980637),(1677,124258102853737),(1679,8412557571359201657000),(1680,1013429227398725752),(1681,1135041812513841332),(1682,133050571571281),(1683,134156727894235),(1684,133605361385607),(1685,563008783803711548),(1686,1012654900665982928595003260938),(1687,990912328102273181),(1688,68915671624569631903293594),(1689,68915893003520062491336849),(1690,1094478076094898346),(1691,1094477526137757831),(1692,16711950531),(1693,869298094524932263),(1694,253967),(1697,1657393389530120209),(1699,9298262511619103187123),(1700,4612167954169078349841),(1701,133605428519125),(1702,711647909250457630),(1703,101167352135827),(1704,8412557571909225906326),(1705,1855551773134684208),(1707,14020088504802727174173),(1708,101167352037511),(1709,136350045986846),(1711,1121522214183026840),(1712,13577623372554228473910),(1713,133605361016971),(1714,1013397337533513744),(1716,810742502202212376),(1718,98967590600810),(1720,76473745663669672883962008),(1721,981870484633411611),(1724,1139547611231748280),(1725,1008926170479853643),(1726,1139516821147631786),(1728,837769589873303595),(1729,67707889381477186628796509),(1730,123157517066336),(1731,1008905284121591904),(1732,16644980918),(1734,136354475171936),(1735,133603750527158),(1736,711654509138894875),(1737,136354072518746),(1738,468418346074177583),(1739,6862891406993494630427),(1740,12323244746403310125070),(1741,3357573160184586780703),(1743,136351925035066),(1744,12766281925968196763674),(1745,14020507349463677485116),(1746,10551947470166701629457),(1747,126039814835673542882197530),(1748,1094500068474699926),(1749,1134986279256317967),(1750,1504242962169978911),(1751,175926223011887),(1752,1441187618913443865),(1753,1621361843598065703),(1754,1121502422369714342),(1755,157233317142550),(1756,2398328957001978265617),(1757,13356005718149585920047),(1758,138555110088899),(1759,8965986917367544127627),(1760,1099011913835569335),(1762,94907429095759373452927002),(1763,122408351372412926619615298),(1764,123315045737123898500644930),(1765,6863017558368784269427),(1766,50180385215554181418736295569766285346),(1767,21763284487978060213207046),(1769,18136064199188363872485390),(1770,1121529912375124149),(1771,1139547611231649980),(1772,36835720118286),(1776,76473561128674390548431036),(1778,133056477839526),(1779,1292559484488859662),(1782,4612167954171158822938),(1783,176477723648031),(1785,1139547607540342956),(1787,1288079525166833695),(1788,1032515441575152628214060523546),(1791,869297544769151130),(1793,9298262516566905512115),(1794,136905573605529),(1795,436899746356256785),(1796,819741997224288271),(1798,3579082729848245289007),(1799,9335061411529963667552),(1800,163424406938721689829441093638),(1801,15369650290),(1802,292766964282376209),(1803,563008783803490363),(1804,864770297587687439),(1805,486442092244508719),(1806,37782879880570133010530333),(1807,9298140877039728304144),(1808,468427693735026735),(1809,11843057419692470886414),(1810,436899745752350767),(1812,136354073067610),(1813,138555109589116),(1814,3948017612969421807630),(1816,564566551271195428713596698780),(1817,136351656935452),(1819,4612167953617376223246),(1823,100616455241785),(1824,792372905794208187097280798734),(1826,981871590655615111),(1827,27649646680),(1829,6863008500583537827867),(1830,136351925076011),(1831,256735418551492639),(1832,1094478076094881946),(1833,16644579434),(1835,1135026959979126877),(1836,1121529913448792245),(1837,1121529913113247923),(1838,819735405792379001),(1841,1026919682966642856),(1842,1288061931101593614),(1847,436897545520930838),(1849,1116994970222714923),(1850,3579078221848289452046),(1851,9335174025712588300477),(1853,139104597057717),(1856,76171514204247570341224598),(1858,623978000163466346395756265486),(1859,554640663541524446173131571247),(1861,837756396002205711),(1863,136349106462736),(1864,202317119217681),(1865,136351924568119),(1866,136351925583930),(1876,9150593986187239162008),(1877,9150566947541339070491),(1881,864778550166159376),(1886,981863889644150799),(1888,3948017612969421783054),(1890,6789212565475876470904),(1892,8965959893569615552647),(1896,124806851911818),(1897,14094229654),(1909,136355683368976),(1911,515043206896254624415253381260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575397 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdb41b885351229 0x317414781d700de 0x5de2f58dc108ee 0x2194104c2af000d) (w 0x21a40a18af50b5e 0x22402485eb02ee 0x3972016c031005a 0x3c00a801914b6)) (q (w 0x17ac44e83ab0752 0xea4430813f0ba6 0xb6018802d0756 0xc6301860511a5) (w 0x1265fa8d1915b1 0x2842044c3ab131d 0x23bc6cb413f92ea 0x335c57a41438312))) (q (q (w 0x2440c641778622 0x233413c80168513 0x1d5200bc0ad107e 0xa562db85b5048e) (w 0x32e43da8ac1000d 0x6fc0d381b9116e 0x1634466431b85a2 0x9e413285b5063b)) (q (w 0x1a190c439107e 0xd440143258236 0x247471189c8806b 0x33c437f432b84ee) (w 0xf342b4843b0c56 0x12a4692811b1102 0x132407b81a10346 0xcaa1b5c83f0062)))) (q (q (q (w 0x2eb4315888105e2 0x32e404f80310992 0xf4e168883f06d6 0x9dc195ce4f0655) (w 0x3a443c843fd813e 0x27441fe88810372 0x12a40738db70d16 0x32e41e985790ad2)) (q (w 0x1324168883f06d6 0x2cfc21d436b8062 0x103e2888ab487a7 0x230c024c5130091) (w 0xff441f44619132 0x12bc25986e68903 0x1b941038bb08923 0x120465c43238646))) (q (q (w 0x741e7448185a2 0x301434b810b0dd6 0xf341ff84b30952 0x1c6421d84390a8a) (w 0x36dc34588e70df6 0x112c455883f013e 0x13bc28284f70a02 0x6cc18d88b70fa6)) (q (w 0x3b444b88c1037e 0x1204440836b0f6a 0x12063c882d11972 0x1c8c4888db7000d) (w 0x130445b844b0a8a 0x3b40188481095a 0xb4465c836b0f6a 0x1abc37d83208903))))) (q (q (q (q (w 0x113c0c6868b13a2 0x32e407684810122 0x12061b587b505a2 0x1bac0a689fb16bd) (w 0x13d434b87d31156 0x12cc27785070a06 0x1c8c2a28a9f095e 0xdac3da88971182)) (q (w 0x1e42263c44b0902 0xe443e982830336 0xdac3da82f514ca 0xc6c192451f8902) (w 0x22040ce87d30a0e 0x120426388f30a3e 0x147c0d388808637 0x32ec191862a898f))) (q (q (w 0x15142cc84ad0966 0x27444a98579154a 0x1b6427785010a0a 0x9dc02886d50dae) (w 0x1f4c44082f51886 0x225c460819b034e 0xdac3da860305a2 0x20fc018844b0902)) (q (w 0xc6c46a83250647 0xc9604980068637 0xc94280c1a90f21 0xc6e240831b116e) (w 0x23cc24084c711a9 0xc6e3c8831b0dfe 0xc6c0d48323116d 0xc6e19287910902)))) (q (q (q (w 0xc8e202822b12b5 0x26dc21c84051199 0xc6c27b8a9f0e32 0x69c692819d0fa6) (w 0xc9624081ab116e 0x25fc4db89d10641 0x2a7c39187190e3a 0x69c69287910636)) (q (w 0xc8624081ab116e 0x21b42568b59124d 0x13ac0c881610952 0x10ec21c83cd07fe) (w 0x166459044c78902 0x1d0c00b85b510da 0x131c37f89b712fe 0x141c46a883f04f2))) (q (q (w 0x22ac466832109de 0x1e4469288b7064a 0x6740d381ab0fa6 0x1a190c31b0902) (w 0x1ed419088811886 0xffc642432586d6 0x33c57f872102be 0x12b41e684a9094a)) (q (w 0x254c2a28a9f0902 0x26dc21c843b0dae 0x131e18d83250d9e 0x1d4c28fc5790811) (w 0x13042a981a90f22 0x10ec1e684c7116e 0x220418d84810062 0x274436789b70642)))))) (q (q (q (q (q (w 0x22da263c3250daa 0x1486692844b0352 0x2f0a294c1a90901 0x10ec5188623079a) (w 0x1b3c36c89b70af2 0x14a43c88af30506 0xbd418d88c30982 0xdac3da83211102)) (q (w 0xc42408521098e 0x2dc45a188d48a53 0x15141e684f5095a 0x26dc4a9843b153e) (w 0x22ac18d86cf0dae 0xc42408521098e 0x168a018c529116e 0x13d427884b304f6))) (q (q (w 0x2a7c2a286d9080a 0x254c2bc8439150e 0x1b5c01889b713a2 0x225c19286cf0daa) (w 0xc8444082f50636 0x131c455836b0f6a 0x14a445b84810a42 0xc6e13c80068063)) (q (w 0xc12190cdaf000d 0xe44123820b056e 0x1b3c2d98267071e 0x1a2c47389d10d5e) (w 0xbfc32d430584ee 0x25244e482b706b2 0x224403080d8864b 0x12a40928659079a)))) (q (q (q (w 0xc9407380eb01d2 0xc145484061813e 0x6ec4a28a330af2 0x1843da84d3062e) (w 0x226446184610fa6 0x215c40f88971182 0x18243718277013e 0x4963f984c10062)) (q (w 0x33442b680e30241 0x6ec4a284a90096 0x1ed426980fb062e 0x225c46087d300c2) (w 0x18243718277103e 0xc442b8b49174e 0x49455387f30982 0x9411f838e8097))) (q (q (w 0xbfc479897f0cb6 0x1d4c36c874d05f6 0x14ea030c6a304ee 0x3a44db84a9079a) (w 0xe446dc86cf01ce 0x1842bc862b05e2 0x6c40da87b50f22 0x494553843f0096)) (q (w 0x230413b84c10dc6 0x1824018881f112e 0x39c144404b8fe6 0x12e025800680c3) (w 0x38e1858cd50c4d 0xbb2006c3690019 0x1d340fa891100c2 0x48604f8c61183e))))) (q (q (q (q (w 0x4842bc84c11995 0x1e44692831b0243 0x2204188883f037e 0x1fcc01888570096) (w 0x15b471f86d88097 0x46c4d541258af2 0x18ac178883f0722 0x22043c88283024a)) (q (w 0xf340d581a90a42 0x215c26081070952 0x1b62025c04b0062 0x307a092c28305e2) (w 0xbb40fa883f0236 0xc442b8283024a 0x99a092cd250f22 0x8fe0fa883f0236))) (q (q (w 0x46c132831d0871 0x23fc4db89d10b6a 0xa0c69286cf0daa 0x2204003811b8f22) (w 0xc442b804b0002 0x1ed418183910352 0x215c0008881034a 0xc1602588d30062)) (q (w 0x215c00082831101 0xc14280804b0062 0x191c557845c860b 0x23541e889710a9a) (w 0xd7407d84c317b2 0x226446187d30382 0x215c02580011102 0xc761a183050062)))) (q (q (q (w 0x28b468f820703f5 0x195c17682ef0d42 0x99c132805d03ea 0x3ac47388ff0316) (w 0x36e436780e701d2 0x1c04782750722 0x225c46187b50606 0x444088d3103e)) (q (w 0x1fcc01888570096 0x46c1c74325860a 0x6c418e883f04ea 0x44408eeb064a) (w 0xc7601888570096 0x4a4577865f1215 0x6c407d87d3138a 0x215c02580011102))) (q (q (w 0x21b418287f30062 0x1a2c3578016864b 0x7d45a9401790da 0x1b3c09188ff04ce) (w 0x36944ec818b1156 0x230c41f808f04ea 0xc0c43683050fe6 0x215c00088810f6a)) (q (w 0x3bac00b88d30062 0xc9400b80610096 0x1fcc0258eeb063a 0x1860dd8017860a) (w 0x2dca00bc1b5002d 0x39c4558a33097e 0x2264461818d182e 0x1a18ec3050fe6))))))) (q (q (q (q (q (q (w 0x44408303123a 0x12c469803110ae 0xc9622383ce8097 0x1bc41ff8439087a) (w 0x3ac455865909d6 0xc7409180bd024e 0x26dc0c5818d182e 0x1f4c02586cf11ce)) (q (w 0x1ed440f8897002e 0x5e18287f300c2 0x26dc025c3d30319 0x34f400b406191ce) (w 0x220200bc3050fe6 0xc442b82af04ee 0x1c02093c017116e 0x107c2da430588fa))) (q (q (w 0x114438c87430a86 0xdae1a1833e863b 0x28d42d944519b5e 0xbec17f81df048e) (w 0x24746d786e505e2 0x23043678743063a 0xabc440881f112e 0x5c45b803110ae)) (q (w 0x11862258b44863b 0x150a23ec09f0875 0x2202263c44109e6 0x22dc01888570412) (w 0x26fc6344209802e 0x1406074865889a7 0x632290c1571a61 0x14b604785299bce)))) (q (q (q (w 0xc442b81070fe5 0x14d610582628a5f 0x2e624380b90db9 0xeda243cd3d0a5d) (w 0x12d425983b7895e 0x10e42a28543082e 0xede25a83b68a77 0x225c460844b0a75)) (q (w 0x3ec3da8017116e 0x1a2c37d803110ae 0x121c0c688e70e32 0x2792243c52f01ce) (w 0x2f402e80290416 0x6340c5826704ca 0x14be15b891112fe 0x2f4014805d0cb1))) (q (q (w 0x36dc0c5826704ca 0x14ee04f88e711fe 0xe441c7852f0dfd 0x1841e686cf08fa) (w 0x207c44b88c10952 0x27c25684870412 0x2372030c7f3107e 0xecc2c4c22b176a)) (q (w 0x1d546e6886d0e7e 0x8541238d510d26 0xe441c782f1056e 0x1efc39188f312fe) (w 0x230446189210612 0x22dc0188857103e 0x49c2438209002e 0x1dc05943b3907e))))) (q (q (q (q (w 0xa5411283eb04be 0xadc10a83431b9a 0x19bc4e88391071e 0x1c742cc88f312fe) (w 0x248418487bf0e46 0xa52059c23b08aa 0xf9c10a88ff0e86 0x207c1768125047e)) (q (w 0xbc4243803110ae 0x46c1c78391056e 0x22dc3c88455177a 0x82441f8127002e) (w 0x46c05983b28237 0x1e441468455177a 0x22dc018881f1182 0x49c1048389002e))) (q (q (w 0x181c32a40b3907e 0xadc10a82470237 0x27441c8838f0b6a 0x1514391871d11e6) (w 0xc440f88c1171a 0x49c1048017116e 0x8543aa4125907e 0xa3629a8dcc847f)) (q (w 0x5c45b844b0249 0xa560fa89da824b 0x22dc092844b164d 0x49641f8209002e) (w 0x82400b8461116d 0x2d7a1d9c125107e 0x14144db8e1b0832 0x12cc25783b7063a)))) (q (q (q (w 0x66c0d087d30f6a 0x225c46086990dda 0x234c25680b30412 0x20fc09380610766) (w 0x5c45b844b024a 0x14bc1c740178062 0x3902018c8f30722 0x382030c8f312fe)) (q (w 0x60c24b82c3023a 0x4419f833d00ce 0x112c57040b382a6 0x2a941a1869c824b) (w 0x1c7447989d1071e 0x112c13b85450e46 0x82627b8e0c824f 0x13aa161c27911c9))) (q (q (w 0x13d426d431d82c2 0xa8c06583408767 0x58c0678c94876f 0x21e427e8cec8833) (w 0x1c3447a446189ea 0x14161e6847c890f 0x1a297c405119d 0xafc3a745ad84ce)) (q (w 0x16f652488f0857f 0x1a17ccbdd05f1 0x48c412460784c2 0x185e2738c1907fe) (w 0x30641ff81231121 0x249231bc97709ce 0x10e231fc13d1536 0x13bc37d854d087e)))))) (q (q (q (q (q (w 0x10140c58ec10d16 0x192e0ae85f88c87 0x50e4d1814310c5 0xc82327c2830b69) (w 0x101437b466391e6 0x82c03c89168ccf 0x2bc2da82b706b2 0x1dac48e838f04ce)) (q (w 0x23cc4bf866f0e86 0xcfa03cc6ff136e 0xb1c67e435986ce 0x19f62b3862286cf) (w 0x25fc1c882d504c5 0x13f4129469991e6 0xc6472c469d86ba 0xc6618c83988d57))) (q (q (w 0x9dc48e809f17dd 0x1b7627a8a9e8d6f 0x137a376c4550a85 0x7b46f944df89ee) (w 0x1c06141876e8def 0x374a386cd61108d 0x277461f471f8252 0x2912390c26704d2)) (q (w 0x109c59845af8b5e 0x3254275846b0822 0x19d408a44118a22 0x11a406080bb0312) (w 0x137e09984de8177 0x19d62738cb509d1 0x1cde6238da91475 0x1f4239ec343166d)))) (q (q (q (w 0x1fda3b3c8d109fa 0x9dc131476997ce 0x1dc64b686808edf 0x2a923c8c3451085) (w 0x1b3c6d7465d8cba 0x58c3ed8c948f6b 0x19746d747d38022 0x1fce17a8c668cbb)) (q (w 0x200e1b9814b067d 0x22ea40fc37315f5 0x23b4577482d98d2 0x12846f248358506) (w 0x205473786bc9077 0x1c5c67b84ad1a42 0xeec1de80e70c12 0x1af608382a303aa))) (q (q (w 0x2a241ec5810c55 0x42435e483f8b06 0x210613b8a1a8d7b 0x215e05a824f046d) (w 0x21b629183711539 0x225e7018c4d1a8d 0x11ea455c35d04a5 0x14ac059448f891e)) (q (w 0x54c2fc8b49174a 0x3792059c9cf002a 0x146461c88b78c3a 0x22dc32248c1878a) (w 0x545d284a11182 0x16945a480a8916f 0x331417089cf0536 0x18ac31385f5002a))))) (q (q (q (q (w 0x1af44e780b3116e 0x191c17082a505ca 0x22d476088a29183 0x1faa466caab0fd6) (w 0x2336466809f1556 0x2d24054825f04d6 0xcfc091816500ca 0x18ec277862b0af2)) (q (w 0xb944e788b70c4e 0xb8400380b31182 0xa9435e81070536 0xce45a485f88c77) (w 0xa9405988b70c76 0xb844e786bd05ca 0xce624f8ae28167 0x273c10e8e631a61))) (q (q (w 0xa6c17082a51796 0x97a10ec6bd02a6 0x14c410e883f046a 0x1094218842f0672) (w 0x547018627174a 0xb845e589cf0d7a 0x87615280b30536 0x189c08e849701c1)) (q (w 0xa6c15188970306 0xa6c1708bcc84bf 0x71231dc2a50166 0x274c466826b0732) (w 0x3ec19f812302ca 0x225e5e582350af2 0x225c0a9808304bd 0xa9410e863b0152)))) (q (q (q (w 0x273c08386bd0536 0x20e059800705c2 0x2212059c43f154d 0x10fc282421d84ee) (w 0x1a2c37d8aa7094a 0x189c69180e71b6e 0xfd4553425f8982 0x273c1cc8d330a0b)) (q (w 0x189c6a383c51c06 0xb8415280830982 0x9dc6568b108c77 0x1f8c3dd87f706ba) (w 0x189c701800704be 0xa6c08380830982 0x18ee31d82e1054a 0x18ec24d81531015))) (q (q (w 0x13043138d471c06 0x126e04186bd05c2 0x126c3238ad51901 0x2f54558463b8106) (w 0xcfc0b2848f0982 0x191432385f50c76 0x1af400a82a3054a 0x126c04182e1139e)) (q (w 0x25c4267883c8c77 0x54041849b0c76 0x20e17089cf0d7a 0x17e412483390a61) (w 0x2e9426084250b06 0x5450e86270c4a 0x17e46914339939e 0x13a45d28b490c4e)))))))) (q (q (q (q (q (q (q (w 0x126e4e780151a16 0x18ee23c848f0c4d 0xce424d862b165e 0x1af40418337066a) (w 0xb8415282a30536 0x1fac71087e29017 0x9dc04f8948907b 0x225c6358286912f)) (q (w 0x274c1a180e7107a 0xcdc19a83390936 0x1af408380070106 0xb841528bcb0af2) (w 0x290441f42878536 0xcd44e78bcb050e 0xa6c1708083066e 0x1ed443c4287854a))) (q (q (w 0x1ed66db8e6f11ce 0x1f8c3dd82090fd1 0xa1c1b487b50fd6 0xd0c073880b095a) (w 0xcdc19a83390936 0x1af408380070106 0x826152829b05c2 0x8241b98bcd1a61)) (q (w 0xcd419b89cf0536 0x82615282e10106 0x1fa46d784fd1649 0x97c3f187bb0fee) (w 0x97e26086270bba 0x273c12f85831a61 0x348c27483431796 0x82414d84c10c4e)))) (q (q (q (w 0x41c00383350672 0xcdc15282e10d7a 0x6fc282425f8106 0x189c6a383c504be) (w 0xcd419b83390982 0xa9417086bd0106 0x13045a4425f8412 0xcdc104825f0bf2)) (q (w 0x1af417089cf0106 0x82631087ea8107 0x97e6db89bf1b59 0x33fa143cc6510f1) (w 0x101441243398896 0x1f32282c8b50937 0x2eac3e646bd8366 0x219445188b51176))) (q (q (w 0x166c43f47b593a6 0x16dc2d8821d04ee 0x20f618a8d149017 0x8fa41fc44f0875) (w 0x27ba1f1c5b307c6 0x29c244bc21913be 0x36e400348b787fe 0xf641ee85b09183)) (q (w 0x1dc63b88a768b63 0x42608177094d 0xdec1428b9882ef 0xa440738770850b) (w 0x23361888db505da 0x36d4469c08305d9 0xf451e48d58622 0xdc76448dd807e))))) (q (q (q (q (w 0xedc126837491cb 0x225c48a899291d3 0x8641528a3f049a 0xea452d424d858e) (w 0xdd444bc1d303ae 0x23a411b48eb9a6a 0x2d921dbc011076e 0xa9417482ef049a)) (q (w 0x9342b88c86849b 0xede15283b705de 0xd020b1c163199d 0x342c0398a690eae) (w 0x59428884e909d6 0x7fc41d8d5091d3 0xc540f38b490b06 0x234e46982e69077))) (q (q (w 0x30620b1c01102c5 0x29ea476c3c108d6 0x5b2478c3cb174a 0x2e1a0b6cc2d08e6) (w 0x181424048f586e6 0x23f625c8d208903 0x174a392c15d0e49 0xf1430549038bd6)) (q (w 0x242e2878cc88c17 0x306a475c06f11d5 0x244cd491399ee 0x246627e8e1c922f) (w 0x333a20cc0110831 0xf2447649218022 0x23b615a8ba88793 0x1622491c15d1949)))) (q (q (q (w 0x20f441d45898482 0x1cde26287369077 0x2d1a30bc9810c2d 0xc5417685770942) (w 0x34a241ec58303fe 0xdb448a49398992 0x10bc653491586e2 0x160448a83cb0c8a)) (q (w 0x63248ac5eb0b06 0xf540eb44d389a6 0x24d46d484ab02b6 0x414255493588e6) (w 0x1ac5b781e29277 0x32642754959959e 0x1faa2d7c5110b5e 0x4cc3e6495f837e))) (q (q (w 0x13ec27c86e492c3 0x230c016864089f7 0x2eea461c5630ac2 0x262c053496d86ee) (w 0x35e457840a786d2 0x25be00083110b06 0x3104762814505cd 0x25ce00083110c12)) (q (w 0x18ac5db869b0805 0x100e00083110982 0x24c62f81ab0f19 0x25e60008285000e) (w 0x6ac0df8dab0fed 0x25bc4b949859176 0xe644b18ca6931f 0x79c1bd828519b2)))))) (q (q (q (q (q (w 0x446a831103da 0x264e00088d5131e 0x1fdc1a98cad0c69 0x24444c182890f76) (w 0x15e4630874d0e8a 0x18ac18d80e70bba 0xc44260817715ea 0x5de0db81ab0002)) (q (w 0xc6c2278121000d 0x6ac3f080010622 0x1abc390412182ee 0x1c62f8e650d16) (w 0x1e5467988cd03ea 0x14e409087790f06 0x6dc0df81ab0002 0x25cc6df8bca8243))) (q (q (w 0x1f4c4e6801b0ad6 0x7fc3c78e370f16 0x418888d30406 0x33cc3bf8c5f0f2a) (w 0x6fc0d585390ef2 0x25ca0bbc121036e 0x12542fe8d471322 0x234c0ff86251996)) (q (w 0x318224ac0010622 0x7d413388ff0e86 0x317c24a857902ee 0xc4409088d3000e) (w 0x5de0d581bf0002 0x331c5cc836312e5 0x9ac0bb44958002 0x48446981ff092a)))) (q (q (q (w 0x18aa090c0010622 0x191c2a481778ad6 0xda410b81bf12c6 0x484000831111a6) (w 0x152420181208a93 0x32cc1bd898e8807 0x100c2a4cb990d22 0x48600083110242)) (q (w 0x100e00083110a91 0x1a2c4e88b1f12a1 0x16040d38de115d2 0x17dc2e48377141e) (w 0x418886091882 0x1c1578865111a 0x14645d243778242 0x228c2bc8ccb0c8e))) (q (q (w 0x33fc4bc8323183e 0xa1412b88b503ea 0xddc4b9899306f6 0x1c157888d10ca) (w 0xc443048c4112de 0x100c13581210002 0x2c845a08ed2850b 0x34d455f897304ae)) (q (w 0x398c6be808306d2 0x85c3048c41139a 0x4201831111a6 0x7cc2724217850a) (w 0x27c3af87cd116a 0xa4443280e70fd6 0x36d446a82ed18ae 0x22ec44680010622))))) (q (q (q (q (w 0x85c0908007055e 0x34042b684aa84af 0x35410b82e5054e 0x20546a780010622) (w 0x1c15782570406 0x35609080010622 0x1f3212bc44b07e5 0x39c0d98cf30ee2)) (q (w 0x36d417681a70522 0x219405680010622 0x24ca142c00111aa 0xabc45d828511b6) (w 0x235410b8121000e 0xabc34242858002 0xb960908217000e 0x4b428485c10531))) (q (q (w 0x29246dd8a150c6a 0x25ac39a898313aa 0x27c3f5412d86a6 0x98c1348bb30533) (w 0x22d4115812d0d5a 0xb940d987cd0912 0x430482d110ca 0x1c15788bb03ea)) (q (w 0x4b610b8121050a 0x7d44a180e71d01 0x1bc1358217000e 0xa140ff8495001a) (w 0x98e09680d50002 0x33fc6bd80931665 0x12240d389230f1a 0x1c15788b51176)))) (q (q (q (w 0x341358121042e 0x414281ff092a 0x1faa000c12d01aa 0x1c157800104c6) (w 0x69c3ca40018242 0x3604f80930fee 0x78a06ac7650bad 0x1a0a090c1090202)) (q (w 0x3b4426412d8bda 0xc0c43742178f56 0x180c3d042638f46 0x1e2a142c7b704d7) (w 0x1e0c3c2879512ae 0xb9609e8d06855f 0x176a188c9b9153d 0x249a1bbc4770552))) (q (q (w 0x101431f437b91fe 0x1fdc457887111a2 0x104e03684128807 0x20b424accd3115d) (w 0x191c50983988a93 0x1fac28288a28733 0x15b635b87ea8a0b 0x17066eb825b1589)) (q (w 0x17f621c8c6919fd 0xabe3c6844b055d 0x10e231fc7f30f59 0x1eda341c5911782) (w 0x8ac68446858c06 0x1fa43f087f10d23 0x198e33187728e8b 0x38a231fc63f109d))))))) (q (q (q (q (q (q (w 0x2cb22a5c9b10a96 0xd74438475f88c6 0x16da3b2c9c30f86 0x56c403477f8896) (w 0x29ec0f147f382be 0x23366248722905b 0x18e415c82450ca9 0x9161c7838d041e)) (q (w 0x18e63cc83030fe9 0xbc41748d0f020e 0x1bc11b8d3491ab 0x143425f8c369267) (w 0x1fbc0168a330a1e 0x2c7442a47ef8fce 0x36224b1c7c10f02 0x36443e1496f805a))) (q (q (w 0x1f244b849738256 0x218a3e4c5270f9e 0x292a3e7cd7312e6 0x6d43c549738bd6) (w 0x1eac17a887692f3 0x264e725884c931f 0xefc1e085fb14d1 0x193e227864e9333)) (q (w 0x3044530848f14bd 0x191c128833b0106 0x28ac416499b86e2 0x266c4bb8165035a) (w 0xcfc608886d03de 0x20b61b8864704a2 0xcec3ab886d14c5 0xef41b8864704a2)))) (q (q (q (w 0x7b4530882d0bf6 0x266e13b85b48eaf 0x233c3ea809f030d 0x5c30087f5115a) (w 0x64409082490996 0x10fc3ab825d01ce 0x27fc4cc83bd0a9a 0x79c0f6882d0bf6)) (q (w 0xcfc530886d03de 0x4861b8864704a2 0x23f2124ca2715b1 0x97667b88990c02) (w 0x7bc12e824912e1 0x486090851110da 0x144451681a502d1 0x191c6538d370a4e))) (q (q (w 0x2d941db8251112e 0xdc40908d3500de 0x23846a141218002 0x286401641698f0a) (w 0x1f540cd879284bb 0x8f41308230877b 0x286c0138131025e 0x27446478cc10b2a)) (q (w 0x1c744db89650eea 0xce42cd8a9f0e32 0x10143c685070f0e 0x2a7c49487191a26) (w 0x4be3c685070672 0x1ddc09584871605 0x4bc0d581bd0ef6 0x37b2097c0010f02))))) (q (q (q (q (w 0x1e141ae84fd0266 0x18446d9412f825e 0xfa42d385b68263 0x5cc057423187ce) (w 0x115433689530dda 0xad416381e082e7 0xfa66eb869b12e6 0xd2419886bf13c1)) (q (w 0x11b425e84a6890f 0x132e2258a82897b 0x2e22d3c22b0d81 0x181442340b987ca) (w 0x136c2e28d0887cb 0x1ab420289bb0e6a 0x2484442826908c2 0x186c0fa800710fe))) (q (q (w 0x21d4112806b03a6 0x16e41f280350116 0x220a1f2c19709ae 0x21e426085fb8c02) (w 0x10142308e0702e2 0x5c643f888110ee 0x13bc1a188e11a91 0x22140b8831d1246)) (q (w 0x22c43e81e70bf2 0x1b443f8107049a 0x1e140038037100e 0x11864968c351936) (w 0x21f41a082df1aa1 0x17ea16fc461020e 0x22143258461862a 0x21f401a8171100e)))) (q (q (q (w 0x1c440808b020e 0x104201acc9b0f0a 0xc5418981c711d2 0x22144a583711a3e) (w 0x28ca0b8c32910fa 0x220c18b81c70e6e 0x201c036831d0c02 0x31fc2538b6f08d6)) (q (w 0x5c431684610a42 0x326c14d8035193a 0xb7c1fb82ef05da 0x2204496887510fa) (w 0x201a01ac107049a 0x146c0c1417180da 0x122c51680e111e2 0x2d54674811f18fe))) (q (q (w 0x93c64d880712b2 0xa8c14d833503ce 0xf9443b87bd159e 0x934440803500d6) (w 0x21d443e8107125a 0x47e2398b54806b 0x3942127c5c107d1 0x119c6e7429b86c6)) (q (w 0x330426d802700ae 0x26dc4b28c91086e 0x41c4d64027880a 0xb7e09e84e080af) (w 0xc2189c8e11435 0x215a19ac275011e 0x9dc5c6424b8496 0x1914530838287cb)))))) (q (q (q (q (q (w 0x10466148a9887d3 0x118648e89550815 0x1d02233ce771979 0x30c2245c10501fe) (w 0x36a449a815b02c2 0x349c3ac833e8d83 0x1cde23984e91856 0x14dc0288abf00ad)) (q (w 0x236447e84931362 0xcfc0c0856f000e 0x13bc52b80f70f6e 0x358c39b847309d2) (w 0x1b0407f848b02be 0x181400b8603118e 0x27cc2cb405785a2 0x233c1ff87190eea))) (q (q (w 0x3fc6b187370a9e 0x11cc0af84ed00ae 0x5c46386c10916 0x15e30182d10c0a) (w 0x2a7c46c88fd1361 0x13bc52b80570ade 0x358c39b847309d2 0x1b0407f848b02be)) (q (w 0x181400b8603118e 0x13dc028405785a2 0x1e4c1de81a91362 0xb4402b8e290c06) (w 0x113c0498c908303 0x1b3c4db8181077b 0xb4402b8e291886 0x1edc0038603119e)))) (q (q (q (w 0x6ac0d281819106 0x180c0c047578c06 0x38cc09186b48303 0x38a407b8199032e) (w 0x26c430188cf00ae 0x1a35ac2d10eae 0x1e4c71984f7009a 0x38a40c081a7033a)) (q (w 0x26c430188cf00ae 0x13635a82d10eae 0x2c841a182f71105 0x1bfc437864711e6) (w 0x1a0c64883230b32 0x6a43c9844f04f2 0x38a40168007080a 0x180c46782d100ae))) (q (q (w 0x181400b804d0116 0x200c6018e328303 0x1cd438c8d09044a 0x101463486f9136e) (w 0x180c46780571c52 0x6044d8804d0116 0x27cc68442f785a2 0xbdc63486f90e6a)) (q (w 0x101404581811362 0x38a430188cf009a 0x2920c0c2d100ae 0x12b42a582f78352) (w 0x134045874115f2 0x5c16880570c06 0x162c4ad454b8c0a 0x1c22782791666))))) (q (q (q (q (w 0x22c050858b8f26 0x152c051858a8d07 0x101404581810d06 0x38a430188cf009a) (w 0x21ba0c0c2d100ae 0x29c462d854f06ee 0xf3421e86f90e6a 0x122c3a084770956)) (q (w 0x22c05180a1000e 0x181400b804d080a 0x38ac02b8e29119e 0x122e30182d10302) (w 0x1e4c227831b1665 0x604715859b0916 0x233c026808b080a 0x180c3fa80571c52))) (q (q (w 0x2a9c19c404d85a2 0x36cc1334057887e 0x19ca18dc2790b6e 0xb5c49e448b8696) (w 0xd2c24588ef05b6 0x152e076890885b7 0x189a2c5c1291725 0x11b42f684a701aa)) (q (w 0xa8623b82a088db 0x240c2ea84771611 0x3b447746738bd6 0x1f4420287ca8d07) (w 0x15245c083530872 0x274c2a08719136e 0x1a44049878e8d6b 0x1dd435a86919d7a)))) (q (q (q (w 0xce44e985410e32 0x69c0c88a570e83 0x175c4a385dd033a 0x153c2b286ab0556) (w 0x363c6158ba5000e 0x3fc24f84c1095a 0x5c1948185009a 0x1762355c2d10c0a)) (q (w 0x7c42ae85630556 0xb4424f80ff0d56 0x1aae1948605002e 0x2044494819d04b1) (w 0x158c0f788bf1a4e 0x10ea12cc1f103d6 0xaac06881970116 0xb4425585d9079a))) (q (q (w 0x17661948605002e 0x17623abc47714b9 0x1d5c2a28719136e 0xb4419486ab095a) (w 0x69c19c8605002e 0x17660c2804d0982 0x2e041a9859b0fa1 0x65c0918da10c66)) (q (w 0x25944c186b50116 0x69c38c871b0672 0x17ac0ce89d30a82 0x1b0426085d90bba) (w 0x13435584ad04b2 0x181400b82d1030a 0x104c5e484348bb3 0x5ac03884348c67))))))))) (q (q (q (q (q (q (q (q (w 0x21e3198197010e 0x117c043896d0b51 0x17bc0ce82a1034e 0x2e9401685d903da) (w 0x130419482590d82 0x1aac4d38185009a 0x21e1688605002e 0x368a0b5c94f1209)) (q (w 0x5ac3178da70b7a 0x1a442a4872105b2 0x19844db87751306 0x1c6c19c874112fe) (w 0x15040d387230e32 0x32f42e0819d13a6 0x15bc25584630b96 0x24d40168565000e))) (q (q (w 0x1aac043854f0aba 0x12b41948605002e 0x21e0c2804d0982 0xbd419781330f2d) (w 0x19841c682d3131e 0x15044e1872311e6 0x1d1a0b5c9d30d2a 0xfa42cc83670af2)) (q (w 0x5ac2f58ac51bae 0x13042568329005a 0x21c0c2804d0992 0x75a12cc605002e) (w 0x295c08280ff02be 0xa862ae84730d82 0x1c8449382d518b1 0x23cc4bf87750d22)))) (q (q (q (w 0x23842a287230e32 0x2c12169c3290672 0x1514562871d0b32 0x66c19c88e105a6) (w 0x21c26084ad000e 0xa8401682590a9e 0x1341d5855d174a 0x181400b82d1030a)) (q (w 0xe44141879484b3 0x2fa43bb42d3975e 0xb4c17a87b90f66 0xfa63398dd686cf) (w 0x22843a48709100d 0x12b40cd816a8b7b 0x61402684c90982 0x3fc625416b810e))) (q (q (w 0x11cc618815b1396 0xb41f4816a82b7 0x614026825902b6 0xb4430280170652) (w 0x2214189887e82d7 0x1c7447989d106ce 0x5ac19c85450e46 0x9640ad802d07d2)) (q (w 0xca43028017010e 0x13426484c1095a 0x21e2043c2d1030a 0x1cec4798c430366) (w 0x1ed40f98c5b0f1a 0x1c01683e91176 0x228c45a84c90f5a 0x181400b832902b6))))) (q (q (q (q (w 0x61402684c1010e 0x13943da415b85a2 0x22d4194862d03e6 0x17ac2e08cbc82d7) (w 0x21e42b2816b1176 0x165c39d88f31886 0xb46bd80070456 0x22d40ad854f0542)) (q (w 0x13243d68605002e 0x21c44688b3174a 0x61402682d10982 0x56e4b384da810f) (w 0x18a20b5c67d0949 0x4b425240d581aa 0x33e2096cba50796 0x39c0cb40418082))) (q (q (w 0x73c684881a84b3 0xdcc69a43138396 0x72c0e7859286cf 0x9e44cf86ec839f) (w 0x14b613c852c89cb 0x2b7a2c9c51d1a5d 0x13b427483ff09de 0x1c6457284e689db)) (q (w 0x62c41288e707fe 0x12422e5c4ed0246 0x31f401a45018a02 0x144427540358002) (w 0x17be000882e8bb3 0x31ac43b8b971b6d 0x10fc0838d630fc6 0x17bc0738001016a)))) (q (q (q (w 0x2384294406780ce 0x39c08387e318d6 0x2b3c03380010bde 0x87c0f38225046e) (w 0x3242033c00110fe 0x21fc2398877089e 0x48c2028b1a8c53 0xb440e6885d147e)) (q (w 0x17bc04785b90002 0x18ce47089268c5f 0x33943ac88eb10ba 0x18a42eb862f10ee) (w 0x63434586af0df6 0x21fc0738785011e 0x408387e30bde 0x112c2c546298012))) (q (q (w 0x18b428e893f0f8a 0x126447585ff10ba 0x33942eb84ef0eb2 0x1f8c07384d708e6) (w 0x63a24cc0090002 0x7360e6818f827a 0x2d43e2843f030d 0x28fc034815300ca)) (q (w 0x17bc16881cd10ba 0x21dc00087e30b72 0x31ac40386290932 0x19c08381090202) (w 0x17bc170821f10fe 0x19600081e901ce 0x22143e283530e3d 0x21f443a89810efa)))))) (q (q (q (q (q (w 0xf041fd8c3680cf 0x11cc6728067077e 0x21fc11581cd10ee 0x39c43e82d10446) (w 0x7fc556885d0b72 0x40440385ef0fc6 0x2212033c0010212 0x27f4277887f0d8e)) (q (w 0x55403887c50cea 0x21d418784730246 0x54e403885d10fa 0x54c43b81cd10fd) (w 0x42408080670b0a 0x16e407385ef05a2 0x7fc0328aad10ba 0x17bc63580010fc6))) (q (q (w 0x19a032c1070002 0x17bc000810718d6 0x19603283150b06 0x18ca033c1330f89) (w 0x41f041539c32 0x7363008016830f 0x1edc111c00104d5 0x1bfc0bc864684d7)) (q (w 0x24c59984390b32 0xc020bcc277089e 0x111c27d82e18d9e 0x305c4128ec111ce) (w 0x1e5c3cc809f0256 0x5e43bb81b50352 0x1ebc3d3879b080a 0x14ec17041798f4a)))) (q (q (q (w 0xb8613b86f10dde 0x11cc30b83250c6d 0x1e6404f82e1039a 0x1ec43d787a70f36) (w 0xb863cb87a50f52 0x58412a8da90b5d 0x8dc00e8bff05c2 0x1eac3e988e90f3a)) (q (w 0x1edc4b8886d02f2 0x289c135879f0f66 0x130425f87b10f52 0x33ec24f8a3c82f3) (w 0x1e740378b891b82 0x5c14782a5076e 0x5e430187a10c02 0x5e626087b70972))) (q (q (w 0x153c1a5822b1409 0x2b5c3d2879f0246 0x11cc00083ff1842 0x180c00b87a1121a) (w 0x1edc25c862d0c02 0x5e43d187b30982 0x12fc3d887a91466 0x7040f38eee85c3)) (q (w 0xe0c51484ab0156 0x1e740658bb902f6 0x1c546108647140e 0x10342118429084e) (w 0x5c3d0890d08e6 0x1edc51386010c06 0x1ea451981790982 0x1ee41c484bf0f62))))) (q (q (q (q (w 0x88c3d240ab85c2 0x2ae26087b70156 0x27c20bdc4c104d5 0x67c3cb83490266) (w 0x88c6cd87988447 0x1e8c3cf822b04ee 0x1ecc05587ab02f2 0x18d2055c17b0f4a)) (q (w 0x191a0bcc60f0cc6 0x181400b417b866e 0xb8657f879c8447 0x292192c0ab02b2) (w 0x2c052433796de 0x9540568325032e 0x2b45b7879c815b 0x9540558325032e))) (q (q (w 0x35c43dc40ad9aca 0x1e412e87431436 0x1345d08017136e 0x1ebc3cd87a10c0a) (w 0x113c3d28277030a 0x18437f8ba080f3 0x6542278079064b 0x1e9413b808b00da)) (q (w 0x1b84133407982ba 0x19ac47f86d5032b 0x9dc22780af0cd2 0x1dc04987a10f4a) (w 0x25fc0ca407580ea 0x24c21c86ff11e6 0x9dc03a83ff089e 0x1eaa03ac7a10f4a)))) (q (q (q (w 0x286422780931922 0x181434c80170dfe 0x1cc3d987a104ee 0x1e466e8075044a) (w 0x6a43bb819f0f2e 0x1e7c056800902ba 0x26f203ac7a50156 0x1ee403bc24f1656)) (q (w 0x1e7c13b87b30b4e 0x1ec4302804d002e 0x6143d280ab0f52 0x1e63d080750f46) (w 0x1eca056c3ed1465 0x153421f88190b1a 0x25942708bd109de 0x2f841a486cf1846))) (q (q (w 0x118c3d587970506 0x48c0af81490eee 0x41c49681a9094e 0x1d43d187a500f2) (w 0x41c19240798156 0x88e50c8222832b 0x88c3d583230f65 0x2bdc22781950f42)) (q (w 0x28403487770f3e 0x2ac03c808b00da 0x1a603a87a30f4a 0x1a40558b6f05ed) (w 0x2bfc57c879c80eb 0x24b43d08605002e 0x1d6055806900ea 0x95425380d305c1))))))) (q (q (q (q (q (q (w 0x1a603a80ab00d2 0x8c02c82971c21 0x399434080238662 0x28c202cc12914ee) (w 0xa0c21f8adb0af2 0x6d402487770a9a 0x239c35f80590f2e 0x1ee41a583210d9e)) (q (w 0x1ea43d887a70f36 0x1a43cc87a50156 0x5c30087b70c0a 0xa0c50685b480b3) (w 0xcd400340758f4a 0x10fc03a80798e9a 0x149c1c087770a9a 0x1ebc3d3879b036a))) (q (q (w 0x35a403487990f4a 0x1d60558b49176e 0x29dc7328023065d 0xc8436788e70d7e) (w 0x1d43cb83490252 0x18043d087b700b2 0x1e943d3879b0c0a 0x1e8c00b80690f32)) (q (w 0x166288802c8047 0x304c36788ff189d 0x1ddc62f83350e9a 0x1642a6843f08b2) (w 0x1e6c03b860b0f6e 0x1ea43d887af0f4e 0x1a43cc87a30046 0x1e943cf82770156)))) (q (q (q (w 0x1eac073874a80b3 0x1b3c4738df71b6e 0x9dc02c87b9176a 0x1a43cc87a50f3e) (w 0x8e05580230f46 0x1664c18a150f65 0x1b4203ac4810f41 0x1ee4277832100b2)) (q (w 0x144c01640598f4a 0x1e9402c835d0f2e 0xd743cb80490f72 0x1ea43d887b900b2) (w 0x148c12440598f4a 0x14443d887a912e2 0x164288802d00b2 0x164127828480b3))) (q (q (w 0x2abc64042238156 0x7041b983670c8e 0x88c1528c3308b2 0x8c03487a90f62) (w 0x88e02c80ab0a9a 0xdcc3238aaf0b55 0x1ea43d884590382 0x164055854d00d2)) (q (w 0x2a22011c0230242 0x1643d487b1035a 0xf141e08223002e 0x88c03480750046) (w 0xa0c03c8a1a8047 0xd742ad881880f3 0x1e43bb81b50f2e 0x153421f87b30b36))))) (q (q (q (q (w 0x1e943d787a70f36 0x8c3dc80690f32 0x1eaa011c0ab00b2 0x9ac01140598ebe) (w 0x6ac000807480d3 0xe541ba40758046 0x11cc3a58cb117aa 0x2ac3d487b11466)) (q (w 0x8c0d580690002 0x1e603a802d00ea 0xa22056c0ad0059 0x30da111c09107a6) (w 0x1ecc58e87ab0da6 0x1ddc3cc807519a2 0x15340df81ab0f2e 0x1ec40348079036e))) (q (q (w 0x162034c0230156 0xf344dd84a511b2 0x4a457789c10d0e 0x1e5c3dc87770f32) (w 0x6dc6b881bf0356 0x2ac3d487b1015a 0x1a43d180230002 0x59c0854059887e)) (q (w 0x12945b880cf09d6 0x2c641e683ff0952 0x33443cc81291382 0x6fc0d587970eee) (w 0x16421f80ab036e 0x1a43d180230002 0xfd4207845c80eb 0x16403a81bf0856)))) (q (q (q (w 0x97424040598046 0x1294067810b02ce 0x27041ff83cd0952 0x113c0488129104a) (w 0x6ac3cb87770f32 0x1642a681b7037e 0x8c00087a10156 0x1e8434280690f46)) (q (w 0xf2a02cc0230002 0x30da034cba508da 0x1d628d8517174a 0x1e0203ccc2d002d) (w 0x2443c940ab8122 0x1e3446d8bce815b 0x33e0038339116a 0x5a0b3c0ed00b1))) (q (q (w 0xda43c442498bb6 0x9ae288897684ab 0x39ea142c1ab0fbd 0x251c00b42978be6) (w 0x63e04f818e85c3 0xa22192c02d1589 0x1f9a1b3c44d12ba 0x33343fa4375813e)) (q (w 0xf4e23980168703 0x5a1f0c5d5002d 0x175c00b43ed8ba6 0xfee495801687eb) (w 0x5a207c5b90aa5 0x174400b44298b9a 0xab62dc82ac88bb 0x5a239c5b908f5)))))) (q (q (q (q (q (w 0x17c400b447b8bd6 0x11c623880168903 0x5a23bc477002d 0xa9400b44998b9e) (w 0x12e62f68016854b 0x5a154c2a9002d 0x286400b42a7854e 0x145e2dc8a3a897f)) (q (w 0x5a28dca5b002d 0x2b1400b452395ae 0x154e51e80168a4f 0x5a2c2c60b002d) (w 0x16e4598458b8da6 0x17362dc8b708b57 0x5a2e7c8df002d 0x208400b45d1903a))) (q (q (w 0x175657380168ba7 0x5a2ebc5b915b1 0x16e45ce45db91b2 0x17b63a880168bd7) (w 0x5a2f8ca7f002d 0x2db400b45f39592 0x5460a880168c17 0x5a307cc31002d)) (q (w 0x16e45cd4617985e 0x18be62e80168c53 0x5a319cc0d002d 0x16e4476446f88de) (w 0x198e2dc8b408c6f 0x5a335cc0b002d 0x26cc00b467398f6 0x1a0668880168cfb)))) (q (q (q (w 0x5a342cc6f002d 0x349c00b46919a52 0x1ad669b80168d57 0x5a363ca81002d) (w 0x2ab400b46d19a6a 0x1b8665380168da7 0x5a376cb7b002d 0x16e45bb46f19b7a)) (q (w 0x157e2dc855e8e3f 0x5a3a0cdc1002d 0x358c00b47519af2 0xc3e18780168eaf) (w 0x5a3accda9002d 0x375c00b43f187e2 0x1a6e34d80168ebf 0x5a3bbcb7d002d))) (q (q (w 0x33ec00b47979cb6 0x1e7e61980168f3b 0x5a2bec5b90af9 0x321c00b47af922e) (w 0x1ed62dc8d888f63 0x5a016c02d002d 0x352c00b428f851e 0x207648680169007)) (q (w 0x5a037c06f002d 0x155400b4307860e 0x208661b80168aab 0x5a416cd8f002d) (w 0x31400b482f95f2 0x215e2dc8de4818b 0x1d3a15fc5b9057d 0x240c00b474f8b72))))) (q (q (q (q (w 0x226044801690db 0x5a43ec9bd002d 0x16e431d48819baa 0x225e48a80168c77) (w 0x16ba44ccdf9002d 0x93400b45af8b72 0x23664758016849b 0x11e246fc5b91721)) (q (w 0x5b400b44798b72 0x23a649c801682db 0x5a1dbc3b7002d 0x265400b48e591ca) (w 0x123e2dc848e91d7 0x5a46ec8dd002d 0x1fbc00b48ed9526 0x17062e080168fdf))) (q (q (w 0x5a0f0c1e1002d 0x24cc00b425d84ba 0xdde1bb80169207 0x5a1f4c3e9002d) (w 0x1b0400b429b8536 0x4b609680168d83 0x5a06ac0d5002d 0x11b400b424f849e)) (q (w 0x1d2e3a5801688db 0x5a25ec4bd002d 0xa8400b44118822 0x1cde39b80168543) (w 0x12208fc11f002d 0x19400b40498b72 0x7362dc81cc80cb 0x5a03bc077002d)))) (q (q (q (w 0x1d400b406980d2 0xa5e14b801680eb 0x16b200bc325002d 0xc5c551432591c2) (w 0x11ce3ad84728b5b 0x323a2dcc4631889 0xf4c64a475b87ba 0x5fc16580e4920b)) (q (w 0x129c06b811d092e 0x3fc154866b08ee 0x39664b87fe81af 0x47643f89190f89) (w 0x59a0bfc46305c9 0xf8c2da42cb837a 0x125e302884487c7 0xafa2c7c58f10a9))) (q (q (w 0x16ec4a88cef044a 0xd0c42382bf8bba 0x166c50a8d5716d6 0x1c643ba885b10aa) (w 0x1c6c4c1871d13a2 0x12b427787c10a82 0x34222ddc4c1109e 0xf742e28aab0c0e)) (q (w 0x36642028027157a 0x21243fe88550b1e 0x150438c8775136e 0x2134013c44b095a) (w 0x130442785bb0a32 0x214c42584ef174a 0x2c4c59045bb8f6a 0xab458a45c586d2)))))))) (q (q (q (q (q (q (w 0x212c5d282e31402 0x18f4093460790a6 0xf5410088568cd7 0x2ff433586410c3a) (w 0x1714423860706e2 0x280468582ad0ffe 0x13044278007095a 0x214c4258ba505c6)) (q (w 0x213427b80268403 0x130442785bb0402 0xafc5b540278f82 0x1dac42388550b36) (w 0x157c6074201800e 0x260c3b58201108e 0x1c6c479877513a2 0x2e2c39187190e3a))) (q (q (w 0x213c013885b0a0e 0x1c3e084ad0982 0x13043da40278f6a 0x214c5d287b48403) (w 0xefc75442bf9096 0x7741a18a0c85c7 0x191a2ddc77516a2 0xccc1a181231572)) (q (w 0x19842dd85c7065a 0x360420587230e32 0x212c4298981000e 0xcb642a8845095a) (w 0xcb442d835319d5 0x213c0138845095a 0x212c5d287c10402 0x21543da84c510a6)))) (q (q (q (w 0xcb4494884c865b 0x213c013884510aa 0x31d2013c7c10402 0xcb640e83d30846) (w 0xfd2211c32310a9 0xa441fa40d181a2 0x67c46087de8523 0x6d43c0884705f2)) (q (w 0xfd625581b701ce 0x10f22ddc0930645 0x1bfc29d8d990892 0x36e419a86cf01d6) (w 0x1014415827513b2 0x21243fe885110aa 0x2ac0db884705f2 0x21343d081b50f02))) (q (q (w 0x300410083f507a6 0x211c17c89ec87eb 0x211c11283588893 0x20ac2a883350b2e) (w 0x3ac42286590e52 0x249409180bd0276 0x67c3ef88910512 0x1bfc37c89110e6a)) (q (w 0x21243fe8851087a 0x8043d081b50f02 0xa2620283f5079a 0x1ffa1acc0911801) (w 0xa24426815119ca 0x212c68c820110aa 0xf541ac849d10a6 0xa260da878107ea))))) (q (q (q (q (w 0xd6647389b70445 0x20aa1fac5790e19 0xfd431582f113b2 0x211c1ac86cf0e86) (w 0x2a9c3c081b7087e 0x214c3da81b50092 0x8040cf87df1096 0x1716289896e893b)) (q (w 0x10fc4ec83590d9d 0xbe42e2854d1056 0x1e040cf87df0512 0x6c40db8847036a) (w 0xe4451b870c8513 0x13041ac86cf0e86 0xa0c0cf87df0512 0x1e0422781b7108e))) (q (q (w 0x1f243244289836a 0x19e03388768b8b 0x1d62303c9611145 0x183c03c87b1019a) (w 0x278c0bd8a56819b 0x130451385230a1e 0x5ee305807907a6 0x21b426a83f10aed)) (q (w 0x212c2ed817b0c16 0x59423780f90076 0x12ac42980cd09d2 0x2a545c5403b87a6) (w 0x48c3ef803b10b6 0x330c27489f50f82 0x12b41e984ab01ce 0x3342ed817b109e)))) (q (q (q (w 0x208201dc84b10a6 0xf4c4258a57174a 0x33840e243f190a6 0x12ac01980ab016a) (w 0x6240c580e70116 0x1c640b088e70fbe 0x1a4447484ad0a82 0x14dc237842b0862)) (q (w 0xfc4091815702ca 0x33430b83d30a46 0x1744277853910a6 0x1c8c54b8a228067) (w 0x213c01985410a32 0x1f7c34884ad02f6 0x212c0b2816108de 0x13bc42980cd07a6))) (q (q (w 0x288401e85768067 0xf4c4298759061e 0x1ffc3ab8736807b 0x1e415483f1007a) (w 0xf62e88853019a 0xce01e81230065 0x12b40bd84cb109d 0x5941e6846f0d22)) (q (w 0x2074274803b07fe 0x214c42580cd0066 0x141c480403387a6 0x14e426a852710b6) (w 0x1124323403b8fbe 0x1b3c538885b1642 0x62434388e70e6a 0x3e401d884f0982)))))) (q (q (q (q (w 0x21541ea84ab01ce 0x153c1df83c513c6 0x48c40e83ff0066 0x330c3e0869109d2) (w 0xee1e989f50fbe 0xee01d83d318e9 0x213a01ec3d30ec1 0x62414488e71c8e)) (q (w 0x39c08287df0cea 0x1a44256803b007a 0xf4c27481230016 0x1ffc0658bf08077) (w 0x207427480710076 0xa4201dc03307a6 0xd4c5c0832f0bba 0x2cea01ec85b108a))) (q (q (w 0x75c3ef8b9307aa 0xf42f9816502c2 0x271c3e0825d0246 0xcc1e9877d1302) (w 0x1c8c330844b09de 0xec33f884f0816 0xf6256884b10a6 0x5843ef8e6f1055)) (q (w 0x211c180882a80e3 0x1d5c5af8abf0dde 0x1c425f890507fe 0x1ff4428816f0a6e) (w 0x1c8c479844b0926 0x213c2058719136e 0xf5c256884b0cfe 0x288c07384c510b2)))) (q (w 0xf4c01d803d077e 0x29c442a407190a6 0x55c42d84bf07fe 0x153c03887c10a3a) (w 0x102c38c87750066 0x12b4425867f109e 0x38c8530076 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(2,36271648783038509220282407),(3,46),(6,1135013217291329551),(9,1026919682631073931),(11,1139547610761871474),(13,657604719695413264),(17,123707944271896),(18,91284746309640615218200616),(19,977381185167450166),(22,14832844914),(24,8782530966338704686193726175043598),(25,1017933924523720758),(26,842273746303631424),(29,990912326759497782),(30,8080651295367300530230),(32,10035389090458142646279),(35,842260552029945991),(36,8412728729036769173619),(37,12323713189484033204238),(38,16643448862),(40,3579082717203190374425),(41,102816686727315),(43,136903962787921),(44,15100739608),(45,100957481266341228285886534),(48,130872972157190267312922638),(50,6752301057430980018240),(51,8043645193032022056987),(52,75264044905152565847998578),(55,846779546564911218),(56,8080651288220474949686),(58,75264044981724204873523314),(59,76473745596118427252572274),(60,124259512238194),(61,1360122824748253201),(63,1116971880478531599),(65,1121499123834839191),(66,183624951971854),(67,119307682406455),(68,16376160370),(70,157784281153583),(74,122406174417886809864421391),(76,950361788171845811),(83,9334921798841533825192),(84,1026919683100868776),(86,1116971880478400527),(89,136904298954833),(92,136128400686889749762659555718424179056646),(93,6855736722962689128352630461120537),(97,155186539079191546771280519075977541050402),(98,7158178958401281769586),(99,2398342467801598631953),(102,8412733231536348250226),(103,1008926172962881578),(104,1098993768202395762),(106,616567892599378012461369319538),(107,842260551828660338),(108,1771099123350428139534),(111,940939013525403965817992208413),(113,1121515066753458342),(114,716152614362857526),(120,14462490561363849658374),(135,1135009369000632363),(140,869296992395149340),(141,297140067503942320619312709666),(142,58034195288653183261827114),(143,120406120915058),(144,1139534413333717165),(146,53332220100622),(147,76473561092578515802923055),(150,75264044932176363038195826),(151,43525941674080269544693776),(152,1621353596187115559),(159,986395533261389980),(160,14496768135),(161,10552519497145680912406),(162,1026919682631073959),(167,75263601701350254404042799),(168,990912325082046578),(169,91280983579205981667024943),(173,1589821252104241226),(177,1139531114798833811),(179,1013393482733314071),(180,13577668408551911809088),(181,1121530462869323986),(182,986386186137419890),(184,7490242865328479584320),(185,129660873038208005484716046),(187,136903694680231),(188,4612231013360290201657),(190,119857371242526),(191,12766097217358364368927),(192,139104865214519),(195,9335169528157993132184),(199,10551947470166701629462),(202,4381453608503622547933139132866574),(214,76473745596115677668245698),(230,991347),(231,199018853261347),(232,873790146729820294),(233,873792345753075846),(234,873796743799586950),(235,124804368777350),(238,13355929156955920621615),(239,14905419600110310195234),(240,76473745596093685287944306),(241,873793445264703622),(242,614076899472173896322188918918),(249,563008781253206033),(253,1324087979945549830),(256,123709622239347),(258,1044959372861030585),(260,9298167939323516395550),(264,1630371791766306907),(267,8043600154838469697559),(270,1135012667535532079),(272,15638143161),(273,12323713189484033204241),(280,3283880773225885605902),(281,10994736881380184383498),(283,11544125578),(284,12483649674),(287,36271648728984866989113378),(290,7870515857365382719099762832277538),(292,124258908258418),(293,7674615729923577430152),(294,842273745968218226),(295,1139547609688113266),(297,4612167954169413992495),(298,1139516821147631788),(299,563008783803441181),(300,87421510336535),(302,121509592121458),(303,333304858486759446),(305,9150422813657874776121),(309,139103322202307),(310,122105197422654854925770786),(312,986403780672577695),(322,1013416031244697630),(323,8265006121920630620221),(324,123707273224246),(326,50180385222982426264936842372453842978),(327,102816619225202),(329,11585118260682304167978),(330,6161505285384316510222),(331,139101174407282),(332,1008893184392421391),(333,869297544567668850),(334,111230362752390482434555965),(335,16644874295),(336,8375808210494687535218),(338,102816619585650),(339,100617327632498),(341,837769598330101906),(342,819754100241612915),(343,623989487689375287313007247376),(345,120411020255379),(346,16711983320),(348,14020966716625669070901),(350,128150416794022560659816468),(351,977393281540186166),(353,1360112928807968785),(356,23624097889),(357,1013416022721683479),(359,29319845686888028321480733),(361,11807051193449410158648),(365,37782289463144991911305242),(367,12765556771658043711519),(368,1139547609016713330),(369,1117015867454496920),(370,12765628834200420835359),(379,1013397336930467974),(380,1116998272919207993),(386,34458075608697675058839570),(387,58639839069354975934070898),(388,468427693466443793),(390,4612167954169413738513),(391,128107802738802),(392,22482264156),(393,24294154275),(396,1121502422705283248),(397,7464818142250427149620264587894798),(398,990912328102273183),(400,21475369020),(401,32342123342433154566053902),(402,1360192650246144014),(405,2398324453953180524558),(406,120960977608818),(410,1072086299601892661338254336017),(411,118756920647818),(412,15033565265),(422,11142698198513597366310),(428,1860105398728777745),(435,436899743470370833),(437,102815746965565),(442,107212987293711),(443,124257364500594),(444,66498041301226114029617291),(445,15237492522483032907790),(447,1657393389530579041),(448,9150296712870456139806),(450,9298140900131283918875),(451,76169411027718040785748122),(453,4612231013360290201648),(457,4612208495362153349176),(460,111230510447945214617649232),(473,12765709902292852555850),(475,102816619323506),(478,1504261105521123345),(484,1139531116543754394),(487,179225227747334),(489,14698569842),(496,134155586650226),(497,911160140673381774891543789602),(498,3837359664879322538031),(500,76473745587108477205397618),(502,134155586912370),(503,9150593983438795243670),(505,4612167956919199686685),(506,13577853082528738574390),(507,842273746773524627),(509,7158178972145177116786),(510,35737819275295),(513,76170370253894175802671118),(515,247615514018863101733507317766),(516,1121523865732448454),(517,23623114840),(519,1859699),(520,9298276030116109803634),(521,14631395471),(524,120409073836179),(526,2398346975798534291481),(528,1734183115005848895502),(529,450637680314019446738584461326),(532,134705409581170),(546,193522167455817),(552,11806758473773254975535),(553,1657518184167383113),(556,8412728724089973784721),(557,436897547333001247),(558,124808731189362),(559,15034097808),(560,436897546729095215),(562,4612208486566060326968),(563,76473745668177119258583212),(564,1522279351851835410),(566,1121515068766765170),(568,120410819158130),(569,8302016733896340799603),(571,14161174642),(572,981904029939548275),(573,139104933027954),(574,1504246260704862239),(576,139104664330354),(577,11807033199947460124720),(579,2398342472749400956954),(580,123153691811936),(581,10588994084000791715866),(583,1103501769634365555),(584,123314123386405014953541657),(586,138553095848011),(587,102266796138554),(588,134704335839346),(589,3948013103322480459790),(590,1013409982253522998),(603,297135835857880420980431011864),(604,136905641074802),(606,117108257243250),(607,120410080493682),(611,193520556793933),(613,53332220133446),(614,9187505488733100589209),(617,436889847865720846),(623,12765583798203610259485),(625,8043645193034236928064),(626,3579082707306444627982),(630,8080619744875436965902),(637,122407429003680743806222365),(640,136129065463146919049809389030130734678022),(642,67707889390456894199644174),(645,2515266406971510306941989988876316),(651,9298280537014675341427),(653,1017928977057505394),(655,1121520566526328937),(656,68916852234211894783967389),(657,9298276030116244635762),(658,138553498378336),(659,1139547610761887858),(660,1771099123350428106766),(662,211692274311151633),(663,136347495653451),(664,1135030266232520860),(665,3023201),(666,11142090152090762821673),(669,124836680609126723541549087),(670,4612167953618516975630),(675,37782879903088682849665072),(676,12323560071504010903566),(677,29319698112929939207700505),(680,23757471843),(681,842273746773524594),(682,6899906529720154505330),(685,532529),(687,1135044008248418419),(694,67705675501927828115808298),(701,15906463915),(702,7785363769252576936051),(703,1621361843598065704),(706,139103322153074),(707,136355079848104),(708,7383589410300383460056998363914283),(709,1121520016971898994),(711,12323244749702583337014),(713,1139531115805499549),(719,1558361475654434842),(721,307042076882487431396084695084),(723,37782879758955350617096239),(724,16913375404),(725,9335169523761758765171),(726,16711606425),(727,5132063716900431905149665223590003),(728,202317387866183),(732,12766128799737138642970),(733,32342123342433154566053905),(734,623979813626244000695099809839),(736,1139547609687761010),(737,1121530463204868153),(738,76473561164706486102229020),(740,1139547610493149365),(741,8080619713538214322190),(742,981903480251269235),(743,828762947421626482),(744,124259646742642),(745,124259109585010),(746,1139540462795399282),(747,119861264588915),(748,1139534415481356442),(749,120411020378226),(751,4612167956920005042223),(754,11142315338119512449041),(756,15053083660431359901748),(757,837770146676269171),(758,76473745596115128784797810),(759,12281446446),(760,118759537926258),(764,76472970648196653763477643),(765,136352327688256),(766,1504325430508339214),(767,1135043461982617780),(771,8265123215508995792923),(779,124259512262770),(780,15200662105623265550384),(781,102816619479187),(784,9298140884736309698590),(788,6863013045421294633075),(791,9335174021861613166706),(793,1121520564580032626),(795,9298280537015010918515),(796,9150296712868308394014),(797,9187460449436949430387),(799,554652149332885408491537424398),(801,68010046828697923591815182),(805,76472970648196653763518603),(806,14351864145614343323654),(807,202317387800593),(808,14499438098204019736582),(809,1022417731935420554),(810,14315123789751604543522),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(814,486442090432528431),(815,3514655),(816,3547451),(817,121510196109427),(818,2957581),(819,4612167953620664713230),(822,3514641),(823,3547409),(824,2434178864865653355518960026845218),(825,9298276030114432434290),(826,66499000698567076326113426),(827,3449113),(828,3514649),(829,3547417),(830,1139547610090455154),(831,8412728729038447386818),(832,76171477238698530483658866),(833,10551947470167238500377),(834,9298276030114096889970),(838,136905573728409),(839,238054401105934),(840,120411019862130),(841,14647165183078376472610),(842,9298140903431966556219),(843,14499591248083033849922),(844,15975173132048042156074),(845,1139547609419415666),(846,4612167953619658072093),(847,3948040131521341489178),(849,3350823),(850,11031603344631304355874),(851,1121523865732448457),(853,134155586986098),(855,3481903),(857,37782326473739374294351901),(858,842274297670066290),(859,292764765259120671),(860,1504255606821888014),(861,215512333041718),(862,1008912429134643228),(863,3383611),(864,8412701685996179341426),(867,1099002566443196530),(868,2515266397298923014271456770277404),(869,3350845),(870,80273610948675),(872,846779546565165170),(873,842274297670320242),(876,468418346074177584),(877,3187015),(878,193522435891291),(879,222109402808374),(880,1139547610761625714),(881,224308426063926),(882,14942313105852063088706),(883,15052993570294320398402),(884,3219811),(886,1139534962686836850),(887,3318087),(888,138555109695602),(889,55497419007053436558229601451265015874),(890,3219787),(891,139104932561077),(893,3481935),(894,3514703),(896,13577366647034033479697),(897,16644489322),(898,3318099),(900,4612167956918193053743),(901,29319845736435871566487583),(902,13577668429443907780662),(904,3514715),(906,14094360711),(907,711649014735487006),(911,9335169497370795016307),(912,11142671169219251716110),(914,842260551895662620),(921,1288059733152096281),(922,3416427),(926,157792602693688),(928,1098993770350174322),(930,109415830293296476361973790),(931,59380608016472),(932,80273610948714),(933,120411019985010),(935,6936818044912748806259),(936,1139547610493157490),(937,202317119365137),(938,36271648728982117673140258),(939,120407999996018),(940,1026941121899708530),(941,12322906984128577142857),(942,2842959),(943,1139547609687883890),(944,14094090375),(945,7158165463546727645322),(946,1135009371148263485),(947,1134992875118633051),(948,76170370253894177949868062),(949,1441220604597755933),(950,1441187618846343197),(951,1360122824748253222),(952,4611951758295274070038),(954,3383659),(955,1139534962821079154),(959,202317119627312),(964,103366643826860),(968,123616354697178089867583522),(971,1121521114134503538),(974,134152365334642),(975,139102516559986),(983,842273746303672434),(986,16644489331),(990,102816283836554),(991,486442091975933969),(999,8043618172539943247899),(1001,14698373267),(1005,14161502355),(1006,6715326495144419672203),(1015,1013431422797365278),(1017,8080538682834816122944),(1020,8412701696994047139994),(1021,824241204979908742),(1023,819735405792378934),(1025,120960977641586),(1027,864771402066083904),(1029,13577938650916423598127),(1030,136901480038553),(1032,981883686357368922),(1034,1008886590141939808),(1036,486432744583692336),(1038,120960977551474),(1039,1139513522008613021),(1040,8412701704691434225778),(1042,360328654200455182),(1044,1135006073687965820),(1046,107214867447922),(1047,118757927313522),(1049,1657522583018905645),(1050,292766963208503313),(1051,237499880882190),(1052,76473708738656327737770163),(1053,1121521664091676841),(1054,136904365760681),(1055,183623139598350),(1056,13577366647032892629039),(1057,15089887047994768236578),(1067,127556637737075),(1078,1139547610090717298),(1086,1139547610493419634),(1088,1121515067424546930),(1096,333304857412976654),(1099,5132066194291778466918991987695730),(1100,1032495794575179479080858001434),(1104,1134987379708313724),(1109,4612167954169413885981),(1115,1630414673927823458),(1121,139103590629490),(1126,194068164870191),(1129,1121499123901980838),(1130,9150409317152643817502),(1132,6936818045460558168178),(1133,123154966773809),(1134,896319142465953906),(1135,6899902032168378056819),(1136,12886081585),(1137,183624952004678),(1138,842273745229897842),(1139,3383583),(1140,1121516714007257202),(1141,15369388146),(1142,1121520566325100658),(1143,1288079525166702614),(1144,75264044941183561890193543),(1145,3547457),(1146,1139531114798792861),(1147,157784281120816),(1148,8264979067335235330075),(1149,9150593986187708997784),(1150,123709622419576),(1151,3383599),(1153,846779546565181554),(1154,120406859137138),(1155,3579064711049407315982),(1156,3579064711049407315990),(1157,1013430326440222859),(1159,202864257859631),(1160,3547423),(1161,118760544723082),(1165,37782879826509344557883406),(1166,175926222979119),(1167,2482463),(1168,1139513522344116371),(1170,1288079525166702606),(1171,11142315338119512449038),(1172,481938492549980189),(1174,100615985512590),(1175,117570471193471488694116358),(1176,1135043461982617785),(1179,1288059732078305294),(1181,115462009774215),(1183,8154325639884241059904),(1184,292764765259087886),(1185,216198623187427350),(1186,136904768422041),(1188,2398346971950243561486),(1190,28790497372),(1193,3514721),(1195,37782510941179012280967216),(1197,2951812344557387202574),(1198,157786428899408),(1199,869281599232671774),(1201,6715317483543091134495),(1202,3383643),(1204,27808651491857247890653210),(1205,3416379),(1207,136354274689206),(1208,9335079445721964413122),(1210,878304192523108507),(1211,14765744323),(1212,1013429773462618128),(1213,16980418780),(1214,3122240455364105195389349438561857214248787978),(1215,3547439),(1216,9335079443522806939842),(1217,3416445),(1218,1135013217291730959),(1219,1121496924475826326),(1220,14315123807345938333762),(1221,16980418748),(1222,136351656951838),(1224,869297544769192109),(1225,8043618185727237677083),(1227,1139516821147631770),(1229,1657384041869484079),(1232,2398346971951317467174),(1234,842260551895662682),(1235,1597590),(1236,981871590654828571),(1238,136352328237120),(1240,136354475720800),(1242,2398346971951317434382),(1243,3383631),(1244,2892111),(1245,3416411),(1248,360326455177199633),(1251,1026942225639629000),(1252,2398328957551734079502),(1256,3481969),(1257,1135030266030686301),(1258,94905289007684416478355482),(1259,238048629948463),(1261,2398328957552807952398),(1265,130306826453197),(1267,11142315338119445266446),(1268,2398346971951317467150),(1269,8265127720761850642528),(1271,1026919682631098536),(1276,14020088509751603503133),(1277,120960977158219),(1280,120960977428627),(1281,3481963),(1283,139104060407989),(1284,13355929156955450859567),(1288,14698438810),(1290,1711436585058926652),(1291,102816283836459),(1293,1657393389530382384),(1295,7084252354570109820987),(1296,14094229639),(1297,1026942225169875094),(1298,1103501219409182857),(1299,1026944424662892738),(1302,1116998273120706712),(1303,7084387452663326171179),(1305,8412728729038447247554),(1307,136903694032953),(1312,869297544030929050),(1313,139104060407869),(1316,11585037196439035723823),(1318,6715263390866586460175),(1319,8154384215269987958920),(1320,3579078226246335963158),(1323,120410617782426),(1324,6973675491067398676618),(1327,136904298872982),(1329,990912328639283394),(1332,139104597278924),(1335,436899747296002062),(1336,1630371791766306890),(1337,10552519497145680912398),(1340,12765709907790813421594),(1342,3579082731499056414746),(1345,436897547735875654),(1346,1117016415599001616),(1347,202317388120161),(1350,1139513522008572042),(1351,3984965147614998364240),(1356,14497235079),(1358,1139531665762648237),(1359,23623114844),(1360,1121515066820583577),(1362,1657384043010334767),(1363,136904298954960),(1364,136354475810912),(1373,9298023790046486437952),(1375,1139516821147566234),(1376,3579082711705095233561),(1377,1585335794821455889),(1379,9150566932150593126520),(1384,12765561280205473407007),(1389,4612154436773462106160),(1393,986403780672577675),(1396,86446461225662594498912303),(1397,1558330689396105298),(1398,76473561164708137047490754),(1399,157232243359761),(1406,123617277192009961460531234),(1407,14496817287),(1409,12765709907790410276893),(1411,233653469052945),(1413,486424497910841361),(1419,4612167953620262150173),(1420,360328654200455185),(1421,40684010815505),(1424,1139540462862344379),(1425,4612208486017445355549),(1433,486432745187573774),(1436,2398346976348290105366),(1438,1139544860908806301),(1444,136903694672041),(1445,1878069771875745852),(1446,1657393389530579024),(1447,120960977551387),(1448,1022604971449958754996294475818),(1450,14094033031),(1451,14020088509750865256508),(1453,176478126538832),(1455,1504381501306388552),(1459,2744641),(1460,9335079443521531822237),(1461,1711436585663029340),(1463,14496686215),(1468,118760544854169),(1473,27649646684),(1476,1135043461982617789),(1479,14496743559),(1481,3579082725447916797974),(1482,828762947421692051),(1487,193528609906768),(1488,12323397906179002908752),(1489,16711753878),(1490,1121521666105114818),(1491,14497013895),(1498,1441220604597854256),(1499,1139547609419407541),(1500,986388934379659398),(1502,544988886595018799),(1503,9187451394953526911068),(1506,136903694753961),(1513,157240296595487),(1516,123708346933398),(1517,869294794311385104),(1519,213859844022278),(1520,1441187618846277661),(1524,4612167947572344217617),(1525,981884781506158646),(1529,122407096840658888262115334),(1531,68917073725758914401157277),(1533,102816485294234),(1534,819754099772031030),(1535,1139531114798727325),(1539,6899902026121131114550),(1540,53332220133390),(1547,1288079523287638030),(1548,76472970792326687394119834),(1551,3837283081693209870350),(1553,2398346977998698528794),(1554,9298023808193931870364),(1555,34458333872108710631170079),(1566,1139531116342124698),(1567,837748699420827695),(1568,15369437304),(1569,1441187618577834009),(1570,12766128789284396204058),(1573,1026941125657837718),(1577,1139531115805270173),(1578,5387097863744825712655),(1583,86871082655759),(1584,202317119225873),(1588,183624952004622),(1589,864777994169081871),(1590,76471716269583697118838918),(1593,846779545692659851),(1594,120960977617100),(1595,810742502202261534),(1596,864790096045736000),(1598,7084391984856363483200),(1601,1139527816330961034),(1604,9150566928848098377817),(1607,1504261105521393734),(1608,1504261105521393678),(1611,824246152782233734),(1613,824246152782291087),(1614,986391685037899935),(1615,5866758252255289360518),(1617,1135026963334570077),(1622,86869808095262),(1623,11585361481450796834863),(1624,7969939295830436675730),(1627,100066162270238),(1630,9187577554575019221164),(1640,14295900304),(1645,16711983329),(1646,842273746303697030),(1647,4612208486566060294173),(1649,100954603745421208274419759),(1650,120960977617035),(1657,869281595943796752),(1659,1769667),(1663,123154966773841),(1665,824257148771000462),(1666,13087727775),(1667,1558304301049856026),(1668,1630361895557619754),(1669,990912328303599755),(1670,9335115474518849102011),(1671,101167352135833),(1675,1657384043480096815),(1677,124258102853737),(1679,8412557571359201657000),(1685,563008783803711548),(1686,1012654900665982928595003260938),(1687,990912328102273181),(1688,68915671624569631903293594),(1692,16711950531),(1693,869298094524932263),(1694,253967),(1702,711647909250457630),(1705,1855551773134684208),(1708,101167352037511),(1709,136350045986846),(1711,1121522214183026840),(1718,98967590600810),(1725,1008926170479853643),(1726,1139516821147631786),(1728,837769589873303595),(1729,67707889381477186628796509),(1730,123157517066336),(1731,1008905284121591904),(1734,136354475171936),(1737,136354072518746),(1738,468418346074177583),(1740,12323244746403310125070),(1743,136351925035066),(1744,12766281925968196763674),(1750,1504242962169978911),(1751,175926223011887),(1752,1441187618913443865),(1753,1621361843598065703),(1755,157233317142550),(1762,94907429095759373452927002),(1763,122408351372412926619615298),(1764,123315045737123898500644930),(1765,6863017558368784269427),(1767,21763284487978060213207046),(1772,36835720118286),(1782,4612167954171158822938),(1783,176477723648031),(1787,1288079525166833695),(1791,869297544769151130),(1794,136905573605529),(1795,436899746356256785),(1796,819741997224288271),(1799,9335061411529963667552),(1801,15369650290),(1802,292766964282376209),(1803,563008783803490363),(1804,864770297587687439),(1805,486442092244508719),(1807,9298140877039728304144),(1810,436899745752350767),(1812,136354073067610),(1813,138555109589116),(1814,3948017612969421807630),(1816,564566551271195428713596698780),(1817,136351656935452),(1819,4612167953617376223246),(1826,981871590655615111),(1830,136351925076011),(1833,16644579434),(1835,1135026959979126877),(1842,1288061931101593614),(1847,436897545520930838),(1849,1116994970222714923),(1850,3579078221848289452046),(1853,139104597057717),(1858,623978000163466346395756265486),(1859,554640663541524446173131571247),(1861,837756396002205711),(1863,136349106462736),(1865,136351924568119),(1866,136351925583930),(1877,9150566947541339070491),(1881,864778550166159376),(1888,3948017612969421783054),(1896,124806851911818),(1897,14094229654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575397 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21542cb822b1055 0x1c643ba80330a9e 0x212c33f884f0816 0x2114429803b095a) (w 0x57c072407180e2 0x32c5c987df020a 0x1c41ff825d0246 0xf41df8a2301ce)) (q (w 0x213c27783d30896 0x212c429803b0cfe 0xf62b785da8077 0x1b22019c0330076) (w 0xf941238215056e 0x112c552891d1b5e 0x1c744e8872311e6 0x48c483403b8816))) (q (q (w 0x314c3fc87df1c12 0x2334423407190a6 0x191c1a1837d0816 0x1c2055c52b084e) (w 0x9c25680ab0896 0xafc1df8201109e 0x3662038c85b1056 0x113404985451372)) (q (w 0x112c42740ab9056 0x66c65b417b8402 0x151439189111bee 0x2134055878102f6) (w 0x213c256884500e2 0x1c6013882b0402 0x1c7442389d10731 0x2144225840b0076)))) (q (q (q (w 0x187c42d83290ffa 0x804427882b167a 0x1c41b984ad02de 0xafc42d80270a56) (w 0x9dc01840718f6a 0x66c42387df1c12 0x21243fe88510366 0x2ae256840b0e46)) (q (w 0x15403e86650635 0x2c435c83eb0b42 0x9e43df8093015e 0x274405587810612) (w 0x1c744bf866f136e 0x112c20587230e32 0x213c013816f095a 0x20ac15f84150402))) (q (q (w 0x9e3da860900e2 0x1563b28a1f1109 0x158c2ae86010d8d 0x231c47e82b480e3) (w 0x232a038c3c700e2 0xd0c1a583490b8a 0x1f62b085630786 0x22fc2cd81790185)) (q (w 0x231c30088c31052 0xb44447881719b6 0x7ac63c886900fa 0x1c03881ef03e2) (w 0x7c40f58c790ab6 0x904119407183de 0x357c26882b480fb 0x1c60388853053e))))) (q (q (q (q (w 0x1c42b186010d55 0x1c666d88c70aba 0x7c447580991c25 0xe0c28e88c28157) (w 0x158c0f886411316 0x357a0bcc56103de 0x2a7a0bdc2b50992 0xbc4712425d89de)) (q (w 0x7ac63c86011882 0x1c445981ef03e2 0x25ec0bc800709de 0x20a470b88be82f3) (w 0x7ac63c886902f2 0x1c445981ef03e2 0xa4618b894482f3 0x21041a1898b1195))) (q (q (w 0x1c7447989d11b5e 0xad4256840b0e46 0x1804463844b117e 0x22cc2b1855d0d8e) (w 0x7ac63c817900e2 0x177a038c1ef03e2 0x5ec463417989ea 0x1c03888530c06)) (q (w 0x29c30280aa80e3 0x214c0f781eb03e2 0x14fa053c0710002 0x13d4256840502b6) (w 0x229c15a88bf0896 0x384c46384630d56 0x158c2ae86050c06 0x20a4038800110a6)))) (q (q (q (w 0x7c40f781eb014e 0x180c66d88c6814f 0x22cc038800110a6 0x144c4bb4071814e) (w 0x1d9442e40a792ea 0x387c2a1405580aa 0xbc431d40ab8f1a 0x21741f9888482b7)) (q (w 0x5ee3e2887910fe 0x2b0a0f5cbbd10b1 0x7be22a8a1b0a66 0x25c20f8c0710795) (w 0x1c44c0429f80e2 0xad60388a268553 0x2bb2009c0710025 0x1c45d242bf80e2))) (q (q (w 0x6b603881ac8603 0x133218dc0710bd9 0x1c45fb437d80e2 0xf0e0388b688733) (w 0x3062054c0710151 0x1c462543c780e2 0xf5e03884588797 0x347a1f5c071138d)) (q (w 0x1c469843f180e2 0x10ae0388758884f 0x1fe2218c07113dd 0x1c42fc444980e2) (w 0x11be038882088b3 0x38c2249c0711465 0x1c429044cd80e2 0x1486038864a8a27)))))) (q (q (q (q (q (w 0x512295c0711075 0x1c444b414580e2 0x14fe03885ae8a67 0x7822adc07111e1) (w 0x1c436041e180e2 0x4b6038812c8abb 0x1a203bc07100ed 0x1c403a406980e2)) (q (w 0x126038804880eb 0x19fa066c0710199 0x2442fe407180e2 0xc0431140918f1a) (w 0x1b84217847b111a 0x160403445618ebe 0x1b84217888d0ac2 0x2e408b40698ebe))) (q (q (w 0x21ca05cc41b022a 0x8ac42f8abf08a2 0x227c0918597044a 0x197c3678a710316) (w 0x1ab435888ff0e6a 0x226a20dc3a3073e 0x2a430082ed062a 0xcfc1a08bfb06e2)) (q (w 0x39c16e8849049a 0xdac4a440a983ea 0x2a655f88730152 0x99c05481231bb1) (w 0x994112892710be 0x180412640a98836 0xb7409180051092 0x6340c585b301ce)))) (q (q (q (w 0x1cec3ba89110e86 0x2a444f859b14e2 0x106c493826710be 0xeb41d783a3073e) (w 0xe7c16f40a98762 0xe7c1d942df8742 0xd5c1f142ed8742 0x1d0c1c783910452)) (q (w 0x1cec3ba88f30d32 0xe8c1cf8a710b36 0x227c30182771012 0x1e1c0d4888a86d7) (w 0xebe0d48786875b 0x10f447180930759 0xe7c1ce8dad0fca 0x146418d846e875b))) (q (q (w 0x166432080170baa 0xeb437c87350b22 0xe8c1cd839f08f6 0x226c449836b075b) (w 0x20c443986050c06 0x1f940d5888a86d7 0x224a1d8cdad11c6 0x1be439a83b394e2)) (q (w 0xe741d883a3073e 0xeb444943b1873e 0x227c30286031136 0xdae1b588310762) (w 0x238a1d6c1a90fc9 0x13bc288888b0622 0x1f1a188c39f073a 0x37621d8c133033e))))) (q (q (q (q (w 0x48c5dc87e5013e 0xf4c1cd82b514ae 0x106e1b588491062 0xf44366849319c9) (w 0x1c5420d85db0566 0xdac424839b07a6 0x106e1a48c228737 0xeba1d6c3ad0f0d)) (q (w 0xebe37d8437089e 0x23b221bc5150359 0x2e7c2f8445188e2 0x227c1888ce50d9a) (w 0x1cd4225889314e2 0x1c544db87190df2 0xe7c1cd888b11c6 0xdac42483a3073a))) (q (q (w 0x280c1d9431187a6 0x93409184e10e1e 0x21241d083a3073e 0xc44443889f06d6) (w 0x1f9412f88308737 0xe6c07383a3820e 0xdac424839f073a 0xe7c1ce83a28737)) (q (w 0xe8e073836b1092 0x1ba1d9c5710aa5 0x1ddc366814506e2 0xe6c10183b306ee) (w 0x154c15282e90432 0xe6e1b588490746 0x1c3c37d8dad1061 0x217c188888705be)))) (q (q (q (w 0xe8e1cf839d0736 0x26ec27081231259 0xe7444588e30df2 0xc4444383a1073e) (w 0xdac42483a30fca 0xc441d8888688e3 0xe8c3f2839b10be 0xebc387451588e2)) (q (w 0x1f94238851509c2 0xe841cf839d0746 0x13821d1c311110e 0xb7c3f283a10762) (w 0x22c21e86f91376 0x221c1cf839d0746 0xebe1cd885f0622 0x12b425a824f1135))) (q (q (w 0x227c0cc87a70996 0x1f1c1d7888b05da 0xb7c27781330fca 0x1be44dd84db09c2) (w 0x217c1d1808b087a 0xe7418888870736 0x65216fc3a1073e 0x2a0c256883104ea)) (q (w 0x22c0cd8787089a 0x21cc1cf839d125a 0x6561b588490002 0x288401f84790951) (w 0x5240a386290d9a 0x41c16f814d0296 0x222c0ca836b1092 0x2e9c0458cdc807f))))))) (q (q (q (q (q (q (w 0x9dc37f84ad00c2 0xe7c1ce88e30996 0x2124083800110e6 0xc820a4c83106d6) (w 0x217c1a488e316ce 0x1f1c1cf839d0292 0x21240008873007e 0x2a201fc88b06d6)) (q (w 0x21cc01f87e504ee 0x27c1b588490002 0x20c401f87e51126 0x2a613b8060807f) (w 0xdac424800110e6 0x1bfc12f80e70293 0x52e1cf839d087a 0x52c3f281070291))) (q (q (w 0xe7c1ce843d0dfe 0xeb20a4c36b1092 0xfc0a4809f0126 0x15c333403f9062) (w 0x52e1e881f08293 0x25e04b813b0315 0x65601f80e91a59 0x8ac08e86471109)) (q (w 0x54c0d487e2823b 0x11a4060818f02a7 0x31142a887270e0a 0x197c38888791a12) (w 0x138c27c86af1406 0xcc44b486c30d8a 0x19c3e2811d0686 0xb426b822b080a)))) (q (q (q (w 0x37dc0a9406789ae 0x244438884df10f2 0x282439d873912fe 0x1f1420280670b32) (w 0xf7402f8dce80cf 0x49448380bd0056 0x112c04f845b1cde 0x23dc0c5402b807e)) (q (w 0x11d408083ca80bf 0x54e23581f0823b 0xf5a0c7c0a3032d 0x66c64f42df88d6) (w 0x3f40a380110016 0xe240dd82f8828f 0x13bc1278e5685db 0xa5617882948623))) (q (q (w 0xc9e33e86ed064d 0xdae06980a51259 0x35e0ac860501ad 0x25f2079c0f3094d) (w 0xfc32b4389807e 0xe7601f86588737 0x1b921cfc03f0a15 0xfc4c443a1807e)) (q (w 0xeb601f86e68747 0x19321d7c03f0d2d 0xfc32843b1807e 0x116e01f86f2887b) (w 0x30a234c03f17e5 0xfc6e340c3807e 0x136e01f8dc888e3 0x24ba04ac03f0129))))) (q (q (q (q (w 0xfc2d144df807e 0xc601f803089c3 0x14ea248c03f0921 0xfc25b44f9807e) (w 0x13ee01f84fa896f 0x140219ac03f0669 0xfc05c4501807e 0x236439e8db6807f)) (q (w 0x1d8205cc0e70212 0x6143e740f981f2 0x79600081e48a17 0x1e02135c26b0a7d) (w 0x211c422885b17d2 0x1dac3dd451590aa 0x13a229dc7e30fee 0xddc066453f87a6))) (q (q (w 0x426084862886ef 0x21c22b0c3151051 0xa3c2aa45638766 0xb1c41482190c36) (w 0x56432945559206 0x3d42a9824d02ba 0x1a040008555145a 0x28b407d85628aab)) (q (w 0x158e43886810002 0x20a410c80b90aa5 0x158c0038903058e 0x444285550fee) (w 0x1b7a05cc87105e2 0x874074805f012a 0x2ce430483170f72 0xb4441382f10172)))) (q (q (q (w 0xe3a04ac001110a 0x62447386cf043a 0x48c04a82e901ce 0xa940f6836f070e) (w 0xca40038001110a 0xb343ce40958686 0xa9436981ff1052 0x2e41638560859b)) (q (w 0x2561948095059a 0xa9435a88d905d1 0x435b8884858f 0x1b441788225000e) (w 0x12a204ac095058e 0x194c46e86c70c3e 0x9340ae81591142 0x2e404a87f70aa6))) (q (q (w 0x5741c342cd8652 0x40c46c88a106de 0xb34152800101fa 0x2e418583151052) (w 0x2e604a87f70652 0x894003821d1341 0x22841a1815d0682 0x1b4c35a82c703ea)) (q (w 0x2543fb80b90b9e 0x2560008885054a 0x1cba05cc3d309d9 0xb362bf821d8742) (w 0x1c13b809f0061 0xc5607389488617 0x151400f813b007d 0x45c0c489370a82)))))) (q (q (q (q (q (w 0x3b433c865f12a6 0xfe517887e803f 0x234a09dc3b10ca9 0x15dc67b85870442) (w 0x269a1a0c3a50772 0x7d41ba842101ce 0x79c68287170682 0x74c0038239044a)) (q (w 0x22720f3c23703ae 0x1ffc0e982398c06 0x1814436434183ce 0x74c1d481d70682) (w 0x172a0f3c1e70ffe 0x130c08543418896 0xdd60d3887486df 0xe1e27a895d1249))) (q (q (w 0x4fa053c0a71421 0x8fa09fc9770a3a 0xe4420582b707ce 0xe863678719071e) (w 0x140436581d906c1 0x3ac27a84f30922 0x100436d83a283b3 0x26dc21d8439079e)) (q (w 0x9ec0ec85430e32 0x3ac0888391071a 0x244404b8925031a 0x39d425984af11e6) (w 0x138454341d98896 0x9ee13f827b0afe 0x16dc2da82470741 0xc367827b071e)))) (q (q (q (w 0x1cb40c583cf11ce 0xebc27a84d90db6 0x324426385430746 0x1c8c3a6843b0872) (w 0x12cc25781d90dfe 0x12cc27040038896 0x102c2a18aa5095e 0x9dc01887230e9a)) (q (w 0x21720ecc44b013e 0x3c2123c877027a 0x2494477809b087a 0x12ec23640f1812e) (w 0xd8602c87ac84f7 0xe8e1dd88fd19ed 0x3421dcc40d0891 0x75434240d188ee))) (q (q (w 0x11e425543bb83ae 0x113c19144018952 0x11b613b85a6887b 0x2a8225dc4c9049d) (w 0x96c2d44317862e 0x131e14c850484b7 0x1f441ac85071705 0x112c0dc81af0f1e)) (q (w 0x132418f869b11a2 0x442a86050e06 0x172a26cc1a30fe2 0x3fc25344e1813e) (w 0x13bc672450188ea 0x4b41e0846e8a0b 0x58452b85558602 0x1c8c48887330fe2))))) (q (q (q (q (w 0x225430283d30816 0x13643d9800110aa 0x1d5c5204561800e 0x32c43a48d6d02c2) (w 0xf4c3488881178a 0x158e00088550c0a 0x158a2b8c1a70f1d 0x13643e98561095a)) (q (w 0x21c150846e8ac3 0x13843f842a18c0a 0xf4c13d844b0542 0x15844358605019a) (w 0xa86003800110aa 0x2b0473784ad0621 0x215407682a1000e 0x138626c87b30002))) (q (q (w 0xb543cb8a1704d1 0x101a2b0c60505e2 0x37406d83df0042 0x29bc2b08115022e) (w 0x1ecc45e881b010a 0x19ec4bf800709b2 0x150c38c89b70e46 0x1fc40ce87d109ee)) (q (w 0x442a860509c2 0x86150844b1152 0x8406dc0930ae1 0x181427087f1000e) (w 0x24ea010c00110aa 0x57426e874908c6 0x35c2b780210246 0x13dc2a1871912ca)))) (q (q (q (w 0x13843f8819d0fa2 0x22a400088550c0a 0xc22010c2a10896 0x65c3c780371a36) (w 0x118c53e8123031e 0x45e08283d50956 0x22c27282d50711 0x206c0d381970f1e)) (q (w 0x1c26c87b3117a 0x215430284e10fe2 0x150c391867b0002 0x12b422588a909ee) (w 0xa8444a8301082a 0x34ec6b6418f809e 0x2d5c6ff85770686 0x23442ee861f0c3a))) (q (q (w 0x127c250886d07da 0x45c3a4815d031e 0x35c00380210c66 0x13dc2a1871b1306) (w 0x13843f8819d0fa2 0x22a400088550c0a 0x8625682a10896 0x9643c7808b09c9)) (q (w 0x63e003815d034e 0x117453e81230f79 0xf5408b84ab08c6 0x39c16e818f0e92) (w 0x35c00384ad0042 0x1fc40ce87d109ee 0x442a860509c2 0x31ca010c2a11152)))))))) (q (q (q (q (q (q (q (w 0x35b43a48365046a 0x845e28aff1102 0x181427087f101ae 0x2262010c00110aa) (w 0xde43e8813306a6 0xaac435827b01c2 0x12942318aeb0002 0x259406d8085079a)) (q (w 0x234438c871b136e 0x93c2a18d6d0e92 0x2f1457f882f1102 0x8443580870622) (w 0xb422584e10fe2 0x136400088550c0a 0x8615088a9000e 0x14d206bc0010e06))) (q (q (w 0x160415440db841e 0x45e0b2845881c3 0x38612780e110f9 0xf920c7c347071d) (w 0x8445a42598af2 0x9ee1cd86a08043 0x1f42150c8f91145 0x72413442ab8362)) (q (w 0x95c42a42698396 0x21aa16ac8450f82 0x2ce2184c86514f2 0xc8a188c50b00aa) (w 0x1804467844b04ee 0x364c6c68007013e 0xf7411f43539b3e 0xd1c1a289d10ea6)))) (q (q (q (w 0x270441a868b00be 0x1e4c4928283089e 0x2b6411813d015a 0xc8211fcdf7000d) (w 0x1f541a482839bde 0x367c30080ad036a 0x142a1a9cd9306a6 0xd4c2fd4379836a)) (q (w 0xe26613800686a7 0xf7e2258bbd000d 0x16da1f6c86f10ca 0xe221d0c44b0742) (w 0x1366467840785a2 0x1c270cc271169 0xfb426c82d107be 0x13661fe800687db))) (q (q (w 0x1e441d644e590b2 0x185425886191672 0x242447384f109e6 0x14d609e88ef1726) (w 0x102c22280c10609 0x239c4dd871905ca 0x1bec15e40c18d0e 0x2dc42188e3068a)) (q (w 0x3c41d683cd017e 0x12d425884a90db2 0x12b4308860d0c2a 0x13c429a80e70c06) (w 0x2de225870b09e6 0xf344b2817f0955 0x2dc20584cb0e32 0x101438584f30182))))) (q (q (q (q (w 0x1ff429a80e710aa 0x112c272860310a2 0x2de1f689b11d2a 0x2dc45683df1145) (w 0x3ec5ec40b786a6 0x97c4e483cd04c6 0x6140038e8b04ee 0x2fe05b886b080a)) (q (w 0x1e0c25583790b3d 0x10e46d6844f079a 0x9dc01886ff0e26 0x2fc07380071d16) (w 0x219c400886b080a 0x1eca05fc0b7030a 0x233c18183490556 0x1c613891d1b5e))) (q (q (w 0xd4c05b88e70d9e 0x2fc11f80bf05a2 0x184c6308978817f 0x36435b874d0a16) (w 0x9dc04f822b0062 0x218c45688a9000e 0x2dc05f880f114a 0xbe43b687d4817f)) (q (w 0x239c36781bb036a 0x1a0c0dd87b68183 0x2b642c80ad0182 0xd2409e82ed1671) (w 0x2b4423f80ba81e3 0xe744b2870705ca 0x3ac25686cf045e 0x15343b6848701d2)))) (q (q (q (w 0x6ec1eb82f90f42 0x212c09e84050b0a 0x2ee14487c10ffa 0x3c405d8b1710b5) (w 0x180c14487810f82 0x101409e8b1b015a 0x1c0c714896f1d2a 0x2b61a980b7017e)) (q (w 0x16ca05bce4d0661 0x21fa05dc5570ab2 0x21dc16885ef184e 0x2b41a989ad10ba) (w 0x11042818542815b 0x3a63a183a0817f 0x54a078c6cf031e 0x5560aa84e90772))) (q (q (w 0x2da0bfc4a30af9 0xd2419086cf0d7e 0x99205bc86f0252 0x27c13b80f111fe) (w 0x208c43788b91c9a 0x2a1a0c7c601000e 0x17ea117c5570ab2 0x3a2c003418f831e)) (q (w 0x8fe0c283d30b96 0x2b40c788650896 0x33940eb852284bf 0xd02131c80302a2) (w 0x75c03c42ab813e 0x14740a88ce503aa 0xf4c155415187a6 0x63c05682ab800e)))))) (q (q (q (q (q (w 0x39c091842a857b 0x8ac13b852901b2 0x22d400381850532 0x63c056825f057a) (w 0xaf6301803284bf 0x1dba077c0ef0319 0x4fc37842e58392 0xc0e1e985ca85db)) (q (w 0x2b40c783058896 0x17bc0c28c6b10f2 0x63e12f89ad04be 0x235c1e485990b55) (w 0xd2c1a2812307c6 0x27a406c874d068e 0x9dc35b80490062 0x1c72687d5013e))) (q (q (w 0x208c44e886f016e 0x63c0568601118a 0x28b417540b78bf6 0x29641c1810102da) (w 0x281c32384c30cea 0x33944f1854d02a2 0xcb429f8a630e2a 0x54628882ed07a6)) (q (w 0x61405680b7031e 0x143c038846e84bf 0x24c417540718a1a 0x3b4415380d102da) (w 0x339413185230cea 0x1c5403888030a7e 0x97c068c2ed07a6 0x61405680b7031e)))) (q (q (q (w 0x3460a880d084bf 0x39c0b384c30e95 0x2c6c3c980c10312 0x207429f83ff0246) (w 0x3a5415e803300e2 0x2dc176825f031e 0x26b2056c185015a 0x1952056c0ad04be)) (q (w 0x2de09e84df114a 0x306442893f0c8d 0x5464268d0710a9 0x63e1248ce503a9) (w 0x1a1a124c3411171 0x264c4e0425f9696 0x181401342638f02 0x25fc1348030854f))) (q (q (w 0x1a4c39f858885d7 0xbec36785b305db 0x17c473874d05fe 0x2ba413b80d90062) (w 0xd8411d80070532 0x6145db83171b0e 0x204c43285830af2 0x110c6c282a11162)) (q (w 0xf8a1a2c0ad0896 0x89c17f82fb05da 0x36402f89d10d9e 0x110c13b868b11ce) (w 0x228c1508361124a 0xa6443288131162 0x18240c280070896 0xd1405682278992))))) (q (q (q (q (w 0xa6413b805e85db 0x61422582a1000e 0x2b4176862b05e2 0xea113c0ad044e) (w 0x219c40087a30006 0xbc46ca4003813e 0xf342e685f50c4e 0x37dc34586fb0876)) (q (w 0x18b43048e750006 0x14a2001c09f062e 0x9dc0ec81110456 0x1eac11d83e51b2a) (w 0x218c40788a51022 0x2d24316809f0006 0x1bfa001c317176e 0x17341e6847d13ae))) (q (q (w 0x18ac31182f10bea 0x131a001c0030af2 0x1c001803b8542 0x27c1754003830a) (w 0x1c8c13b83e50aae 0xec088c4ad0a8a 0xe0c28003000e 0x181442684231089)) (q (w 0xc0038277013e 0xa0a001c0ad044e 0x219445188bb0696 0x76613f83908077) (w 0x13d42a1830b0e45 0x219c400886310e2 0x8ee69e8386844f 0x255c473882701e1)))) (q (q (q (w 0x182400382771bee 0x2b6c1ee84da84ff 0x1c13b84f908fa 0x1b5c4db89530a86) (w 0x22bc1a583210d9e 0x89c13f880f114a 0x2b4001803b0896 0x219427088a28007)) (q (w 0x444127422785a2 0x1c113844b005a 0x89e01684ba8223 0x1a41a1841d0f5a) (w 0x1ce2034c2a1109e 0x153c2c882f5003e 0xfa42cc87a3095a 0xb400b8227049e))) (q (q (w 0x1014422880110ce 0x46a00fc86b10c6 0x72c11e82b110a2 0xcc4197820f05ae) (w 0x23cc330838f071a 0xd0c2a289090e46 0xb4127875f095a 0x7e00f813d0c12)) (q (w 0x12b41a18b5b1b61 0x89c127875f0f56 0x112c00f884d005a 0x21aa00fc11100d2) (w 0x1c642a887750422 0x13d435d85430dd2 0xb44056860910e2 0x101c11d88d080d3))))))) (q (q (q (q (q (q (w 0x2d3402d406980d2 0x1bd41d783db07ce 0x150c05f84ff0d76 0x26dc4e889530a8a) (w 0xc8436786d50dae 0x218c45288af0696 0xb4401d844b00d2 0x2b4001801f0c12)) (q (w 0x16e17981d88077 0x1cbc0ef88330489 0x4dc15c84690762 0x26e04d80ee80d3) (w 0x16c04d80690611 0x25944e88983012e 0x1c7438d88f31222 0x13d42a187230e32))) (q (q (w 0x219c4008871108a 0x13d46f6885480b7 0x136409e885b0696 0x7c225860900b6) (w 0x16c26c884c80b7 0x16e01d80ad0006 0xa8445d82db109d 0xec02d88651146)) (q (w 0xe0568003003e 0x26dc39189110095 0x12b428f401f8e32 0x11f42a285b7079a) (w 0xc437f87230e9a 0x6140038e8b04ee 0x2b4207880110ce 0xc225823f0896)))) (q (q (q (w 0x12e0aa81c48077 0x372c36782f11239 0x127c6db80e311ce 0x11d42b5862901ce) (w 0x1c04f844b0b96 0x1a9a02dc0ad0006 0x15d40bf4069898a 0x26d42d28a42812f)) (q (w 0x25c2bb81f5028a 0x6b422585cb04ee 0x16c2e480690552 0x1c04f840f107a) (w 0x2b40018185027e 0x2324175874c812f 0x27c13b8adb0b6e 0x1bfc34784a68137))) (q (q (w 0x112c092843b095a 0xf34256840881c7 0x1bfc391847d0816 0x9dc04d855705d6) (w 0x103c003809f0896 0xec056809700b6 0x16e2c080688077 0x4fc034c31b01c1)) (q (w 0xf04262846e812f 0xec155409b877e 0xf342ed403b8006 0x4d4075813a81df) (w 0xbec17f83470272 0x15b44f480d90a52 0x9dc3d688b50456 0x61400385ad0532))))) (q (q (q (q (w 0x219405688b11026 0x1324085403b8076 0x3c00c89a719ee 0x3ae01d849681b3) (w 0x9dc04f837b01e1 0x18143fe8855000e 0xec07580ad0c12 0x2e4c28281d681d7)) (q (w 0x11bc52b81230196 0x39c2b380d50972 0x1a441e9874b0bb6 0xc26c80328197) (w 0x50a001c0eb0076 0x1ed206ac1b70596 0x2c6c54241118002 0x38a42028eab0237))) (q (q (w 0x49600087030c06 0x2134422838910a9 0x40888125026b 0x48c1ff811a824b) (w 0xf4c03884e909ce 0x4440538001057a 0x1aca08dc185024a 0x49659184fd0b7e)) (q (w 0x6fc14f805704c5 0x118c1e6812510b6 0x212c10084a70952 0x211424e87c1109a) (w 0xf342e641258002 0x15c553826319a2 0x37c42d81bf053e 0x1a1c4b589bb1306)))) (q (q (q (w 0x175c09280e70286 0x212c42688450f82 0x4302849d0402 0x11dc08540df8236) (w 0x2612092c4a9094a 0x1de43c5878f025e 0x1f42097c43b1382 0xb643b883330456)) (q (w 0x1c04f87210806 0x4bc1e684a508c6 0x36403b82cb0a72 0x2a9c21f81850002) (w 0xb40df81b70a16 0x1abc343896b0982 0x37c06a868b0df6 0x2c0c3e1412f8236))) (q (q (w 0x4bc431886b10e2 0x1dc0db86871376 0x426080d901aa 0x4d406f811b030a) (w 0x155206ac00101be 0x29c06fc3d30b16 0x29e06a811b030a 0x360416140d58c0a)) (q (w 0x2bbc34586af000e 0x1f0409481bf0f02 0x3540008845093a 0xd4405b40a7814e) (w 0x15241998a490526 0x72416c81f903ee 0x1a2c210896b0df6 0x36dc04f822b0d0e)))))) (q (q (q (q (q (w 0x2de0538021000e 0xfa43af85c108cd 0x2ba206ac00108f6 0x1ac432f86fd010a) (w 0x1c0c2809f13ce 0x8407384a9079a 0x4f427a869e810b 0x132410b87ad0f72)) (q (w 0x840008085095a 0x29c05b80ed05ba 0x462042c02d01aa 0x845df84ad14a2) (w 0x218c27a83670f06 0x219401680d510e2 0x13245df40b7814e 0x2dc07680210f46))) (q (q (w 0x2194431887109ea 0x21401680d5014e 0x27c6488e52810b 0x62434586fb000e) (w 0x2aa422580011c52 0x24a40d78e32816f 0x2dc07688cf0f6e 0x180c74a8e291d56)) (q (w 0x21405380011552 0x213c1c480d6810b 0x2140008845109a 0x2de3028085814e) (w 0x21340a8875d0b1d 0x129c2548463079a 0x366206ac001004e 0x1bec2258007013e)))) (q (q (q (w 0x35407388ef0d16 0x213c4268993108a 0x29c0008085016e 0x36b415489fa810b) (w 0x52a05bc3cd07a2 0x35625384a908d6 0x27c15e83d30491 0x18140538001000e)) (q (w 0x38c3d64119810a 0x1d2c25584c9079a 0x29c07380ed07a6 0x4640428007013e) (w 0x12240ee40e38c0a 0x841a088651176 0xf4c06680970a9e 0x38c0c686870e6a))) (q (q (w 0x40538185013e 0x181408c8085000e 0x13bc5a7818a8043 0x7c37f85431222) (w 0x10340038e0908fa 0x129c1e684750ffe 0x6145c780d50952 0x38e22580011096)) (q (w 0x213c013808501ce 0x4660108001014e 0x4341e7801d0215 0xebc25b84750dd6) (w 0xf341ed8417094a 0x1bec242847d0872 0x7c34585430a8a 0x38c0038e091b6e))))) (q (q (q (q (w 0x9c4288085030a 0x213c088844b0c12 0x4640108001014e 0x404280210066) (w 0x2161e688568043 0x318441f81f50af2 0x30fc3c180a784ce 0x35e06b88b481c7)) (q (w 0x1fda086c9631099 0x2b0c4384111995a 0x3ca08cc8630f06 0x21c67b411b88ea) (w 0x4d6010804c825f 0x26633e809910d9 0x1704370842f0601 0x1d4443e8cbd072a))) (q (q (w 0x11ec41680990aca 0x181409a8001052e 0x4e60f98006826f 0x17a209dc77b0fee) (w 0x6cc09d413d876a 0x1f843fb82570f76 0x4e43bc413b8042 0x19c209fc7c30fae)) (q (w 0x2854140827d06be 0x260c5a68a1b13f2 0x150c38e871b13a2 0x1e0c2cd850708aa) (w 0x50e433880110e2 0x34457815f0171 0xce41f988a11252 0x21c57f882f000e)))) (q (q (q (w 0x674304813f0286 0x4d409b813b034e 0x22ea006c60501ae 0x1c46d81371d0e) (w 0x343f58865034e 0x2152006c02101ae 0xcc205cc00d0002 0x5cc0578a9f02ea)) (q (w 0x1ac44b5866d12a6 0x24c13c89270d5a 0x6743e080071b02 0x1e0422680b9108a) (w 0x213c01087df034e 0x33ca006c001001a 0x1f843f887f70272 0x3409b85390042))) (q (q (w 0x34142800d0356 0x152006c0010042 0x5342244021833e 0x219407587e0815f) (w 0x21205cc00d10ba 0xc432408583ea 0x10da09ac00d10ba 0x132408d41378782)) (q (w 0x4e60e582e48237 0x4ee2cd835b07c5 0x19f404c82c10ded 0x1da04cc60505a2) (w 0x1814749813f8982 0x53429f414390c2 0x254c12e85268297 0x36bc32e86d70b32))))))))) (q (q (q (q (q (q (q (q (w 0x13bc2cc8e1a829b 0x5341a1875f0dc2 0x21743028e93029b 0x5564328007001a) (w 0x13bc27a814b10c5 0x1f8432e8e1b00aa 0x554438859b026a 0x2174435860510ca)) (q (w 0x50c09ac007001a 0x1f8401088188287 0xb455383fd087e 0x180c2cd886f01be) (w 0x9dc09a814310e2 0x21ac4308605000e 0x10e2010c00d10ba 0x193c049844f0b1a))) (q (q (w 0x2b4026413580f6 0x9e42f24143801a 0x55600680028297 0x31ac4838097048d) (w 0x21f425681550896 0x3400381850aca 0x25e30281430132 0x21e445a822b0ad9)) (q (w 0x15943a882f1012e 0x84302800d030a 0x25e00381430132 0x2663f1814d0fd5) (w 0x21c12780e10059 0x8400680970132 0x50c30282d1105a 0x152c3d24097800e)))) (q (q (q (w 0x14fc25684c90246 0xb4406680750196 0x21da065c00d10ea 0x31ac0bd80cb070e) (w 0x21e400381850896 0x8404b8143110a 0x5ea065c00d0c0a 0x112c066c1f31d66)) (q (w 0x21fc01080cb0fc6 0x3443c8097110a 0x87409840cb800e 0x23fc1f384850ede) (w 0x3c42058a9f0b3a 0x1c8c3a6877f154a 0x209c464810f0d32 0x182404b802111a2))) (q (q (w 0x1c06582770286 0x395c077845a81c3 0x21c4ab83e709fe 0x112c2058a9f017e) (w 0x254c0aa877f0fe2 0x1b5c45e89b713a2 0x2ed42d386cf0daa 0x84302827701c2)) (q (w 0x38600380cb012e 0x38445a846d1175 0x32c04b8021000e 0x32e09f89ac812f) (w 0x1fdc3ca84951631 0x29ca070c7f7070a 0x1da434a89a90916 0x6ec0d88c5f01c2))))) (q (q (q (q (w 0x130403b8007001a 0x37c0168aa7087e 0x181430483a30042 0x190a070c0970286) (w 0x1f8c43b824718d6 0xb4a077c00d10fe 0xc4447381b50d9e 0x1dc00681671b6e)) (q (w 0x37c26080ef05ea 0x181430483a30042 0x38402c80070286 0x11b43fb40e1812e) (w 0x1dc07780e10fe2 0x18241d180df0982 0x25c01086050286 0x4d43ca40e1800e))) (q (q (w 0x1d9c454410f91a2 0x177408785a708ca 0x23fc40585790c46 0x1b544e886cf136e) (w 0x15434a82f5071e 0x1640d4819f11c2 0xb455381a5087e 0x21c097807701be)) (q (w 0x1c0708185009a 0x25c0108605001a 0x22a4380878a8043 0x21e1e2813680b3) (w 0x343c084550a29 0x3401f40978042 0x38615b813a807f 0x2240eb81d507c1)))) (q (q (q (w 0x4be2de88148113 0x211c3ef80eb109d 0x213a075c021001a 0x3442387df0006) (w 0x21421d40038042 0x12c403408584ce 0x21e4635834108ea 0x3443a87e30552)) (q (w 0x12c10181088097 0x16b4635834108ea 0x3ac43c85ef00b6 0x103c00687e3015a) (w 0x91c24d88768097 0xd3c12f4109801a 0x65432d818d0bc6 0x124400f80be8263))) (q (q (w 0xac3a340bf895a 0x13c09880be8057 0xc5c5d3812f0f4a 0x9bc01584ad0566) (w 0x22142cd891b04e6 0x17bc63581090096 0x21e443f844b015a 0x34402887b0fc6)) (q (w 0x92025c0b901d6 0x143518d9505fe 0x8425784b30922 0x17dc6e540bf84ee) (w 0x2fc230812705e2 0x2ef415481ad082a 0x962093c1f50896 0xf342ce8577017e)))))) (q (q (q (q (q (w 0x49c3f48c8f1412 0x1dd43cc834d03ea 0x16b402d88ff136e 0x1c243fa87f701e2) (w 0x1c1158bbd04ee 0x1f9c3f587f10896 0x12c01d87d90fda 0x3420780eb0172)) (q (w 0x31ac18281088097 0xec43c887f0896 0x1c0258003001a 0x1fdc04c87f48007) (w 0x1fc42258709177a 0xc3f087e30fd6 0xe006804b000e 0x216c04b819b05a9))) (q (q (w 0x2d4201dc0030042 0x213452484ef0b8e 0x1f044948349059e 0x215403d87810336) (w 0x3c447f86bf1b02 0x9dc00187fd108a 0x211c003844b177a 0xbba025c021001a)) (q (w 0x7d404586291a06 0x23fc739876f04ca 0x21bc411827701e2 0x1c00686010bf6) (w 0x1ee0258003020e 0xf1c275847502e1 0x34143f982a9125a 0x238470c895a812f)))) (q (q (q (w 0x24a420287c50336 0x21fc01f809710ee 0x2e8c006844b10ba 0x33443f4097820e) (w 0x112c2f58097110a 0xc003800d10ba 0x39204bc07b0096 0xf1c275847500da)) (q (w 0x18c41cf40b98552 0x8c40b78485083e 0x26d42a285430b6a 0x7d419c8e85038e) (w 0x135c00686291936 0x1dfc2bc82910176 0x22c030874d0e46 0x2e8c5dc892d0172))) (q (q (w 0xc68285eb020e 0x12c04b82770042 0x2ee408e807b000e 0x1ee02580030bd6) (w 0x41c31485750801 0x129c2568460817f 0x41c5ca80d305e2 0x3ae1648ba0819b)) (q (w 0x22c03086ff0e46 0x2fc22580cd125a 0x20da05fc277020e 0x253436b40cd80c2) (w 0x344e980551b5e 0x25c03d80be8213 0x12e001804b000e 0x26d40fa857d0795))))) (q (q (q (q (w 0x22c05c88bb0696 0x223443289eb125a 0x213c083800d10f2 0x24c066407b8042) (w 0x25e13b83390f1a 0xd24611822b1169 0x25a05cc7cd0c0e 0x51c0cd8401079a)) (q (w 0x17ac5d1807b0172 0x219408386011172 0x9dc0018021109e 0x1c025800d10f2) (w 0x21dc0cc80668097 0x12b425a874b0f4a 0x2ee203dc10710fe 0x25e1e9842b0e2a))) (q (q (w 0x1e140cd806710ee 0x102c391897f0296 0x220c083887f00f6 0x84006885d108e) (w 0x2e622581ea80f7 0x1dbc06d820d1b29 0x3c435188ff004a 0x21bc41186e31ce6)) (q (w 0x1ec13b844b177a 0x1c02580030042 0x1ee0838096804b 0x66c4708e190645) (w 0x1ec43b806780ce 0x2174423844b10fe 0xea04bc021001a 0x1c04b8025029a)))) (q (q (q (w 0x16201dc0030096 0x1d342a4811912ae 0x24c03086ff0e46 0x534084819b055e) (w 0xec083807b0896 0x34012809704ee 0x9602580070006 0xee006806710b9)) (q (w 0x66c3e686070835 0x1ec45a822b019e 0x32bc173405984ee 0x1b3c17881f50d7e) (w 0x9dc6d780c31342 0x16400340678456 0x94427886510f2 0x8400680030096))) (q (q (w 0x31ac73287c48007 0x96006885d0fc6 0x24c03086ff0871 0x12e13b8783089e) (w 0x1663c1813510d5 0x18e43dd83490185 0x25e3ec81bb036a 0x25c62f843d0ef5)) (q (w 0x34413b87f10fd2 0x1f7c3f087e30c02 0x2b400180210fea 0x308a04bc007001a) (w 0xd244268d810266 0x1ed413b87c10066 0x3442388450512 0xec43f40ad8042))))))) (q (q (q (q (q (q (w 0x1e14227807b10ee 0x2b400685fb0352 0xee0018007012e 0x6a4747807f014d) (w 0x1b5447f89b713a2 0x9dc46b8bb50d9e 0x1f52053c60110de 0xd241ff88ad18a6)) (q (w 0x113c70a895b0646 0x39cc4678e8f00fe 0x180443780a70352 0x6a4025407f84ee) (w 0x41c431886b080a 0x25a025c0ad00f6 0x3712053c0030352 0x1b3c4da86bf03ea))) (q (q (w 0xd245f081330126 0x2fe3e8878f1152 0x9dc03381c91341 0x113c2dd40678456) (w 0x19c1a487790f96 0x67c13b8021017e 0x19e001807b020e 0xec03f804b014e)) (q (w 0x25c0038003015a 0xd240468e648077 0xa243ef8e090f82 0x840068847108a) (w 0x7742cc80c08097 0x190c4ea85c70686 0xfc43f83330662 0x1a1c094896b0e6a)))) (q (q (q (w 0x1f8c63580250f8a 0x130429c800d10ba 0x11ac63a4025836a 0x124c55383d708ae) (w 0x190a01fc0030076 0x3a2c431886b0a16 0x37dc454407b8fc2 0x1b3c11588e70fe2)) (q (w 0x1fe13b8daf1846 0x1f443e5809f0c85 0x26a403f83490f76 0x103c02d803f00f6) (w 0x130400381b5004a 0x2702012c0030076 0x1cac36d84df079e 0x318402280430afe))) (q (q (w 0x19a43a180b10082 0x1f8c3c2844f06b2 0xfe006885d100a 0x1d34111891f01c5) (w 0x1e0c018844f0dfe 0x238440088670fc2 0x16da020cc5f001a 0x1b3c3a1891d146e)) (q (w 0x1fc41ac878e8087 0x15c02188ff124e 0xfc02081c10092 0x8c01288e118be) (w 0x182400684c1062e 0xc003804b0076 0x4e427c8744804b 0x10fc02188ff0eea))))) (q (q (q (q (w 0x3bc553855104ee 0x1aec371802d0dd2 0x182401084c101be 0x9400180070076) (w 0x27441fa8084804b 0x1b3c36a88ff136e 0x1f04227809317c2 0x3442388450f02)) (q (w 0x242c06a403f8042 0x67c01f8107192e 0x3428081a911c2 0xc01d84c115fe) (w 0x92020c007004a 0xdaa021c0030352 0x41c52f84730022 0x10c470819f007e))) (q (q (w 0x130457f80070082 0x94001803b001a 0x21fc0f98884807f 0x106006885d0f0a) (w 0x1e043e08d81018d 0x3442388450512 0x67c01240218042 0x19c02c40458006)) (q (w 0x1b5447f89b713a2 0x11402a8daf0d9e 0x8400680770082 0x10c01f803b000e) (w 0xc26080250006 0x34e401d400d8076 0xca4001c003001a 0x30f42bd8838801b)))) (q (q (q (w 0xdcc2c988f50a3a 0xa010c00302ae 0xdb4001402586c6 0xfe1fd80028077) (w 0xa020c1650005 0x584001404382ae 0x1260ae8002808b 0xa025c1590005)) (q (w 0xcfc00140558676 0x19e19e800280b3 0x8ca03dc3730005 0xa94001407f801a) (w 0x25e1b48002811b 0xa053c3650005 0x8d400140ad8546 0x2fe1b880028163))) (q (q (w 0xa060c9a50005 0x146c00140c39322 0x3362a98002818f 0xa067c7db0005) (w 0x18bc00140d1980e 0x38e590800281b7 0xa077cae30005 0x2a3400140f1957e)) (q (w 0x46664e80028213 0xa08ecc7d0005 0x2ffc00141279482 0x4be1fb80028253) (w 0xa098c6810005 0x109c001413387e2 0x4e63638002826f 0xa09dc6d30005)))))) (q (q (q (q (q (w 0x35f4001413f8e82 0x51e70780028287 0xa0a5cdff0005 0x14c001415588b2) (w 0x55e636800280a7 0xa0accd0b0005 0xa3c001415d8e4a 0x11e023800282bf)) (q (w 0xa0b0c1870005 0xc1c001406f80de 0x5be3de800282cb 0xa062c0c50005) (w 0x186c00141719a5e 0x5d6266800282e7 0xa0bdc74f0005 0x144c001417f8832))) (q (q (w 0x62618e8002830f 0xa0cac9210005 0x1e2400141b38a42 0x7163e980028383) (w 0xa0e4ca010005 0x14ac00141cb84e2 0x766469800283ab 0xa041c0830005)) (q (w 0x93400141dd8a66 0x7ce46f800283d7 0xa0fbc81f0005 0x239400141f9876e) (w 0x58e0b180028403 0xa107c8dd0005 0x240c00141218242 0x87614d8002842f)))) (q (q (q (w 0xa111c9970005 0x1ebc00142279a1a 0xd601a80028457 0x1f2118c2550005) (w 0xecc001400d801a 0x25604a800280fb 0xa119c2c70005 0x10441dd4003822e)) (q (w 0x45e1e983770c2e 0x45c2ff85d119c9 0x45e30b86ab07a6 0xf8211ac28912c5) (w 0x1d2a11dc0551712 0x8ea11ec0e70982 0x38dc426423b8ba6 0x1a94006423f857a))) (q (q (w 0xb1473d400d8482 0xc62118c1ed0462 0x20cc0ef4025804a 0x2fac6d641df8e5e) (w 0x1c25483cd016e 0x1ffc0ac81ac816f 0x34c331812302a2 0x2e3c25380b708c6)) (q (w 0x103c02d8855004e 0x191a05bc7130dfe 0xf8c4278599053e 0x8a41a182b701d2) (w 0x14a44e4894911ce 0x1d3405b80e7031a 0x21443fe82770062 0x1c207805b0c02))))) (q (q (q (q (w 0x1f0205bc8550f6a 0x14641e1884d1c5a 0x320c07181f109de 0x2ff40bd80b104a2) (w 0x211c04b8231178a 0x103c3da805b016e 0x18143ef8855004e 0x2de00386051c12)) (q (w 0x15e447f89b70109 0x9dc48e8d950d9e 0x3600683e2810b 0x1aa40fd81db00fd) (w 0x17c02e839b0d42 0x17613b86b71282 0x5f41de8c6919e5 0x1fe3f880070fd2))) (q (q (w 0xffc27781710f81 0x1bfc6348a9f0a0e 0x2f413d40d38e46 0x150c277815881d3) (w 0x2e3c06a801f0ffe 0x24446db80e708ea 0x9c225834101a6 0xd7440c40d3800e)) (q (w 0xd646a940d584ee 0x211c0df878104f2 0x124c553843f01aa 0xa243e087b500b6) (w 0x1c01380d3109e 0x34e42a859b081e 0x112c0a8c01f0db9 0x38dc3e08289109e)))) (q (q (q (w 0x216c01380d3109a 0x1f7c0038e0910aa 0x4a205bc0b70c0a 0x42fd40218042) (w 0x4bc14a805281a7 0x82c00640538202 0x14a44e4835706b6 0xc43a689491286)) (q (w 0x172006c09f04ee 0x17c4ed80bd0052 0xe32018c277013e 0xc9202ec2fd06aa) (w 0x7640da81f518be 0x201a05ec001000e 0x12b40b18003174e 0x1c8c648840b10ee))) (q (q (w 0x4a6000887f0dfe 0x2e9c6ac822110ad 0x554403820307aa 0x24440c58123032a) (w 0x17ea094c0010252 0x21e4225812903aa 0x762094c00118d6 0x21425682f102ee)) (q (w 0x156a0aac44b0816 0x21c1548815153a 0x51c37b8d870006 0x123c246864482c7) (w 0x1520bbc4a50b9a 0x12ac0f180830162 0xf340bb84790e2a 0x361c0b18d7b1b5a)))))))) (q (q (q (q (q (w 0x55445a81470dee 0x16c0ea86ff0e46 0x27c13b8053081e 0x2f4c0304147800e) (w 0x27c0a380619222 0x5ca0a3c00704ee 0x33e08080cf1da6 0x1c05b81470251)) (q (w 0x8541f382cc8203 0x266c2db84850b3a 0x1d3404285450a86 0x22e4175844b0e46) (w 0x27c30088cf118a 0x4a4080814784ee 0x201a080c007016e 0x7240b8818700e6))) (q (q (w 0x1b742778abb10ee 0x12b45d3801f153e 0x21e4225859b0056 0x4442880510fe) (w 0xb243154129813e 0x307c358857912a6 0xbc40ec81f504ce 0x9dc04f844b010a)) (q (w 0x26d40708940810b 0x2bf41c940e184ee 0x7642f0873105e2 0x7d40028db3041a) (w 0x345c223844301c2 0x22ec175874d1336 0x204c4588525116a 0xb440948277010a)))) (q (q (q (w 0x4a604f81d50c12 0x55610183d510ad 0x4040038129016d 0x40a385fa8203) (w 0x40600380b70202 0x9dc04f831505dd 0xd0c01d8c79028a 0x409081330382)) (q (w 0x2a9c16f8ce48253 0x21dc0e28493100e 0x27c0da87c51c6e 0xd62099c87f000e) (w 0x5a43c28743089e 0x130402d8ba70266 0x1c0ea8129110a 0x103c099c00110fe))) (q (q (w 0x54a0a2c0b70202 0x51e2498ce502b2 0x10fc09583990fad 0x125445784390c86) (w 0x228417586ff028e 0x1c04f88c911a2 0x1d2421f884082a7 0x1c2498147154e)) (q (w 0xc40ad8a5e82c7 0x1d24027800d01ce 0x18dc553400d8c12 0x210468b843f0af2) (w 0x58c006859b0063 0x54c04f82eb0e9a 0x3600382770982 0x58c0068313101d))))) (q (q (q (q (w 0x16c0298ba702a6 0x1cec20782d10982 0x27c030874d0176 0x18d2006c00704ee) (w 0x1439885e115fa 0x111c2218db3041a 0x166c42080e11a2e 0x4a40068144800b)) (q (w 0x1c05b810103aa 0xc62608030801b 0x13e05b800d01a5 0x239c0fd80e90315) (w 0x2524367822d0052 0xd0c1c789e9136a 0x4a40f482070e3e 0x233c04f82d10242))) (q (q (w 0xa613b86011046 0x2314014800511ad 0x1d343b988cf1046 0xb4404f80610c02) (w 0x1c05b804f04ee 0x31da002c00d0202 0x16645db8647017e 0x2a7c55284ad09de)) (q (w 0x1f8c391874d0816 0x20c255400d8002 0x18940018055091e 0x15ac2ba81d10162) (w 0x1bdc0ec8c770406 0xc8448e834305e2 0x1c067800d11e6 0x2dc0ea80010fc6)))) (q (q (q (w 0x2474112828c8007 0x1eec479897f030e 0x1d34104835706b6 0x210470d865d01aa) (w 0x75400187f70b36 0x1fac2258bbd0fea 0x1fc43f687d905a2 0x2dc00087e304ee)) (q (w 0x1bda001c007000a 0x48463b800d8076 0x247417880bc8053 0x1d34479897f0a76) (w 0xa43fb859b0062 0x43f187f103aa 0xc05b8007000a 0x345a001c0051ab6))) (q (q (w 0x7ca002c5570ab2 0x1814068402983a6 0x9dc27b814e8063 0x213c42387c1109a) (w 0x9e0038605004e 0x12c20083d50061 0xf54200404f8322 0x7c2030cc9700a7)) (q (w 0x21c154815702b2 0x103c02d8027038a 0x2c1568108804f 0x9e00680270012) (w 0x27c045009d 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581239),(1,13020414067),(2,202316918038575),(3,46),(6,16980582581),(9,98967590600843),(11,1139547610761871474),(13,657604719695413264),(15,1589889421086547982),(16,139104865706141),(17,123707944271896),(18,136902151151792),(19,5132066191570440836546581912305779),(20,58639617559786961476042867),(21,3984933617466784104479),(22,14832844914),(24,819742553758810227),(25,120408737988662),(26,100615985348672),(29,16980091061),(30,124809268363378),(31,873796743262683250),(32,14698111115),(33,14698127515),(34,14698143899),(35,87421711663239),(36,10671579275),(37,10671579283),(38,16643448862),(39,100066229706867),(40,3579082717203190374425),(41,981867191937851507),(42,12617924778),(43,136903962787921),(44,12617859226),(45,16711958729),(46,1441218405574549533),(47,2398328957551734112270),(48,65893209393483081640394867),(50,6752301057430980018240),(51,12617924762),(52,1139547609620824178),(55,103366375071858),(56,1013431426891661426),(58,9187473964634549231730),(59,9335174021313803599986),(60,124259512238194),(61,16980091037),(62,124806851903602),(63,12323406932070222774286),(66,75262384297308931645366303),(68,1098958582689349746),(70,12282388594),(72,12323433926725791727647),(74,138550747037810),(75,16980123837),(76,626472923775679552784485965854),(77,136903896146034),(83,12953559213),(84,15975704609032015044622),(85,106394770294026689950908432),(86,12282388627),(87,986399382491619485),(88,11611234443),(89,136904298954833),(92,9150404769022795497519),(95,16980091053),(96,87421577379930),(97,106115221569709),(98,873782999367336050),(99,124258908299378),(101,76472859999262357639282752),(102,100616455241842),(103,1499283),(107,15033966698),(108,136902285377694),(109,1139547610090496114),(111,1121520016971808882),(113,139104060408001),(114,716152614362857526),(117,106397795267285618568994896),(119,120410617757835),(120,139101174317210),(121,118761349914771),(124,14094114951),(134,8043600157041117020191),(135,911224825362946110661669167151),(136,138549069193246),(139,76171477238716123273674866),(140,120409141100703),(141,136903895752851),(142,864778550032515136),(143,120406120915058),(144,139103321907373),(146,65289299989585168218243186),(147,106114483306650),(150,9187424416792713904242),(151,100616455241875),(152,9298276030114432475250),(153,75263971212748563910492191),(154,111233499189733037753884689),(155,824252201572737178),(156,134155586691186),(157,101167352037490),(158,15053083660431359811636),(159,134154512949362),(160,14496768135),(161,139101174382762),(163,1013430326104965259),(164,616560635797423483516124266510),(165,106115221528730),(166,9335173960282921246767),(168,65286606382107599825002510),(170,127555630850163),(174,87421577379868),(175,12282028146),(176,1139547061542723736),(178,7158183477945102811250),(179,1013393482733314071),(181,1121530462869323986),(182,986386186137419890),(183,11946639498),(186,8043591158639566766236),(188,4612167956919937933359),(190,119857371242526),(191,14698078355),(192,139104865214519),(196,120960977551519),(199,559615396757690455727971287154),(214,9335174018564219273410),(217,1139511322314268811),(226,1794195),(229,120410617757855),(230,991347),(231,199018853261347),(232,873790146729820294),(234,16711606441),(235,124804368777350),(238,76473745618637524632617074),(239,1000366777345660779194189414434),(240,9335173996571838972018),(242,74960558977053760920043654),(243,1139504723767935110),(245,100615649935474),(247,4612167956919937794065),(248,116561924391106),(249,819748601005752435),(251,139100167594141),(252,12282126450),(256,100614911615090),(258,1044959372861030585),(263,109413688991858),(264,1630371791766306907),(267,103366375342194),(270,106115020046450),(272,15638143161),(273,139101174382746),(275,1139540463198101697),(277,100615985389682),(279,24696889441),(280,16980123829),(281,103366442541170),(282,8301854567472424206367),(283,11544125578),(284,16644595767),(285,9298276030113962606706),(286,1121520016971153431),(287,3691708069448637745133311850946574),(293,7674615729923577430152),(295,1139547609688113266),(297,4612167954169413992495),(301,16913375421),(308,166029410197518),(309,76473708689116182483255411),(310,122105197422654854925770786),(323,8265006121920630620221),(324,123707273224246),(334,111230362752390482434555965),(335,1139534415615557826),(339,14564114547),(342,819754100241612915),(346,123709622419650),(351,9335151509363584729282),(368,1139547609016713330),(369,1117015867454496920),(379,1013397336930467974),(380,1116998272919207993),(385,8080187367973986754574),(386,986350997066735630),(390,4612167954169413738513),(391,128107802738802),(395,136903694672025),(403,626465971271593633750669525106),(405,2398324453953180524558),(406,120960977608818),(410,130869909614858166656557073),(411,118756920647818),(412,15033565265),(416,986403773624868878),(432,10201333784),(439,68010084059992884757282950),(442,107213055205440),(446,1121515617918664857),(447,1657393389530579041),(448,9150296712870456139806),(453,4612231013360290201648),(465,15101091960),(471,1769969634775760968),(478,1504261105521123345),(481,1139532215182966941),(487,179225227747334),(489,14698569842),(491,1013426478418247825),(501,121510599155912),(503,9150593983438795243670),(510,35737819275295),(512,981893580485443699),(517,23623114840),(519,1859699),(521,14631395471),(532,134705409581170),(533,120406859235442),(536,98967590625448),(552,1121520566727778418),(553,1657518184167383113),(558,124808731189362),(559,15034097808),(560,436897546729095215),(568,14942425704640249831496),(569,8302016733896340799603),(571,14161174642),(573,139104933027954),(574,1504246260704862239),(576,139104664330354),(577,11807033199947460124720),(586,138553095848011),(588,134704335839346),(604,136905641074802),(606,117108257243250),(607,120410080493682),(617,436889847865720846),(620,4362526751),(625,8043645193034236928064),(630,8080619744875436965902),(637,14942313110800872046621),(651,9298280537014675341427),(658,138553498378336),(662,211692274311151633),(663,136347495653451),(664,1135030266232520860),(670,4612167953618516975630),(671,120960977158258),(675,37782879903088682849665072),(676,12323560071504010903566),(686,986388384623804530),(687,1135044008248418419),(703,1621361843598065704),(726,16711606425),(728,202317387866183),(732,12766128799737138642970),(736,1139547609687761010),(737,1121530463204868153),(744,124259646742642),(748,1139534415481356442),(749,120411020378226),(765,136352327688256),(784,9298140884736309698590),(795,9298280537015010918515),(799,554652149332885408491537424398),(801,68010046828697923591815182),(807,202317387800593),(809,1022417731935420554),(813,15089887040847405711394),(814,486442090432528431),(819,4612167953620664713230),(825,9298276030114432434290),(827,3449113),(838,136905573728409),(846,4612167953619658072093),(855,3481903),(862,1008912429134643228),(876,468418346074177584),(878,193522435891291),(880,1139547610761625714),(881,224308426063926),(887,3318087),(893,3481935),(897,16644489322),(902,13577668429443907780662),(907,711649014735487006),(921,1288059733152096281),(922,3416427),(931,59380608016472),(932,80273610948714),(936,1139547610493157490),(938,36271648728982117673140258),(939,120407999996018),(941,12322906984128577142857),(943,1139547609687883890),(945,7158165463546727645322),(947,1134992875118633051),(954,3383659),(975,139102516559986),(986,16644489331),(1006,6715326495144419672203),(1015,1013431422797365278),(1021,824241204979908742),(1030,136901480038553),(1034,1008886590141939808),(1036,486432744583692336),(1038,120960977551474),(1042,360328654200455182),(1067,127556637737075),(1086,1139547610493419634),(1088,1121515067424546930),(1096,333304857412976654),(1104,1134987379708313724),(1109,4612167954169413885981),(1115,1630414673927823458),(1130,9150409317152643817502),(1133,123154966773809),(1136,12886081585),(1139,3383583),(1140,1121516714007257202),(1149,9150593986187708997784),(1151,3383599),(1154,120406859137138),(1159,202864257859631),(1161,118760544723082),(1166,175926222979119),(1174,100615985512590),(1184,292764765259087886),(1186,136904768422041),(1193,3514721),(1199,869281599232671774),(1202,3383643),(1217,3416445),(1219,1121496924475826326),(1222,136351656951838),(1229,1657384041869484079),(1238,136352328237120),(1240,136354475720800),(1243,3383631),(1244,2892111),(1245,3416411),(1256,3481969),(1257,1135030266030686301),(1265,130306826453197),(1290,1711436585058926652),(1293,1657393389530382384),(1296,14094229639),(1298,1103501219409182857),(1302,1116998273120706712),(1318,6715263390866586460175),(1319,8154384215269987958920),(1323,120410617782426),(1332,139104597278924),(1342,3579082731499056414746),(1345,436897547735875654),(1351,3984965147614998364240),(1356,14497235079),(1359,23623114844),(1362,1657384043010334767),(1363,136904298954960),(1364,136354475810912),(1376,3579082711705095233561),(1379,9150566932150593126520),(1406,123617277192009961460531234),(1407,14496817287),(1411,233653469052945),(1413,486424497910841361),(1433,486432745187573774),(1446,1657393389530579024),(1450,14094033031),(1455,1504381501306388552),(1461,1711436585663029340),(1463,14496686215),(1468,118760544854169),(1489,16711753878),(1491,14497013895),(1502,544988886595018799),(1506,136903694753961),(1517,869294794311385104),(1519,213859844022278),(1540,53332220133390),(1547,1288079523287638030),(1554,9298023808193931870364),(1569,1441187618577834009),(1578,5387097863744825712655),(1583,86871082655759),(1588,183624952004622),(1589,864777994169081871),(1594,120960977617100),(1595,810742502202261534),(1596,864790096045736000),(1604,9150566928848098377817),(1608,1504261105521393678),(1611,824246152782233734),(1613,824246152782291087),(1617,1135026963334570077),(1622,86869808095262),(1624,7969939295830436675730),(1640,14295900304),(1647,4612208486566060294173),(1649,100954603745421208274419759),(1650,120960977617035),(1659,1769667),(1663,123154966773841),(1671,101167352135833),(1685,563008783803711548),(1702,711647909250457630),(1708,101167352037511),(1725,1008926170479853643),(1729,67707889381477186628796509),(1744,12766281925968196763674),(1755,157233317142550),(1794,136905573605529),(1795,436899746356256785),(1796,819741997224288271),(1802,292766964282376209),(1804,864770297587687439),(1805,486442092244508719),(1810,436899745752350767),(1812,136354073067610),(1813,138555109589116),(1817,136351656935452),(1819,4612167953617376223246),(1826,981871590655615111),(1833,16644579434),(1835,1135026959979126877),(1863,136349106462736),(1888,3948017612969421783054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2575397 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x60c0d684330c8d 0x1ec1e182ad0192 0x16c027802703ee 0x9e001800d081e) (w 0x5545d382210ec5 0x7540d980cf192e 0x9e001802700f7 0x2154041c5071155)) (q (w 0x213c42387c110b6 0xc003819b0c0a 0x7b411b4087804e 0x2de0b781f3055a) (w 0x29401480ff032d 0x2bc42640298006 0x1e0442a805b03de 0x71c302884f10b6))) (q (q (w 0x1cc035819701ee 0x4420788e103e6 0x21c01380030052 0x9c1538afe804f) (w 0x9e001804f0006 0x21e04581070151 0x1ac2d68137038d 0x7544968c970142)) (q (w 0xbc44a080348153 0x24b417481f50116 0x2a405680fd025e 0x215c1108afe8117) (w 0x80c3b1892d0072 0x1c04580090016 0x182045c0270006 0x1140258003020e)))) (q (q (q (w 0xc013808b0092 0x17ea030c7b5004f 0x112c075408b804e 0x180437f87231172) (w 0x1c083892d010e 0x18404580270006 0x11402580528117 0x12c0f281030153)) (q (w 0xc04580610092 0x8dc02c4027804e 0x22e08280a880c3 0x124083805301c9) (w 0x14e168804b008a 0x411882ad0445 0xa2c01284308153 0x4a056c0b10abe))) (q (q (w 0x2b4093828b004a 0x69c01487b50abe 0x9c00180010152 0x65c0d380a4804b) (w 0xc012801101fe 0x405b4025804e 0x940058009004e 0x9c0008030804b)) (q (w 0x92013c003004a 0x9601380030116 0x65a013c0030352 0xd0c70a402985ee) (w 0x181403388470f02 0x894003800d055a 0x9400181a903e6 0x16c0a340318f6a))))) (q (q (q (q (w 0x16e012840f016e 0x18dc28b8cd1154d 0x1a7442d40678982 0x1f0442688550117) (w 0x1c02d8605108e 0xc0cf87b50062 0x3fc0144031804a 0xc01880118022)) (q (w 0xef44564029804a 0x1bfc0e68e8f119e 0x6cc2ec81d5010e 0x1fec0368c9b006a) (w 0xc64968011020e 0x1304254856900cd 0x16e4968c9b020e 0x235c3c9859b0c9d))) (q (q (w 0x21c3a681cd119e 0x4464d803100b6 0x94014892d006a 0x2dba008c0070006) (w 0x65c3da80298982 0x440128003020a 0x40c01481968063 0x28b461280608053)) (q (w 0x10046ac82ef04d6 0x6a40058009066e 0x65c01b8039033e 0x4401880290206) (w 0xc0d280250006 0x6ac0014011804a 0x2a62008c011004a 0x13c00840298982)))) (q (q (q (w 0x1ec00140318006 0x13f418640318062 0x4743a4801b1142 0x12c02480c102ba) (w 0x26dc4e881348037 0xa400d403791fe 0x44022804b08e6 0x9c01880250006)) (q (w 0x9c02987b4804f 0x940d580030022 0xe0423040038006 0x48c0f540118fd6) (w 0x1c6db818b01ce 0x96003809f0006 0xf3425685db10ed 0x9e23e85451922))) (q (q (w 0x31ac43f80030896 0x239c38c868b0df6 0x1e9442387e30e66 0x1a014c879000e) (w 0x9e2258003004e 0xc13b814d0c7d 0x26c2018c007013e 0xc41fe80398172)) (q (w 0xc0344031800e 0xc60188028809f 0xcc22586671099 0xff442a885b109e) (w 0x1c04f800304ee 0x24140bf87dc80a7 0x14c014405b8856 0x26400340318062)))))) (q (q (q (q (q (w 0x243c55240538006 0x1fdc030c007195a 0xbd43f5898d00a6 0xc43cc80290fbe) (w 0xa400180ca8053 0x120c02e826c8063 0x130436784fb10b2 0x190c76088e707b2)) (q (w 0x4ac60b88251122 0xa2442687c1080a 0x1ff442888550066 0x1c001809f09b2) (w 0x3242018c0290062 0x1bec01688770166 0x26b4399868b01be 0x1c423887f18d6))) (q (q (w 0x38dc3e0405d8006 0x216c0198289109a 0x1c04f84d910aa 0x8c018805d0006) (w 0x243c4cd40318052 0x1fdc2a6843f195a 0x130406f8077005a 0xbd40038003131a)) (q (w 0xc43f187df0f32 0x27c01340298052 0x1c6434586fb000e 0x21e443f802511ce) (w 0x188a018c029004f 0x11ec03e81dd093e 0x2343cf80db05c2 0x7d409d405d8006)))) (q (q (q (w 0x9dc48e826705e2 0xc4033c003000e 0x1a2c47386af0d9e 0xa40038025013e) (w 0x14c46a80108063 0xc014808d000e 0x19a008c0310fc6 0x1a2c35788e70d9e)) (q (w 0x19e003809f004a 0x197417883430465 0xc0038cad00c2 0x1f8c3f58003012a) (w 0x4601480110062 0x33409d821b00c9 0x85c01d8c7903fe 0x21da018c0030242))) (q (q (w 0x4cc06f854f0422 0x21fc01286870e6a 0x33940eb40618006 0x1c41e98079038a) (w 0x89411d40658006 0x166c10885950a9e 0x57c0328877080a 0x21fc018809500c2)) (q (w 0x1cd40088003011a 0x1f8c01480250d0e 0x18f420984348063 0x127c040813f016a) (w 0x86c1eb854d056a 0x33409d877b043e 0x1fa40ff89b7077a 0x1c5c63b87ef0d9e))))) (q (q (q (q (w 0x57c01d891d00ca 0x1740fc821711aa 0x1fc404681210f3e 0xee003800300ce) (w 0x1bc21f83431031 0x57c0168717154e 0x166c13b81f901be 0x19c3f8803b012a)) (q (w 0x1eea02ec0070006 0xd0c1ae815f02ca 0x166c02e87f50716 0x19c3f8803b012a) (w 0xc003803104ee 0x1caa008c0110052 0xf742bf809d17be 0x2a0c1038c090e8e))) (q (q (w 0x10142cc81e1095a 0x21dc00b85c1049e 0x1c006804f005a 0x112c001887f0c12) (w 0x4641a18d2a8053 0x14fc482807309de 0x286a018c045097e 0x31a402ec59504c2)) (q (w 0x1c744db877513a2 0x21dc20286dd0e32 0xa4442859b0062 0x21fc00380030896) (w 0xa643c8011135a 0x10fc4708e191665 0x2a9c20281a90b36 0x1dc0168877110a)))) (q (q (q (w 0x130443f800701be 0xa400880318006 0x29f443b4029935a 0x11423184e3095a) (w 0x288402389130246 0x3340f58201041e 0x441158107006a 0x11e43c80030052)) (q (w 0x7f432983270ce5 0xd406682e90016 0xc4046822b020e 0x440018029008e) (w 0x28405180c48017 0x87c10d80b50326 0x20642c180570ea2 0xd0c0f08433085a))) (q (q (w 0x166432285c114d2 0x340278017005a 0x1c001827708f6 0x12e42e18e24802f) (w 0x295c0f884ef07d6 0x12fc04d853f061e 0xc003804507a6 0x66c09a80aa8053)) (q (w 0x23fc4db89d112a6 0x1b5436b8e571946 0x112c48e8e250d9e 0x166c57e865c8063) (w 0x214442a885b0dc6 0x1c17a82ff0ffa 0x5e43d540358006 0xc401a87b90f66))))))) (q (q (q (q (q (q (w 0x5c30480070052 0x274c022853e8053 0x66c143825309de 0x26dc4e881350f1a) (w 0x310c36786d511fe 0x1eb442788b51176 0x5c00180070052 0x14ba014c0110016)) (q (w 0xffc0c48c89177a 0xf9c1d786eb16be 0x1b64277841f090a 0x112c7128aa50816) (w 0x254c36789b704ee 0x1b544e880050dae 0x2c00889b1123a 0x1601482f9000e))) (q (q (w 0x14014c00301bd 0xc038853e8063 0xc0268032806b 0xc60188011030a) (w 0x1f44454876719bd 0x43c3118a1b0bba 0x23fc4db89d10af2 0x6a436786d50db2)) (q (w 0x9dc621843f033e 0x130401682f5154e 0x5c00180070046 0xc4008800b000a) (w 0xd0c5858780802f 0xafc3af81a90b32 0x11ec03b84cf053e 0x22c00382770006)))) (q (q (q (w 0x215414487c1109a 0xc4003800b002e 0x1e0200bc011000a 0x1c0c36786d5006e) (w 0x1c0d4891d0302 0xbe4002800b0022 0x1a743e04023802e 0x1c0c7148e2b0512)) (q (w 0x1c0118185009a 0xc4002800b0022 0x8641934005802e 0x334174804b0ca6) (w 0x44115810702de 0x2e0018005011a 0x4e4339861f1225 0x12c0e88653041e))) (q (q (w 0x41c0b780cd05d2 0x2c001808d0456 0xb2002c0050022 0x2e001875f009e) (w 0x92c2bb84290285 0xfe4085811f1442 0x135447d84a1144a 0x32c40e183ef05c6)) (q (w 0x71401083d30082 0x584240800100b6 0xc00280970016 0x1edc07684d28023) (w 0x180c714809f080a 0x35c0008aa9131a 0x213c25a802a802f 0x1f7c3fe87a110b2))))) (q (q (q (q (w 0xb40718599002e 0x4003800b0022 0x460028003012e 0xf4c28889e318e9) (w 0x4343ef4017844e 0x6fc010cac70c06 0x40db80970016 0x440018005002e)) (q (w 0x28541cb829c8023 0x20742778a4f16d6 0x27c001889107fe 0x84c0ef4017800e) (w 0x285408981150bce 0xebc28480dd16d6 0x16c41e786eb0dde 0x11f400b8cfe8047))) (q (q (w 0x2d54255802f0046 0x1494256801d07aa 0x205420a88b11176 0x4b41a08cb10f9a) (w 0xf4c09180430082 0x402d81c50136 0x19dc34389830c12 0x9a437d89d10d12)) (q (w 0x35c6db868b0d5e 0x140088007013e 0x9cc2bf40178006 0x114c23885b50e5e) (w 0x2b04117844b06fe 0x239c38c868b13a2 0x762cd80ed1b6e 0x228c0488e370d79)))) (q (q (q (w 0x5c2a4801d1af6 0x1bec04f86090022 0x3b40038db70d16 0x1e3a00bc00501ae) (w 0x8942bc852d169a 0x52c02c845d040a 0x4940048e4502de 0x29c1e68495094a)) (q (w 0x5d40df847d0872 0xb455381b7087e 0x130406f8881178a 0x27c00180050002) (w 0x274437d8017000e 0x440038db70d16 0xc143d5400981da 0xac256801f0dba))) (q (q (w 0x1c04f879b0006 0x166c1b080178896 0x4400487b90f66 0x196c09e8b6a8013) (w 0xd7c13989830eaa 0x34ac2a3871b0486 0x12b4283840b151e 0xf4c0218cb10f76)) (q (w 0x1400081c500b6 0x1f640018609000e 0x443fb87f10fda 0x17403f40238896) (w 0x1c744db877513a2 0x1fa40be86dd0e32 0x1fc400380050046 0x8e22580110fee)))))) (q (q (q (q (q (w 0x1fa462f8d4d0291 0x1c06f895f005a 0x44401187eb0006 0x1400887f10fee) (w 0x12b40a8884c8047 0x1c225802b0066 0x2c1a015c7fd0006 0x36dc3c0868b04f2)) (q (w 0x38dc426823d037e 0xac42782890f82 0x382442d88550b36 0x4400080230012) (w 0x260018005000e 0x2aa471586030039 0x166c00b401d8002 0x35c00e87b90f5a))) (q (q (w 0x240088007000a 0x153c45b84e6802f 0xc08b807107a6 0x38cc0da8792803b) (w 0x744568e37077a 0x27c7298e2b0c06 0x1a2c37d86870e6a 0x40b380071b6e)) (q (w 0x240088017000a 0xa2411f87c0802f 0x21542cd802b109e 0x5c704885910b6) (w 0x2400380110002 0x44c68003000a 0x4b2004c009000a 0xc04d83d314ae)))) (q (q (q (w 0x2e04b800a8023 0x49a008c0450021 0x2bfc06280130162 0x4e001821d178a) (w 0x1e2a00bc49519c5 0x9cc13c87550eb6 0x2d340e782bb0486 0x166c50a8b6b1436)) (q (w 0x260c0d38339002e 0x1c6c4db877513a2 0x12b42a087190e3a 0x182400380d70026) (w 0x2c0ce801113a6 0x9e426e878a8027 0xce42558a1b08c6 0x2240d3810507aa))) (q (q (w 0x260c6d08b6b0bba 0x1c7438d896513a2 0x1240258a9f0e32 0x35c00380130246) (w 0xc0ce801113a6 0x24c33340138016 0x69c19c88db0f1a 0x4400988bb1146)) (q (w 0x2406b80070016 0x240c2804d000a 0x2e00280090356 0x35c2028e0717b5) (w 0xcc42684f7000e 0xc0ce87c1109e 0x2c00280090002 0x1600280090356))))) (q (q (q (q (w 0xc002847701e5 0x2e0dd80048013 0xc2258c6b0605 0x1d429f4011800e) (w 0x21e2009c0430006 0x109429b40118022 0x1e401f818f01de 0x1447483d30236)) (q (w 0x4200bc00308a2 0xc019401189b2 0x12340b540118022 0x21f42c081f10ba2) (w 0x2fc370842f06fa 0x11ec70281e10b82 0x360018005001a 0x112c635801f0a85))) (q (q (w 0x13d400380050992 0x4443c8877110a 0x53200ec00d09b2 0x216a00fc0070006) (w 0x2134423801f02f2 0x74427800710aa 0x7602980118022 0x1eec00986211c35)) (q (w 0x743fb8cad0106 0x1fc43f587e3000e 0xff44d680118022 0x112c5de4013800e) (w 0x4c01c8846803b 0x444c680070022 0x4403380268023 0x3ec0b680cc8027)))) (q (q (q (w 0x7e001808d000a 0xc046880d0009 0x1c00e87f48047 0x4c3f187eb0046) (w 0x134403b40118022 0x1532009c0050006 0x1400184c3065a 0x6c4002401d8a22)) (q (w 0x7600e80108047 0x23c261812b0c85 0x21fc3c287c510ee 0x8c00281bb000e) (w 0xcaa013c01d0022 0x6ec0038c5f11c2 0xae0138011000a 0x1d3402f86130e19))) (q (q (w 0x213413a83350256 0x1e0452687c110b2 0x9c01587fd10a2 0x6ec0038013003a) (w 0x760088023000a 0x4400e80131319 0x7601480108027 0x14f2005c00b0021)) (q (w 0x2c3c288e1011e 0x1c43f888510ee 0x2132011c01d0026 0x317c470832b046a) (w 0x8c0058011000e 0x1040eb401d803a 0x45c0a08009006a 0x4400280030986)))))))) (q (q (q (q (q (w 0x38ca004c01d0026 0x38a47158e370362 0x1c0058c5f0e06 0x740098011000a) (w 0x199c3f440098012 0x1fbc06f805718be 0x6ec3bd82750006 0x1fdc4c68007000a)) (q (w 0x4c00487e30fe2 0x134418b40098022 0x48c2dc400b800a 0x7c0f584a700ce) (w 0x1a1c4dd84c301f6 0x240088005004a 0x15cc09840138006 0x343c01d8b79019a))) (q (q (w 0x23400284c301f6 0x44004800b0006 0x1572004c0130fc6 0x24002800301ee) (w 0x10d412d80588017 0x65c036806300d6 0x12f400d81f1018a 0x3dc26481411746)) (q (w 0x2400680050006 0x66429881a108be 0x2c004800d000a 0xe2008c9ad0017) (w 0x240c28007009a 0x152005c0110016 0x4600181e7007e 0x2400281a50015)))) (q (q (q (w 0x12c10181e48017 0x3340f589870092 0x24005808d01ea 0x3c2004c0050006) (w 0x2400180410eae 0x2c07c80108017 0x25c00281c507a6 0x82005c0090006)) (q (w 0x4006800b035e 0x68c00480050372 0x12005c009000a 0x5a006c0090372) (w 0xc0d784c9007a 0x460058009000a 0x75c02084ed1551 0x141e9811701f2))) (q (q (w 0x317c0e2800b0002 0x240068339000e 0x30a008c0110006 0x15a40ba84a50932) (w 0x25143468881178a 0xc7c00181af0992 0xe00880050012 0x38a436e89b91921)) (q (w 0x2c0008aa91c56 0x317c00480d70022 0xc0068339000e 0x6f400480050346) (w 0xeac001c0050012 0x260078002800b 0xa005c3a90005 0x54001400d874a))))) (q (q (q (w 0x4600c8002801f 0x8e2009c3a70005 0x5600182d101b2 0x21d45de80851139) (w 0x544258001018e 0xc3f3888d0896 0x33da000c00b000a 0x2400884ab06de)) (q (w 0xb44006800b0006 0xc30083a2801b 0x4006884b018e 0x1c00580050006) (w 0x302420288948003 0x160018cf7095a 0x223400186030745 0x40e58889000a))) (q (q (w 0x394009800b0006 0x3c00880090002 0x360c0288374800b 0x72c0d0819b0f52) (w 0x3c0058003111a 0x400980110012 0x24007800518aa 0x315400081a90022)) (w 0x3c0088009000a 0x44004800101ca 0x7001e 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h56 h59 h80 h95 h107 h115 h119 h125
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u120 := (R u56 Z2859 56)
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
  have u117 := (R u127 (R u119 (R u115 Z2843 115) 119) 127)
  have u87 := (R u127 (R u119 (R u115 Z2850 115) 119) 127)
  have good : Claims4 f s2575397 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3985,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u115 Z953 115),(R u39 Z1854 39),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z277,Z4076,Z277,Z277⟩,(R u56 Z1201 56),(R u34 Z2125 34),Z3456⟩,⟨(R u107 Z554 107),Z1412,Z2342,Z3697⟩,⟨(R u80 Z713 80),Z1546,(R u115 Z2681 115),Z3901⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4012,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1011 82),(R u34 Z1924 34),Z3117⟩,⟨⟨Z328,Z4102,Z328,Z328⟩,Z1271,(R u107 Z2205 107),Z3505⟩,⟨Z615,Z1440,Z2368,Z3763⟩,⟨(R u80 Z808 80),(R u34 (R u1 Z1668 1) 34),(R u56 Z2768 56),Z3923⟩⟩,⟨⟨⟨Z146,(R Z4032 u87 87),Z146,Z146⟩,(R u18 Z1083 18),(R u39 Z2013 39),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4147,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1319 82),(R u107 Z2255 107),Z3591⟩,⟨Z638,(R (R Z1499 u95 95) u125 125),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3823⟩,⟨(R u80 Z824 80),(R u98 Z1736 98),Z2921,Z3944⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4052,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1132,(R (R Z2062 u103 103) u120 120),Z3339⟩,⟨(R Z509 u66 66),Z1370,(R (R Z2302 u47 47) u61 61),Z3635⟩,⟨Z660,Z1525,(R u98 (R u82 Z2586 82) 98),Z3860⟩,⟨(R u82 Z901 82),(R u34 Z1810 34),Z2971,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3989,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z971 18),(R u39 Z1868 39),Z3071⟩,⟨⟨(R Z295 u66 66),Z4084,(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R Z1230 u87 87) u120 120),(R u34 Z2137 34),Z3463⟩,⟨(R u107 Z558 107),Z1423,Z2348,Z3726⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1606,Z2706,Z3905⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4016,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1027,(R u98 Z1938 98),(R Z3121 u123 123)⟩,⟨⟨(R (R Z351 u87 87) u103 103),(R Z4128 u117 117),(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,Z1280,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3524⟩,⟨Z621,Z1447,Z2374,Z3774⟩,⟨(R u80 Z812 80),(R u98 (R u65 Z1694 65) 98),(R (R Z2801 u117 117) u120 120),Z3927⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4036,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u18 Z1095 18),(R u39 Z2018 39),(R Z3228 u125 125)⟩,⟨⟨(R u65 Z440 65),Z4151,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1329 82),(R u107 Z2259 107),Z3602⟩,⟨Z646,Z1503,(R u80 Z2474 80),Z3830⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1742 98),(R Z2937 u61 61),Z3948⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4058,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1155 u31 31) u55 55),(R Z2088 u43 43),Z3392⟩,⟨Z513,(R (R Z1390 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3642⟩,⟨Z666,Z1530,(R u119 (R u115 Z2626 115) 119),Z3873⟩,⟨(R u82 Z907 82),(R u34 Z1814 34),Z2989,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3998,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z983 18),(R (R Z1901 u103 103) u117 117),(R u59 Z3079 59)⟩,⟨⟨(R u39 Z309 39),Z4090,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1235,(R u98 Z2152 98),Z3488⟩,⟨Z575,Z1427,Z2358,Z3739⟩,⟨(R u80 Z751 80),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2721 u55 55) u61 61),Z3915⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4020 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1044,(R u98 Z1949 98),Z3197⟩,⟨⟨(R Z378 u16 16),Z4133,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u18 Z1290 18),Z2240,Z3542⟩,⟨Z627,(R (R Z1471 u31 31) u61 61),Z2378,Z3800⟩,⟨(R u80 Z816 80),(R u34 Z1716 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3933⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4042,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1109 82),(R u56 Z2025 56),Z3319⟩,⟨⟨(R u65 Z449 65),(R Z4161 u117 117),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1341,Z2268,Z3615⟩,⟨Z651,Z1509,(R Z2512 u51 51),Z3847⟩,⟨(R u82 (R u65 Z859 65) 82),(R u115 (R u107 Z1780 107) 115),Z2958,(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4064,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1187,Z2096,Z3417⟩,⟨(R Z536 u43 43),Z1394,Z2330,Z3651⟩,⟨Z679,Z1535,(R u119 (R u115 Z2633 115) 119),Z3878⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),Z2997,(R Z3976 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4004,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z998 82),(R u34 Z1911 34),Z3091⟩,⟨⟨Z317,Z4098,Z317,Z317⟩,Z1259,(R u98 Z2160 98),Z3495⟩,⟨(R u80 Z597 80),Z1433,Z2363,Z3758⟩,⟨(R u80 Z804 80),(R (R Z1654 u95 95) u128 128),Z2753,Z3919⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4026 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1075 u87 87) u117 117),(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4139,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1303 18),(R u107 Z2250 107),Z3561⟩,⟨Z632,Z1490,Z2435,Z3808⟩,⟨(R u80 Z820 80),(R u98 Z1730 98),Z2912,Z3939⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4048,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1119 82),Z2055,Z3327⟩,⟨Z459,(R u59 Z1356 59),Z2285,Z3619⟩,⟨Z656,Z1514,(R u34 (R u18 Z2560 18) 34),Z3854⟩,⟨(R u18 Z887 18),(R u34 Z1800 34),(R Z2962 u123 123),Z3961⟩⟩,⟨⟨⟨Z262,Z4070,Z262,Z262⟩,(R u56 Z1192 56),Z2109,Z3437⟩,⟨(R u107 Z547 107),Z1404,Z2336,Z3682⟩,⟨(R Z695 u16 16),Z1540,Z2647,Z3896⟩,⟨Z934,(R u98 Z1839 98),Z3013,(R Z3981 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3986,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u115 Z963 115),(R u39 Z1855 39),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z281,Z4077,Z281,Z281⟩,(R u56 Z1202 56),(R u34 Z2126 34),Z3458⟩,⟨Z555,Z1413,Z2343,Z3703⟩,⟨Z722,Z1547,(R u115 Z2682 115),Z3902⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4013,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1021,(R u98 Z1932 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z331,Z4124,Z331,Z331⟩,Z1273,(R u107 Z2211 107),Z3506⟩,⟨Z618,Z1441,Z2369,Z3764⟩,⟨(R u80 Z809 80),(R u34 (R u1 Z1669 1) 34),Z2778,Z3924⟩⟩,⟨⟨⟨Z158,(R Z4033 u87 87),Z158,Z158⟩,(R u18 Z1087 18),(R u56 (R u39 Z2014 39) 56),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4148,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1322 82),(R u107 Z2256 107),Z3594⟩,⟨Z639,Z1500,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3826⟩,⟨(R u80 Z825 80),(R u98 Z1737 98),Z2922,Z3945⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4055,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1151 u31 31) u55 55),Z2064,Z3341⟩,⟨(R Z510 u66 66),Z1375,Z2307,Z3637⟩,⟨Z663,Z1527,(R u98 (R u82 Z2587 82) 98),Z3861⟩,⟨(R u82 Z902 82),(R u34 Z1811 34),Z2972,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3991,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z972 18),Z1877,(R u59 Z3073 59)⟩,⟨⟨Z300,Z4085,Z300,Z300⟩,(R (R Z1231 u87 87) u120 120),(R u98 Z2145 98),Z3464⟩,⟨Z559,Z1424,Z2354,Z3733⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R Z1628 u31 31) u64 64),Z2707,Z3908⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4017 u87 87),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1038,(R u98 Z1942 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4130,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,Z1282,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3536⟩,⟨Z622,Z1455,Z2375,Z3793⟩,⟨(R u80 Z813 80),(R u98 (R u65 Z1695 65) 98),(R (R Z2802 u117 117) u120 120),Z3930⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4037,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1103 82),(R u56 (R u39 Z2019 39) 56),(R Z3229 u128 128)⟩,⟨⟨(R u65 Z443 65),Z4152,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1331 82),Z2261,Z3604⟩,⟨Z647,Z1504,(R u80 Z2479 80),Z3831⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R Z1745 u66 66) 98),Z2946,Z3951⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4060 u117 117),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1182,(R u107 Z2091 107),Z3395⟩,⟨Z517,(R Z1391 u123 123),(R (R Z2326 u111 111) u125 125),Z3644⟩,⟨Z669,Z1532,(R u119 (R u115 Z2627 115) 119),Z3874⟩,⟨(R u82 Z909 82),(R u34 Z1815 34),Z2992,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3999,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z984 18),(R (R Z1904 u103 103) u117 117),(R u59 Z3080 59)⟩,⟨⟨(R u39 Z310 39),(R Z4093 u117 117),(R u39 Z310 39),(R u39 Z310 39)⟩,Z1236,(R u98 Z2154 98),Z3489⟩,⟨(R Z587 u16 16),Z1428,Z2359,Z3741⟩,⟨(R u80 Z752 80),(R (R Z1632 u16 16) u64 64),(R (R Z2722 u55 55) u61 61),Z3916⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4021 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1048,(R u98 Z1950 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z379 u16 16),Z4134,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u18 Z1293 18),Z2241,Z3543⟩,⟨Z628,(R (R Z1473 u31 31) u61 61),Z2379,Z3801⟩,⟨(R u80 Z817 80),(R u34 Z1719 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4043,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1113 82),(R u56 Z2028 56),Z3321⟩,⟨⟨(R u65 Z450 65),Z4165,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u59 Z1345 59),Z2269,Z3616⟩,⟨Z652,Z1510,(R Z2539 u117 117),Z3849⟩,⟨(R u82 (R u65 Z862 65) 82),(R u107 Z1781 107),(R (R Z2959 u123 123) u125 125),Z3958⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4065,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u56 Z1189 56),(R u107 Z2102 107),Z3424⟩,⟨(R u107 Z542 107),Z1399,Z2331,Z3661⟩,⟨Z680,Z1536,(R u115 Z2636 115),Z3879⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1829 98),Z2998,Z3978⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4007 u117 117),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1007 82),(R u34 Z1916 34),(R Z3097 u64 64)⟩,⟨⟨(R u39 Z318 39),Z4099,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1262,(R u98 Z2163 98),Z3496⟩,⟨(R u80 Z598 80),Z1436,Z2364,Z3759⟩,⟨(R u80 Z805 80),Z1659,(R u56 Z2755 56),Z3920⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4027 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3220⟩,⟨⟨(R u1 Z415 1),Z4140,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1306 18),(R u107 Z2252 107),Z3568⟩,⟨Z633,(R (R Z1495 u95 95) u125 125),Z2446,Z3809⟩,⟨(R u80 Z821 80),(R u98 Z1731 98),(R u59 Z2914 59),Z3940⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4049,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1120 82),(R (R Z2058 u103 103) u120 120),Z3328⟩,⟨Z460,(R u59 Z1357 59),(R (R Z2297 u47 47) u61 61),Z3620⟩,⟨Z657,Z1515,(R u34 (R u18 Z2561 18) 34),Z3855⟩,⟨(R u18 Z890 18),(R u34 Z1801 34),(R (R Z2964 u123 123) u125 125),Z3962⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4071,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u56 Z1197 56),Z2115,Z3439⟩,⟨(R u107 Z548 107),Z1406,Z2338,Z3684⟩,⟨(R u80 Z700 80),Z1541,(R u56 Z2664 56),Z3897⟩,⟨(R Z941 u51 51),(R u98 Z1840 98),Z3015,(R Z3982 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3987,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z964 u87 87),(R u39 Z1866 39),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z293,Z4078,Z293,Z293⟩,Z1222,(R u34 Z2128 34),Z3460⟩,⟨(R u107 Z556 107),Z1418,Z2344,Z3704⟩,⟨Z724,Z1551,(R u115 Z2683 115),Z3903⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4014,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1023,(R u98 Z1936 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z4125,(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,Z1274,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3517⟩,⟨Z619,Z1444,Z2370,Z3767⟩,⟨(R u80 Z810 80),(R u98 (R u65 Z1689 65) 98),Z2799,Z3925⟩⟩,⟨⟨⟨Z159,Z4034,Z159,Z159⟩,(R u18 Z1089 18),(R u39 Z2016 39),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4149,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1323 82),(R u107 Z2257 107),Z3595⟩,⟨Z643,Z1501,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3827⟩,⟨(R u80 Z826 80),(R u98 Z1739 98),(R u59 Z2926 59),Z3946⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4056,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1153 u31 31) u55 55),Z2070,Z3373⟩,⟨(R Z511 u66 66),Z1381,Z2309,Z3639⟩,⟨Z664,Z1528,(R u119 (R u115 Z2621 115) 119),Z3866⟩,⟨(R u82 Z903 82),(R u34 Z1812 34),Z2978,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3992,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z974 18),Z1887,(R u59 Z3074 59)⟩,⟨⟨(R u39 Z307 39),Z4086,(R u39 Z307 39),(R u39 Z307 39)⟩,(R (R Z1232 u87 87) u120 120),(R u98 Z2148 98),Z3465⟩,⟨Z565,Z1425,Z2356,Z3735⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2710,Z3909⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4018 u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1039,(R u98 Z1943 98),Z3177⟩,⟨⟨Z353,Z4131,Z353,Z353⟩,Z1285,Z2223,Z3538⟩,⟨Z624,(R (R Z1469 u31 31) u61 61),Z2376,Z3794⟩,⟨(R u80 Z814 80),(R u34 Z1714 34),(R u56 Z2871 56),Z3931⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4040,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1107 82),(R u39 Z2020 39),Z3317⟩,⟨⟨(R u65 Z446 65),(R Z4159 u117 117),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1332 82),Z2265,Z3613⟩,⟨Z648,Z1506,(R (R Z2482 u111 111) u128 128),Z3832⟩,⟨(R u18 (R u1 Z838 1) 18),Z1746,Z2947,Z3952⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4062,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1184,(R u107 Z2093 107),Z3397⟩,⟨Z518,(R (R Z1392 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3647⟩,⟨Z670,Z1533,(R u115 Z2630 115),Z3875⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),Z2994,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4000,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z985 18),Z1905,(R u59 Z3081 59)⟩,⟨⟨Z314,(R Z4094 u117 117),Z314,Z314⟩,Z1242,(R u98 Z2157 98),Z3491⟩,⟨(R Z588 u16 16),Z1429,Z2361,Z3745⟩,⟨(R u80 Z755 80),(R u80 Z1644 80),(R (R Z2724 u55 55) u61 61),Z3917⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4024 u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1057,Z1955,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z402,(R Z4136 u117 117),Z402,Z402⟩,(R u18 Z1297 18),Z2242,Z3553⟩,⟨Z630,Z1478,Z2380,Z3803⟩,⟨(R u80 Z818 80),(R u34 Z1720 34),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3937⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4045 u117 117),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1114 82),(R u56 Z2031 56),Z3323⟩,⟨⟨(R u65 Z452 65),Z4166,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u59 Z1350 59),Z2275,Z3617⟩,⟨Z653,Z1512,(R u34 (R u18 Z2551 18) 34),Z3850⟩,⟨(R u82 (R u65 Z864 65) 82),(R u115 (R u107 Z1792 107) 115),(R (R Z2960 u123 123) u125 125),Z3959⟩⟩,⟨⟨⟨Z244,Z4066,Z244,Z244⟩,Z1190,(R u107 Z2103 107),Z3432⟩,⟨Z544,Z1400,Z2332,Z3663⟩,⟨Z691,Z1538,(R u119 (R u115 Z2639 115) 119),Z3881⟩,⟨Z917,(R u98 Z1836 98),Z3003,Z3979⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4008 u117 117),Z88,Z88⟩,(R u82 Z1009 82),(R u34 Z1918 34),Z3111⟩,⟨⟨(R u39 Z319 39),Z4100,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1265,(R u107 Z2198 107),Z3498⟩,⟨(R u80 Z604 80),Z1438,Z2365,Z3761⟩,⟨(R u80 Z806 80),(R u34 (R u1 Z1663 1) 34),(R u56 Z2756 56),Z3921⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4029 u87 87) u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1077 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3221⟩,⟨⟨(R u1 Z417 1),(R Z4143 u117 117),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1311,(R u107 Z2253 107),Z3582⟩,⟨Z634,(R (R Z1496 u95 95) u125 125),(R (R Z2456 u47 47) u64 64),Z3810⟩,⟨(R u80 Z822 80),(R u98 Z1732 98),(R u59 Z2915 59),Z3942⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4050,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1121 82),(R (R Z2060 u103 103) u120 120),Z3335⟩,⟨Z472,(R u59 Z1361 59),(R (R Z2299 u47 47) u61 61),Z3632⟩,⟨Z658,Z1516,(R u98 (R u82 Z2577 82) 98),Z3856⟩,⟨(R u18 Z891 18),(R u34 Z1802 34),Z2965,(R Z3963 u87 87)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4072,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u56 Z1198 56),(R u34 Z2119 34),Z3445⟩,⟨Z550,Z1407,Z2339,Z3686⟩,⟨(R u80 Z701 80),Z1542,(R u56 Z2665 56),Z3899⟩,⟨Z951,Z1850,Z3016,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3988,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z970,(R u39 Z1867 39),(R u59 (R (R Z3042 u43 43) u51 51) 59)⟩,⟨⟨(R Z294 u66 66),Z4083,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1225,(R u34 Z2135 34),Z3462⟩,⟨(R u107 Z557 107),Z1421,Z2345,Z3706⟩,⟨(R (R Z746 u16 16) u47 47),Z1552,(R Z2699 u120 120),Z3904⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4015,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1025,(R u98 Z1937 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z4126,(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,Z1277,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3521⟩,⟨Z620,Z1446,Z2371,Z3773⟩,⟨(R u80 Z811 80),(R u98 (R u65 Z1692 65) 98),(R (R Z2800 u117 117) u120 120),Z3926⟩⟩,⟨⟨⟨Z186,Z4035,Z186,Z186⟩,(R u18 Z1094 18),(R u56 (R u39 Z2017 39) 56),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4150,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1325 82),(R u107 Z2258 107),Z3596⟩,⟨Z645,Z1502,(R (R Z2461 u16 16) u64 64),Z3829⟩,⟨(R u80 Z829 80),(R u98 Z1740 98),(R u59 Z2927 59),Z3947⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4057,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1154 u31 31) u55 55),Z2083,Z3375⟩,⟨Z512,(R (R Z1389 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3641⟩,⟨Z665,Z1529,(R u115 Z2623 115),Z3868⟩,⟨(R u82 Z906 82),(R u34 Z1813 34),Z2984,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3997,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z981 18),(R (R Z1899 u103 103) u117 117),(R u59 Z3075 59)⟩,⟨⟨Z308,Z4088,Z308,Z308⟩,(R (R Z1233 u87 87) u120 120),(R u98 Z2151 98),Z3467⟩,⟨Z574,Z1426,Z2357,Z3738⟩,⟨(R (R Z750 u31 31) u47 47),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2719,(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4019 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1043,(R u98 Z1948 98),Z3195⟩,⟨⟨(R Z377 u16 16),Z4132,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1286,Z2236,Z3540⟩,⟨Z625,(R (R Z1470 u31 31) u61 61),Z2377,Z3799⟩,⟨(R u80 Z815 80),(R u34 Z1715 34),(R u56 Z2875 56),Z3932⟩⟩,⟨⟨⟨Z194,Z4041,Z194,Z194⟩,(R u82 Z1108 82),(R u56 (R u39 Z2021 39) 56),Z3318⟩,⟨⟨(R u65 Z447 65),(R Z4160 u117 117),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1337,Z2266,Z3614⟩,⟨Z650,Z1507,Z2488,Z3841⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1770 u43 43) u51 51),Z2948,Z3954⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4063,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u56 Z1186 56),(R u107 Z2094 107),Z3399⟩,⟨Z529,(R (R Z1393 u95 95) u123 123),Z2329,Z3649⟩,⟨Z671,Z1534,(R u119 (R u115 Z2632 115) 119),Z3877⟩,⟨(R u82 Z912 82),(R u98 Z1827 98),Z2995,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4002,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z997 82),(R u34 Z1910 34),Z3085⟩,⟨⟨(R u39 Z315 39),Z4097,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1254,(R u98 Z2158 98),Z3493⟩,⟨(R Z590 u16 16),Z1430,Z2362,Z3756⟩,⟨(R (R Z776 u95 95) u111 111),(R u80 Z1649 80),(R (R Z2726 u55 55) u61 61),Z3918⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4025 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1072 u87 87) u117 117),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4138,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1299 18),(R Z2247 u43 43),Z3560⟩,⟨Z631,Z1479,Z2381,Z3806⟩,⟨(R u80 Z819 80),(R u34 (R Z1729 u2 2) 34),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3938⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4047,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1115 82),Z2052,Z3325⟩,⟨⟨Z455,Z4167,Z455,Z455⟩,(R u59 Z1351 59),Z2276,Z3618⟩,⟨Z654,Z1513,(R u34 (R u18 Z2557 18) 34),Z3852⟩,⟨(R u82 (R u65 Z866 65) 82),Z1799,(R (R Z2961 u123 123) u125 125),Z3960⟩⟩,⟨⟨⟨Z247,Z4069,Z247,Z247⟩,(R u56 Z1191 56),(R u107 Z2106 107),Z3434⟩,⟨(R u107 Z545 107),Z1401,Z2333,Z3680⟩,⟨(R Z694 u16 16),Z1539,(R (R u115 Z2644 115) u123 123),Z3895⟩,⟨Z922,(R u98 Z1837 98),Z3004,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4011,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1010 82),(R u34 Z1922 34),Z3113⟩,⟨⟨(R u39 Z320 39),Z4101,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1268,(R u107 Z2200 107),Z3500⟩,⟨(R u80 Z610 80),Z1439,Z2367,Z3762⟩,⟨(R u80 Z807 80),(R u34 (R u1 Z1666 1) 34),(R u56 Z2757 56),(R Z3922 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4031 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1081 18),Z2011,Z3222⟩,⟨⟨(R u1 Z420 1),(R Z4144 u117 117),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1316 82),(R u107 Z2254 107),Z3589⟩,⟨Z637,(R (R Z1497 u95 95) u125 125),(R (R Z2457 u16 16) u47 47),Z3813⟩,⟨(R u80 Z823 80),(R u98 Z1735 98),(R u59 Z2916 59),(R Z3943 u87 87)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4051,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1126,(R (R Z2061 u103 103) u120 120),Z3337⟩,⟨(R Z484 u2 2),Z1369,(R (R Z2300 u47 47) u61 61),Z3633⟩,⟨Z659,Z1519,(R u98 (R u82 Z2583 82) 98),Z3857⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1803 34),Z2966,Z3964⟩⟩,⟨⟨⟨Z276,(R Z4074 u117 117),Z276,Z276⟩,(R u56 Z1200 56),(R u34 Z2122 34),Z3452⟩,⟨(R u107 Z551 107),Z1411,Z2341,Z3688⟩,⟨(R u80 Z709 80),Z1545,(R Z2671 u51 51),(R Z3900 u87 87)⟩,⟨(R u115 Z952 115),Z1852,Z3017,Z3984⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
