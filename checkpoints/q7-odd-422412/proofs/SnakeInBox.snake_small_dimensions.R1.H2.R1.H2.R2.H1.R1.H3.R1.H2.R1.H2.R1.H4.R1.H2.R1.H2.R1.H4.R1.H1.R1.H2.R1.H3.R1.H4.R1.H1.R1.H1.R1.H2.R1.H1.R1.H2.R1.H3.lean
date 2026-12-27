import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2570493 : Store4 := (node (node (node (node (node (lf 286731) (lf 1548467) (lf 1859683) (lf 14630977560)) (node (lf 14027202701) (lf 1441187618913452064) (lf 1657386792259289136) (lf 105565330604086)) (node (lf 7969822190145161576596) (lf 7315628109) (lf 3482023) (lf 1917029)) (node (lf 100617059360903) (lf 122609976631447) (lf 3457359) (lf 100617059360903))) (node (node (lf 13355786375) (lf 101717107957911) (lf 1612345848116297766) (lf 10469769244)) (node (lf 5570224147) (lf 811075) (lf 1099011914909499570) (lf 12885688384)) (node (lf 1286173) (lf 1504245711217672206) (lf 3490079) (lf 1286173)) (node (lf 25841543503883) (lf 66526963769429) (lf 3514795) (lf 25841543503883))) (node (node (lf 5033287691) (lf 66524816023577) (lf 108807456308923179341512744) (lf 827422)) (node (lf 30238247673875) (lf 126458200129735) (lf 141303956283577) (lf 16643981379)) (node (lf 1288047087694594070) (lf 133605361377491) (lf 3506479) (lf 1288047087694594070)) (node (lf 1360113478899417126) (lf 122610379350171) (lf 3309933) (lf 1360113478899417126))) (node (node (lf 25840603750411) (lf 12617924762) (lf 129758144315562) (lf 16107044899)) (node (lf 118209782161559) (lf 14564270217) (lf 7315628093) (lf 16242098262)) (node (lf 12953329821) (lf 16443416787) (lf 3506497) (lf 12953329821)) (node (lf 132504104607919) (lf 53332555702301) (lf 3539321) (lf 132504104607919)))) (node (node (node (lf 1138823) (lf 1515669) (lf 15705358563) (lf 131951596797976)) (node (lf 792721504878035080) (lf 141300197728433) (lf 141303419347121) (lf 14631223350)) (node (lf 1269787) (lf 13758980237) (lf 3293455) (lf 15705358438)) (node (lf 100067236438150) (lf 999917878962176150) (lf 3277139) (lf 100067236438150))) (node (node (lf 11208417415) (lf 101167352135830) (lf 128108608643239) (lf 131951865233436)) (node (lf 14161191059) (lf 1745097) (lf 1675405039932047444) (lf 131954281152576)) (node (lf 85837127663781805736280084) (lf 53331750412361) (lf 3227941) (lf 85837127663781805736280084)) (node (lf 129204361715851) (lf 66526963769369) (lf 3309923) (lf 129204361715851))) (node (node (lf 9597722763) (lf 106115288719513) (lf 132506789404873) (lf 1982494)) (node (lf 47832447000599) (lf 5436416071) (lf 1153058410180968632) (lf 827470)) (node (lf 1318945) (lf 981902380739747986) (lf 3309875) (lf 1318945)) (node (lf 96768768688294) (lf 122610245066907) (lf 3441009) (lf 96768768688294))) (node (node (lf 43432789794823) (lf 1548349) (lf 7584194605) (lf 105564793733166)) (node (lf 963853893275631750) (lf 1486229663507824650) (lf 17249018097) (lf 15436824678)) (node (lf 417827) (lf 16443416725) (lf 3195205) (lf 417827)) (node (lf 1466419) (lf 121510666338508) (lf 3391869) (lf 1466419)))) (node (node (node (lf 1105927) (lf 2007189) (lf 860261) (lf 10469269532)) (node (lf 936845490254889096) (lf 869298094524989600) (lf 1153054011597390000) (lf 15704965174)) (node (lf 10537361555) (lf 15906611405) (lf 3244315) (lf 16108044400)) (node (lf 3288670247) (lf 1777753) (lf 3424599) (lf 3288670247))) (node (node (lf 10268778631) (lf 35737953558569) (lf 127558852591782) (lf 11677319198)) (node (lf 12013756563) (lf 47834058006599) (lf 2039929) (lf 14362001475)) (node (lf 121508719763613) (lf 16174948557) (lf 3162407) (lf 121508719763613)) (node (lf 4094009387) (lf 119311441666201) (lf 3457383) (lf 4094009387))) (node (node (lf 13624270987) (lf 16711688377) (lf 136355080093896) (lf 12885426211)) (node (lf 30238650327047) (lf 7047159881) (lf 958573) (lf 1982542)) (node (lf 35736342749209) (lf 5973385299) (lf 3473719) (lf 35736342749209)) (node (lf 1450033) (lf 999920078253867162) (lf 3539313) (lf 1450033))) (node (node (lf 11745222795) (lf 1581245) (lf 15906717900) (lf 14631157806)) (node (lf 1253401) (lf 119860459298954) (lf 3162371) (lf 16644784248)) (node (lf 1368103) (lf 1540279456911474758) (lf 3342661) (lf 1368103)) (node (lf 1466515) (lf 14967070935) (lf 85772107743256) (lf 1466515)))) (node (node (node (lf 2617434119) (lf 1396146674501828646) (lf 57731273482311) (lf 10469531676)) (node (lf 1812111379) (lf 1153027619828400288) (lf 133605898215603) (lf 12885450816)) (node (lf 14698127515) (lf 44535523106831) (lf 3359007) (lf 136355548954736)) (node (lf 3288670217) (lf 66526963769431) (lf 3318163) (lf 3288670217))) (node (node (lf 1138699) (lf 66524279136297) (lf 62129454243913) (lf 639006)) (node (lf 10537345173) (lf 127008023060679) (lf 1693419988130267224) (lf 15435874371)) (node (lf 8117288054694580748428) (lf 1522262859110170642) (lf 3359023) (lf 8117288054694580748428)) (node (lf 7315267629) (lf 1117012018962530504) (lf 3211625) (lf 7315267629))) (node (node (lf 10537246859) (lf 12684976283) (lf 130307900137643) (lf 1785891)) (node (lf 100615582834835) (lf 13490512009) (lf 892989) (lf 14362124374)) (node (lf 53330676293661) (lf 7852499029) (lf 3375425) (lf 53330676293661)) (node (lf 62125695688745) (lf 1810525) (lf 3375481) (lf 62125695688745))) (node (node (lf 11879440525) (lf 1581121) (lf 62129722499121) (lf 15704899630)) (node (lf 119307280507017) (lf 5436448843) (lf 3293443) (lf 16107044960)) (node (lf 56628540203047) (lf 122610110882003) (lf 3244363) (lf 56628540203047)) (node (lf 16308953267) (lf 1585320401323098192) (lf 105563317338136) (lf 16308953267))))) (node (node (node (node (lf 548875) (lf 1466517) (lf 13060754226330580041762) (lf 10201333784)) (node (lf 11879587977) (lf 1441187618913386528) (lf 13577312604388730732592) (lf 12214362166)) (node (lf 7969822186296669536392) (lf 14027432139) (lf 3514795) (lf 16107044965)) (node (lf 127005875364007) (lf 118211661586583) (lf 3490127) (lf 127005875364007))) (node (node (lf 10134610055) (lf 101717107859607) (lf 1612345848116068390) (lf 10469810204)) (node (lf 3422773267) (lf 696397) (lf 133605831098546) (lf 12885729344)) (node (lf 51129237069845) (lf 1712209) (lf 3522847) (lf 51129237069845)) (node (lf 1342096881098178570) (lf 53332287332377) (lf 3539297) (lf 1342096881098178570))) (node (node (lf 2885902347) (lf 12953526455) (lf 108807751456828358694338600) (lf 15435874334)) (node (lf 30238650343447) (lf 117661167575174) (lf 141303956185273) (lf 14362001486)) (node (lf 1288047087694594062) (lf 120410953375891) (lf 3522863) (lf 1288047087694594062)) (node (lf 1360113478899417102) (lf 121510733439179) (lf 3285391) (lf 1360113478899417102))) (node (node (lf 43432789794827) (lf 12617859226) (lf 129207784521898) (lf 1982499)) (node (lf 118209782145171) (lf 15638012041) (lf 1711431637323710524) (lf 136353804124246)) (node (lf 12953329817) (lf 14832836821) (lf 3522881) (lf 12953329817)) (node (lf 16174686383) (lf 6510321693) (lf 3187075) (lf 16174686383)))) (node (node (node (lf 1204359) (lf 2007225) (lf 16242229475) (lf 16241590296)) (node (lf 936836692953890952) (lf 106115288670369) (lf 1153054011597586640) (lf 12214599734)) (node (lf 17044376608787) (lf 14832771277) (lf 3424537) (lf 131956831289446)) (node (lf 126456052433063) (lf 972895731106496662) (lf 3293523) (lf 126456052433063))) (node (node (lf 13355901063) (lf 101167352037526) (lf 128108608413863) (lf 16241623068)) (node (lf 10403111059) (lf 1745101) (lf 136905641320661) (lf 16241918016)) (node (lf 85837127663781805736280076) (lf 62128917192783) (lf 3260709) (lf 85837127663781805736280076)) (node (lf 15771984011) (lf 136903762043093) (lf 3342691) (lf 15771984011))) (node (node (lf 11476770955) (lf 136902151184567) (lf 136904835915977) (lf 16643981342)) (node (lf 30238650327059) (lf 5973286983) (lf 1153058410180837560) (lf 15435874382)) (node (lf 18144022470681) (lf 1089988771796639890) (lf 3326259) (lf 18144022470681)) (node (lf 96768768688270) (lf 122610245001371) (lf 3457393) (lf 96768768688270))) (node (node (lf 43433863536647) (lf 35738221912093) (lf 13429734148748914294828) (lf 11677491246)) (node (lf 963870386017198226) (lf 129207314784459) (lf 17249018049) (lf 1917146)) (node (lf 811043) (lf 9003002018649834406036) (lf 3227973) (lf 811043)) (node (lf 168228701880338) (lf 121510666338460) (lf 3416479) (lf 168228701880338)))) (node (node (node (lf 1006706695) (lf 1499191) (lf 893029) (lf 95667980976156)) (node (lf 936845490254872712) (lf 1153027620096901296) (lf 1153054011328954544) (lf 131953610063926)) (node (lf 120407060603027) (lf 14832738445) (lf 3326235) (lf 1982698)) (node (lf 3825541159) (lf 53332287348821) (lf 3473751) (lf 3825541159))) (node (node (lf 13490004103) (lf 35737953558553) (lf 127008761233574) (lf 12214255646)) (node (lf 14161240211) (lf 56630151028807) (lf 66528306077753) (lf 1785923)) (node (lf 103914386137229) (lf 16174948553) (lf 3309863) (lf 103914386137229)) (node (lf 7315234859) (lf 136903762043033) (lf 3506535) (lf 7315234859))) (node (node (lf 11476885643) (lf 16711622809) (lf 136355549880520) (lf 548899)) (node (lf 47830836371463) (lf 14027399367) (lf 958557) (lf 16643981390)) (node (lf 53328528793625) (lf 7852433491) (lf 3506487) (lf 53328528793625)) (node (lf 35737416622125) (lf 999920078253801626) (lf 3309941) (lf 35737416622125))) (node (node (lf 11745222791) (lf 12953559197) (lf 16108069068) (lf 11677728814)) (node (lf 84628054252200188107210772) (lf 128656552321162) (lf 3187075) (lf 827488)) (node (lf 30239724216359) (lf 1540279456911474710) (lf 3211591) (lf 30239724216359)) (node (lf 1990835) (lf 14967062742) (lf 10200793112) (lf 1990835)))) (node (node (node (lf 9597689991) (lf 1396146674501828630) (lf 57731273482279) (lf 10469621788)) (node (lf 3422724115) (lf 581699) (lf 134156727894226) (lf 12885540928)) (node (lf 14698111123) (lf 1504246261309063238) (lf 3408159) (lf 16644980856)) (node (lf 7046832169) (lf 53332287348761) (lf 3375457) (lf 7046832169))) (node (node (lf 1006739467) (lf 66524279136281) (lf 62129454243881) (lf 14362001438)) (node (lf 117108525703317) (lf 118210990497927) (lf 1693419988130267192) (lf 1916995)) (node (lf 8117414157133615939732) (lf 120410953392339) (lf 3408175) (lf 8117414157133615939732)) (node (lf 7315365933) (lf 977398781112287384) (lf 3309929) (lf 7315365933))) (node (node (lf 13758603405) (lf 12013887643) (lf 129207851638955) (lf 786467)) (node (lf 118207768879251) (lf 14564335817) (lf 761917) (lf 126458199326806)) (node (lf 53330676293657) (lf 7852433429) (lf 3408193) (lf 53330676293657)) (node (lf 62126769446959) (lf 6510321749) (lf 3424633) (lf 62126769446959))) (node (node (lf 10805698697) (lf 35738222010417) (lf 1657386792527921232) (lf 131953073193006)) (node (lf 119307817394313) (lf 6241755211) (lf 3326211) (lf 1982560)) (node (lf 88858040197222780681601030) (lf 119311441748167) (lf 3342667) (lf 88858040197222780681601030)) (node (lf 133602945163411) (lf 1585320401323098144) (lf 10201096216) (lf 133602945163411))))) (node (node (node (node (lf 286739) (lf 2007219) (lf 1594329250314862626) (lf 126454038577176)) (node (lf 14027202697) (lf 1441187618644951072) (lf 141303419347177) (lf 12214452278)) (node (lf 7969822190145161576584) (lf 14832738507) (lf 3547567) (lf 1982565)) (node (lf 127005338427527) (lf 999917878962176198) (lf 3539279) (lf 127005338427527))) (node (node (lf 11208351879) (lf 100617327796375) (lf 1612345298024710182) (lf 126454307012636)) (node (lf 5570256915) (lf 11953940565911115726914) (lf 2007157) (lf 126456722931776)) (node (lf 51131384569883) (lf 53331750412365) (lf 3178789) (lf 51131384569883)) (node (lf 11745452171) (lf 66526963769417) (lf 3162467) (lf 11745452171))) (node (node (lf 5033385995) (lf 12416639129) (lf 108807751488355205353373736) (lf 1916958)) (node (lf 47830836387863) (lf 126457260597382) (lf 141303956054201) (lf 1785934)) (node (lf 1288047087694561294) (lf 133605092909203) (lf 3162419) (lf 1288047087694561294)) (node (lf 1360113478899384334) (lf 121510733373595) (lf 3375473) (lf 1360113478899384334))) (node (node (lf 43433863536651) (lf 103366039781530) (lf 1941613) (lf 16643981347)) (node (lf 118209782145159) (lf 8560262142083443769480) (lf 2105567) (lf 1785952)) (node (lf 319523) (lf 16443449557) (lf 3547567) (lf 319523)) (node (lf 16174817457) (lf 121510733455517) (lf 3219847) (lf 16174817457)))) (node (node (node (lf 1204363) (lf 1548437) (lf 16242262243) (lf 136349643374616)) (node (lf 936845489046913160) (lf 141300197695665) (lf 1153054011597586608) (lf 12214640694)) (node (lf 17044376608779) (lf 15906513101) (lf 3490073) (lf 16242229350)) (node (lf 126455515504774) (lf 999917878962077846) (lf 3342675) (lf 126455515504774))) (node (node (lf 13356032135) (lf 100617260679318) (lf 127558852821190) (lf 136349911810076)) (node (lf 12013723795) (lf 14228750536) (lf 16712114419) (lf 136352327729216)) (node (lf 121506840682651) (lf 62128917192781) (lf 3309861) (lf 121506840682651)) (node (lf 128654538793098) (lf 119311441764505) (lf 3359079) (lf 128654538793098))) (node (node (lf 10403045515) (lf 136901614297241) (lf 136905372803273) (lf 11677319203)) (node (lf 47830836371475) (lf 7047028807) (lf 1121530463204868280) (lf 1917006)) (node (lf 35736342749213) (lf 1089990970819895442) (lf 3359031) (lf 35736342749213)) (node (lf 96768768655502) (lf 120410684874907) (lf 3482023) (lf 96768768655502))) (node (node (lf 43433863667727) (lf 4362575917) (lf 132507057873101) (lf 11677581358)) (node (lf 963870386017198214) (lf 120410282221707) (lf 17248952513) (lf 16107913328)) (node (lf 827437) (lf 1761367) (lf 3260741) (lf 827437)) (node (lf 1499315) (lf 121510666272924) (lf 3506557) (lf 1499315)))) (node (node (node (lf 1543626759) (lf 31339772796951) (lf 958565) (lf 100066027552796)) (node (lf 1204243) (lf 1153027620096901280) (lf 134706483716307) (lf 16241836086)) (node (lf 10537361547) (lf 15906480269) (lf 3391773) (lf 16644915320)) (node (lf 7046766631) (lf 66526426882133) (lf 3490135) (lf 7046766631))) (node (node (lf 13490135177) (lf 66524816023607) (lf 1908841) (lf 12885426206)) (node (lf 14161436819) (lf 56630687948871) (lf 66528305946681) (lf 786499)) (node (lf 121508719730837) (lf 1728595) (lf 3162411) (lf 121508719730837)) (node (lf 4094042157) (lf 136903762026649) (lf 3539303) (lf 4094042157))) (node (node (lf 13624369291) (lf 136902151184537) (lf 130307900334283) (lf 639011)) (node (lf 47832447049751) (lf 14564270279) (lf 958525) (lf 14631485526)) (node (lf 53330676293663) (lf 5704933397) (lf 3522871) (lf 53330676293663)) (node (lf 62125695688749) (lf 990912328639266970) (lf 3342709) (lf 62125695688749))) (node (node (lf 95667109314694) (lf 1548445) (lf 1974385) (lf 11677769774)) (node (lf 84628054252200188107210760) (lf 128657491845258) (lf 3227907) (lf 15435874400)) (node (lf 56628003282983) (lf 1540279456911376406) (lf 3342663) (lf 56628003282983)) (node (lf 16308920467) (lf 53332555800657) (lf 95667712540696) (lf 16308920467)))) (node (node (node (lf 10134560903) (lf 1396146674501730326) (lf 57731273252903) (lf 117658213859356)) (node (lf 1812127763) (lf 614467) (lf 134156727894194) (lf 117660629778496)) (node (lf 14698111115) (lf 1504246261309063182) (lf 3440927) (lf 14698111115)) (node (lf 7046897705) (lf 66526426882121) (lf 3440993) (lf 7046897705))) (node (node (lf 1812062219) (lf 35737953443865) (lf 66527500755017) (lf 1785886)) (node (lf 1237015) (lf 127007083520135) (lf 1693419988130136120) (lf 16107044931)) (node (lf 8117414155484147122316) (lf 133605092925651) (lf 3440943) (lf 8117414155484147122316)) (node (lf 1433647) (lf 1117012018828214424) (lf 3342697) (lf 1433647))) (node (node (lf 112160656171146) (lf 103366039781530) (lf 129758144512202) (lf 15435874339)) (node (lf 100615582834823) (lf 15638077641) (lf 7852630109) (lf 15705227350)) (node (lf 10805813401) (lf 14564368595) (lf 3440961) (lf 10805813401)) (node (lf 62126769446957) (lf 53332555767837) (lf 3449251) (lf 62126769446957))) (node (node (lf 11879587983) (lf 35737953509409) (lf 1657386792527921200) (lf 16241770542)) (node (lf 6789122479188201341064) (lf 7315529805) (lf 3350935) (lf 16643981408)) (node (lf 88859811084653856798556166) (lf 119311441748119) (lf 3359055) (lf 88859811084653856798556166)) (node (lf 16308920467) (lf 1585320401323032608) (lf 10201186328) (lf 16308920467))))) (node (node (node (node (lf 9518817198302440800262) (lf 1548473) (lf 133606435250403) (lf 15704719384)) (node (lf 14027202721) (lf 141300197728441) (lf 132507057856689) (lf 117659958689846)) (node (lf 7969822190145161560200) (lf 15906480331) (lf 3383707) (lf 16643981413)) (node (lf 127005875298439) (lf 8191327264458147414166) (lf 3162451) (lf 127005875298439))) (node (node (lf 13355835527) (lf 101167352135846) (lf 128108608643271) (lf 15704752156)) (node (lf 5570453523) (lf 1679561) (lf 8121131093) (lf 15705047104)) (node (lf 51131384569877) (lf 62127843434573) (lf 3195173) (lf 51131384569877)) (node (lf 15772016811) (lf 53332287234073) (lf 3260771) (lf 15772016811))) (node (node (lf 5033517067) (lf 16711622839) (lf 136905372803303) (lf 16107044894)) (node (lf 30238247673863) (lf 1646665) (lf 1153058410180968664) (lf 786510)) (node (lf 1288046537603203086) (lf 133605361344659) (lf 3277107) (lf 1288046537603203086)) (node (lf 1360112928808026126) (lf 122610245066955) (lf 3408241) (lf 1360112928808026126))) (node (node (lf 25840603750407) (lf 11946770586) (lf 7584194637) (lf 100067235512366)) (node (lf 819738705199775878) (lf 1663051) (lf 2097374) (lf 1785957)) (node (lf 352291) (lf 16443482325) (lf 3178821) (lf 352291)) (node (lf 131954281685166) (lf 121510733389981) (lf 3375485) (lf 131954281685166)))) (node (node (node (lf 9799024774) (lf 2007229) (lf 827491) (lf 10469228572)) (node (lf 936845490254889100) (lf 141300197630113) (lf 1085497268139327664) (lf 126456051843126)) (node (lf 1270030489893355530) (lf 14027432077) (lf 3522841) (lf 136354877866086)) (node (lf 126456052375686) (lf 999917328870719638) (lf 3359063) (lf 126456052375686))) (node (node (lf 7305658333200028598407) (lf 1515577) (lf 127558852821158) (lf 286750)) (node (lf 14161207443) (lf 1630279) (lf 16443662549) (lf 639043)) (node (lf 103914386186381) (lf 62128917192777) (lf 3326245) (lf 103914386186381)) (node (lf 3288703019) (lf 136903762043081) (lf 3424615) (lf 3288703019))) (node (node (lf 11476787339) (lf 12953526425) (lf 131957033582792) (lf 12214255651)) (node (lf 47832446984211) (lf 7047094345) (lf 1153058409375531192) (lf 16107044942)) (node (lf 53328528793629) (lf 1744981) (lf 3424567) (lf 53328528793629)) (node (lf 96218677297294) (lf 999920078253867210) (lf 3506545) (lf 96218677297294))) (node (node (lf 9961448981879698046982) (lf 4362575901) (lf 16108069098) (lf 117659421818926)) (node (lf 963870385950048390) (lf 129207314768011) (lf 141303889133760) (lf 1982682)) (node (lf 1315106069726691362) (lf 48934106587159) (lf 3293509) (lf 1315106069726691362)) (node (lf 16308953267) (lf 121510263619740) (lf 3383707) (lf 16308953267)))) (node (node (node (lf 2617368583) (lf 31339772698647) (lf 1892455) (lf 105563585773596)) (node (lf 1543675923) (lf 1153027620096835744) (lf 134706483716275) (lf 136351656640566)) (node (lf 120407060603019) (lf 8707854109071898132620) (lf 3522845) (lf 16242311280)) (node (lf 3825606697) (lf 53332287348809) (lf 3539287) (lf 3825606697))) (node (node (lf 109961364447366) (lf 31339772715033) (lf 66528037642343) (lf 548894)) (node (lf 10268876947) (lf 98531217821732469624815622) (lf 66527500640313) (lf 827459)) (node (lf 6936696433977169445004) (lf 47834460741651) (lf 3326251) (lf 6936696433977169445004)) (node (lf 3288702989) (lf 136903761928345) (lf 3178857) (lf 3288702989))) (node (node (lf 13624500363) (lf 12685041835) (lf 130307900334251) (lf 14362001443)) (node (lf 47832446984199) (lf 15638012103) (lf 893021) (lf 14362083414)) (node (lf 53328528777241) (lf 6241853525) (lf 3350935) (lf 53328528777241)) (node (lf 35737416622121) (lf 999919527894007962) (lf 3252619) (lf 35737416622121))) (node (node (lf 10805698701) (lf 12953559197) (lf 62129722695729) (lf 126455514972206)) (node (lf 119307817394327) (lf 1679437) (lf 3285391) (lf 1917024)) (node (lf 30239724199943) (lf 1540278906820018198) (lf 3162443) (lf 30239724199943)) (node (lf 12282388627) (lf 53332287299617) (lf 100065759117336) (lf 12282388627)))) (node (node (node (lf 11208302727) (lf 1396146124410372118) (lf 1612345848116297798) (lf 14631010332)) (node (lf 3422740499) (lf 680003) (lf 134156727763122) (lf 14631305280)) (node (lf 981870491076804746) (lf 1504246261309030414) (lf 3473695) (lf 981870491076804746)) (node (lf 1400875) (lf 66526426882073) (lf 3490145) (lf 1400875))) (node (node (lf 2885804043) (lf 66524816023593) (lf 66527500754985) (lf 786462)) (node (lf 17044108140563) (lf 127008023044231) (lf 1693419987324829752) (lf 1982531)) (node (lf 8117414157133615890572) (lf 133605361361107) (lf 3457327) (lf 8117414157133615890572)) (node (lf 26941189316623) (lf 122610379350227) (lf 3244397) (lf 26941189316623))) (node (node (lf 1171471) (lf 12617924778) (lf 129758144512170) (lf 1916963)) (node (lf 118207768879239) (lf 15638143177) (lf 7852499005) (lf 131955757547606)) (node (lf 106113677893785) (lf 14832804051) (lf 3473729) (lf 106113677893785)) (node (lf 12953460911) (lf 6510321741) (lf 3506553) (lf 12953460911))) (node (node (lf 11879424137) (lf 1441187618913452080) (lf 1657386792527724592) (lf 136351119769646)) (node (lf 7969714099905612644488) (lf 5436448781) (lf 3449251) (lf 15435874405)) (node (lf 88859811120682653817520134) (lf 122609976631495) (lf 3440975) (lf 88859811120682653817520134)) (node (lf 1515699) (lf 1585320401054597152) (lf 117657945423896) (lf 1515699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xab238ec32b0635 0x17bc2d6471f85b6 0x1c8e2f785188e43 0x1c9e0a087258ab2) (w 0x16bc394c5dd0a79 0x1bd421b86fc8e57 0x1cbe2f785588e5b 0x1c6437c83a90c11)) (q (w 0x158e28285628e63 0x1cce2d785dd0a39 0x148414285030ac1 0x1cde08482608e6b) (w 0x157439cc5dd0bb5 0x172239ec4bb0e77 0xef239fc5db0bba 0x101c216474185b6))) (q (q (w 0x1d161d882ac8e87 0x16723a3c5ef0a71 0x176e2ed87498bba 0x1d3625e874b87fe) (w 0x166a3a7c4370971 0x1d4e0a287518e46 0x166a3aac5ef0bb1 0x1c842ec47578bde)) (q (w 0x10dc3a7841f0eb3 0x1d7628085b08eb7 0x1532397c72f0a71 0x17bc2e247558eaa) (w 0x3640fd82288ebf 0x1d8e28285228ec3 0x7023b2c1a7039d 0x67c131476782f2)))) (q (q (q (w 0x14e40a181c30212 0x8a228cc5070a32 0x604115476983f2 0x76c142476b81ba) (w 0x14fc2e6851e8edb 0x1dc606f838c8edf 0x3a3b9c1850861 0x178c2a2477583fa)) (q (w 0x1dde11a82188a8b 0x50a3afc75f0b59 0x9a439b47798ede 0x147c14081430ef7) (w 0x14fc28385010ab2 0x30c0a245078a72 0xecc267453982a6 0xa0c39281448efb))) (q (q (w 0x1e062d0859e8eff 0x17342c047838ac2 0x1e1e2d085828f0b 0x13fc2a747898a82) (w 0x1e363a883fc8f17 0x1e3e0898117001d 0x1e460888115001d 0xe123a2c3ad0e89)) (q (w 0x140429f47938682 0x1e562af81c50a7f 0x12f23cbc5ef0a99 0x1e5c2ac473b8e76) (w 0x154a3cdc21d0f33 0x148410e879d8a06 0x1e862ee85908f3f 0x1e961ba87a38a3a))))) (q (q (q (q (w 0x17643d3c5ef0b1d 0x1eae3c5851c8f53 0x1eb624085050ba1 0x15fa282c5050a85) (w 0x8d437147af8f42 0x1a5a3d8c69d0d0e 0x1ece34586870732 0x17a23dac7a70b35)) (q (w 0x140c29045e98bd6 0x1a8411a86fc8a07 0x13dc2a345218d16 0xa9227bc52b03d6) (w 0x13f4297452b8ace 0xa942b884fd82de 0x984029825e8a5f 0x1ee63c182828f6f))) (q (q (w 0x19cc3ddc1a5001d 0x1efe0d381c88f7b 0x117a3e0c1a708c1 0x1e5414147c3880e) (w 0x15f62f7857c8f8b 0x1f2618f87c78b36 0x147a3e5c5af0845 0x13fc3e547cd8f0a)) (q (w 0x1b7c22386da89ff 0x153e394854e8f97 0x15fa394c7a50289 0x7e432447cf8bba) (w 0x1f4e13786128fa3 0x51239ac7350289 0x11423eac1c50ede 0x1f5e248848d05ba)))) (q (q (q (w 0x9c43ecc1ed04bd 0x3640fb82288fb7 0xb6c16f84928fbb 0x1f8628085ca8fbf) (w 0x1f8e33783990cfd 0x1ba2172c44905c9 0xe1a3f2c68902f2 0x81c13047e78e8a)) (q (w 0x153c0e347e983fe 0x1fb62f184f08fd7 0x1fbe0b780070a4a 0x1a9a3f8c3a90979) (w 0xa0a3f9c715046a 0x1a3fac1c30e5e 0x12fa278c4f309e2 0xfba279c21d0eaa))) (q (q (w 0x9a414047f786be 0x8cc11a860c8ff3 0x199c11a86688ff7 0x1ffe11d84bc8ffb) (w 0x10923f8c23b0fe1 0x14042a8480182f2 0x14c02a84629007 0x13c0288462900b)) (q (w 0x202621b84be900f 0x14062e585010abd 0x86a2e5c2350c69 0xf42405c2810f32) (w 0x200c2d8480d8236 0x159c2f185869007 0x15de2f185768b0f 0x1ab2407c7a70b89)))))) (q (q (q (q (q (w 0xd041eb48118476 0x20562ee85ae9027 0x205e014802d071d 0x122a40cc3630559) (w 0x153c0e0481b88a2 0x207e1af82ac903b 0x99a410c39f0979 0x113c263482383d2)) (q (w 0x209e29f81c2904b 0x8b22a1c7ad0a85 0x1fb42b347ad831a 0x1b423f6c2a5000e) (w 0x100424e4829893e 0x20b60fc822c9057 0xfea417c1f904cd 0xaac1f647b98f72))) (q (q (w 0x16842e743eb87d6 0x20c61a0838887db 0x126a3b8c7450ee1 0xcfc1e8883386ce) (w 0x20de1cd83fa906b 0x86c41cc7990509 0x199c334867f0ffa 0x13de27b816e9077)) (q (w 0x20f618583130119 0x50441fc7a306e5 0x210e3a883fa9083 0x4241ec88458282) (w 0xd041f88813079e 0xf5c18283d0908f 0x212e06281409093 0x126a426c1f90945)))) (q (q (q (w 0x154179484f880e 0x512179c3d1079e 0xa02428c21b0f56 0x1cec140485384de) (w 0x215618884708e77 0x139442bc4470925 0xdd43da83fe90b3 0x21760af829490b7)) (q (w 0x109420f843b02f5 0x814107825e90bf 0x1d463a883fe90c3 0x1d2c25f48638286) (w 0x1e923a5c4370752 0x219642580c50736 0x219e156833b05e1 0x12721f6c3ed0b3d))) (q (q (w 0xcbc23d486983f2 0xd04338486b8872 0x814251486d8cfa 0xbbc338486f8936) (w 0x6ac203846310e3 0xa640f2847290e7 0x1f1c18d487589ca 0x1e742ca487787fe)) (q (w 0x21e63d5821a8f3b 0x132a43dc1e50cd1 0x21fe272887d83fe 0x10d4264822f0435) (w 0x16842a985b3083e 0x1394440c3750b2a 0x17d2441c1e90cce 0xad444183b50192))))) (q (q (q (q (w 0x21fc1c883ab0cde 0x12ac24d849f0802 0xfea441c6770cce 0x53c3a4c5910e92) (w 0x1f8c06a861306ea 0x18c41ec83e5056a 0xfc41ea866f0ce6 0x19dc33688830ce2)) (q (w 0x502441c66710e6 0x21fc24f48858ea2 0x11ea443c4ab0756 0xfc433848898656) (w 0x220606488809117 0x21fc1c883b50bea 0x1394255849f03d2 0x502446c6670cee))) (q (q (w 0x224606a888f8f4a 0x18c2449c1090c62 0x54c318489581aa 0xfcc3c78612912f) (w 0x224c3c7c631029e 0x2234339866f0fc6 0x199c445866f056a 0x220c02984630802)) (q (w 0x21ce43986770cda 0x126a441c1ab105d 0x224e203888d895e 0x184a44cc32907fd) (w 0x220c439489b829e 0x225c4328630913b 0x21fc1da86730bea 0xad408484ab093e)))) (q (q (q (w 0x5ea44bc8930cee 0x16cc212841f032a 0xce41b885950b42 0x16642ab85330b1a) (w 0x33400384f909f6 0x223c326866b01a6 0xad408480390c62 0x19cc3f1866f0cda)) (q (w 0x118c2008213069e 0x5ee449867700a6 0x225c0bd878f0ce5 0x222c337889d0cda) (w 0x54c2fa417b90e6 0x4f609e8612832b 0x99a0bdc87102f5 0x1e3e3ba84a308ae))) (q (q (w 0x3c3c7811b0ce1 0xb141c5417b82f6 0x19a412588748f1f 0x2192125c14902b6) (w 0x19c41ea86310212 0x19b415a86730496 0x2204333424b8cde 0x17d433682b50496)) (q (w 0x21fc1c883b506c6 0x127c337840103d2 0xaac25588870936 0x127a125c67709ca) (w 0xa92438c1f9095e 0x21c433345718ae2 0x21ce01880fc90e3 0x42408c889b0281))))))) (q (q (q (q (q (q (w 0xf9444d83fa90eb 0x21d41ea487f87b2 0x17742cd851d10fe 0xdd42c785910bde) (w 0x21c41f9863101aa 0x19b433782b50fc6 0x19dc125888b0ce6 0x21c615582f08497)) (q (w 0x1ff41f182730c25 0x17642f384bd09c6 0xdd4134858f0bde 0x213433380d504c6) (w 0x19b431882b50fc6 0xfc41e5866f0ce6 0x1294255867f10e2 0x92c22a84590936))) (q (q (w 0x5ec00484650cee 0x10b4016842e82f7 0x5ee449817a8497 0x15322f3c40108c5) (w 0x55410d83fb0eae 0x153633386690ffa 0x21c6064815b10b5 0x220623d875f083d)) (q (w 0x1652443c4370656 0x93c14c48978b42 0x227616283849137 0x2c444fc11d001d) (w 0xf5c1e78367093e 0x19ca450c17b0ce2 0x1cfc23d48a38fc6 0x19ec21b874f0e7f)))) (q (q (q (w 0x158c42948a58cee 0x15942aa48a78b46 0xd9c3ba84a08aab 0x19c4177800f101a) (w 0x22860bd88a108aa 0x22a61c2802b0711 0xfea438c8710be9 0x13a443e48a7914e)) (q (w 0xad4443487d88e6 0x22ae339867b0cda 0x107c27184b30501 0x16842b085b30bda) (w 0x19b41fd82b50b3e 0x13b433487d302b2 0x184c23288ab09ce 0x19dc43e867f0ce6))) (q (q (w 0x17b644a821a8967 0x1f8c27384e908e5 0x127c33784010966 0xd9c33988a90936) (w 0xf3c1ec83e506c6 0x19c4450817b0556 0x19ec19588a48967 0x1f4c0aa873a90fb)) (q (w 0x19a43fe81190c62 0x21f427681f90fa7 0x1294255867f0fc6 0x22a4273867308ca) (w 0x128c41a866d06ca 0x19c425984550936 0xfe20bdc8a102f6 0xf42259c47b07da))))) (q (q (q (q (w 0x166c28e887f10ea 0x163c2c885ef0bba 0x199c31880d506ea 0x21fe2aa821e90fb) (w 0x22720bdc89302f5 0x74404748939152 0x11fa44ec05f0292 0xa40c648a18656)) (q (w 0x118a452c2270452 0x184a455c4a304b6 0x22140a788ad8232 0x199a457c10901aa) (w 0x20941c888af03f2 0x19bc3188673092e 0x22bc256849e915f 0x22ac20088870cfe))) (q (q (w 0x19cc33682b50656 0xf5427283f10cde 0xc1c2328671079e 0x11b433b867b0622) (w 0x21ba0bdc17b055a 0x5ee0bd88ab880e 0xdc2457c1550c61 0xcac15a847b101e)) (q (w 0x19fc3f184370cda 0x11fc44e831e901f 0x166c2e2857f07fe 0x163c2c885ef0bba) (w 0x20922c8c32b06e2 0x3540a0489d895a 0x16cc291885f1163 0x167c2d185a10aca)))) (q (q (q (w 0x441f1814f07fa 0x46400786310c26 0x16a42998405023a 0xe4c152856f0b32) (w 0xcac15a8591072e 0x19d4326866b0cda 0x19dc1a3833508ca 0xc3417b83410cde)) (q (w 0x424236867b062a 0xab4188830707a6 0x19cc0bd8671067e 0x16942f185668a47) (w 0x21b40bd4567854a 0xe4444e87e290bf 0xc5433682b50b22 0x5ec19a8465061a))) (q (q (w 0x19ec29184e50cee 0x203a436c85f0cde 0xab41ae8361104a 0x119442f866f10da) (w 0x139433b817b066a 0x107a291c67b0a46 0x148c339480f886e 0x17d40f2889a8a47)) (q (w 0x5240aa81530cd2 0x16743d0837290bf 0xab419f867090db 0x148e0bd852308da) (w 0x132a44dc0af0451 0x52404948b3895a 0x118c12d83d28127 0xcfc15683070622)))))) (q (q (q (q (q (w 0x15ac15248b5880e 0x22de256849c8ad7 0x101c0bd8671116a 0x80409e48b58a46) (w 0x12b41f1849d0406 0xabc21684350966 0x101c19a84650b22 0x4f6195817b0a46)) (q (w 0xe6c45982530be9 0xc3418a813d0722 0x19bc15686730cda 0xf241a0833f077e) (w 0x5ec45a84e50ce2 0xb4161413d8cf6 0x22e621688b5885e 0x19b245dc4530859))) (q (q (w 0xab418683150b22 0xd0419f866f0fc6 0x5ec19a84650ce2 0x4f445d82af0cf6) (w 0x4f63398523080e 0xc5622384e9098d 0xd842c8c1f30939 0x5ec09e846d055a)) (q (w 0x18c209ec523080e 0x3c06d817b832a 0x18c405e8846832b 0x224c1c882c5071e) (w 0x30c41686668a47 0x205c3188847017a 0x55c44983910a46 0x184c44983b30bea)))) (q (q (q (w 0x19c417583cf07ce 0x148e4458673055a 0x35443a814f0f19 0x184c336832b0c62) (w 0xbac1e783d907ce 0x19ec15686711092 0x148c33986670cde 0x93406e8228908f)) (q (w 0x18c40a788650bea 0x47408d81f9001e 0xab442481090cde 0xf9c309866d056a) (w 0xab433882eb079e 0x211c33b85230cde 0x22f60f7849e908f 0x211c33948bf895a))) (q (q (w 0xdd43da83f8908f 0x23041c8889c9183 0xf8c45683d4913b 0x19c406a889d07b2) (w 0x19dc15a867b0656 0x227445f8666913b 0xbac339866d0c62 0x148c33782ad0ce2)) (q (w 0xa92291c84709ca 0x1664159856f8ade 0x5bc200852d083e 0x129425381970936) (w 0x173c3a784bf0902 0x167c2d085df0b66 0x10dc25983f908d2 0xbac1e744a78656))))) (q (q (q (q (w 0x129c1ec86710bbf 0x19cc33688930722 0x19dc33a864d0cd6 0x19fc33d82ad05ee) (w 0x1f8c25348478a46 0xf3c1ec86730cda 0x19ac423867105d6 0xbdc33b86750c9a)) (q (w 0x148c33f867b055a 0x20b43fe8280908f 0x53c1fd489d8ac2 0x166c26e83f8915b) (w 0x221c3ad85ad0bde 0x100415a832b083e 0x19cc22e866d0fc6 0x222c337867105d6))) (q (q (w 0x148c33f8437108e 0xab433b813d0cf6 0x211e19884908a47 0x206a3e3c7c707f9) (w 0x7cc24f48c38662 0x2272463c4ad118b 0xfec06f859f0b42 0x22a440b8391077a)) (q (w 0x9bc1ec88c70cfe 0x19cc1f3861302b2 0x139c2768669079e 0x148c156867105d6) (w 0x2124029811b001e 0xab4175813d08c2 0x161c152489d8ce2 0x10f404b83550672)))) (q (q (q (w 0x107c094837106ea 0x17bc2d985170b1e 0x168c2cd85a10aca 0x19b41fd82b50b3e) (w 0x56444e866f0fc6 0x184c339866904de 0x4241ec83e709da 0x19ac42483cf09ce)) (q (w 0x117420082f70cea 0x19c4463867f05d6 0x19dc09e82ad0a46 0x4a63e483fe812f) (w 0x231c04b84e51185 0x25e09e82ad0a46 0x21ea17bc3ab1125 0x4741eb435582aa))) (q (q (w 0x161e06286308a47 0x163e230825b07ad 0x167e1c883b510e1 0x167c266822f0bd9) (w 0x107c21a81f90cce 0x17342d085510b66 0xcac38e85810b06 0x163c173866d056a)) (q (w 0x127c0f4849b0802 0x19a417b866f0956 0x13a427586730cf6 0x19dc09e867109ce) (w 0x54c42d42f7812e 0xed42fa8581818a 0x19ec412832b0722 0x107a2c1c677056a)))))))) (q (q (q (q (q (q (q (w 0x168424585b3086a 0xdd442d85950646 0xed42fa80c502a6 0x35410d458f8722) (w 0x7a40fc86670b2b 0x107c2d885cd0aa2 0x131c2658435045e 0x18c415a85830b1e)) (q (w 0xfc433786730cda 0x100417b84e50ce2 0x4f4255849b093e 0x12ca17bc0970cee) (w 0x2ec1b5458388ce 0x117402b82f08177 0x203c33d436b88be 0xcac2c1458f8cee))) (q (q (w 0x224a253c437094e 0x13743ad458386ca 0x129e15a84a7110e 0x19c415a81f910f9) (w 0x127c33987e30cda 0x19bc33b82f7012e 0x16ba2cfc097095e 0x163c38e85af8f9e)) (q (w 0x54c44245b18cf6 0xabc1c780bd0c62 0x17d417381090b62 0xd8c3a283cf07a2) (w 0x19b4449832b0722 0x19cc17b867f0556 0x100404b86710b3e 0x15322e6c67b0936)))) (q (q (q (w 0x1f4c31880c309a6 0xf442fa81f90cce 0x224c1c883630e8a 0x173427681e90556) (w 0x139c17b867f093e 0x25c338859f0ce6 0x160e04b859f0b06 0x193433584a70cf5)) (q (w 0x19dc24d84010cea 0x167e3ab85ac894f 0x216c0f780d50ccd 0xc8c31887d706aa) (w 0x19cc3f184a71036 0x19fc33b866d056a 0x160c24f866f09ca 0x25c257813d05ee))) (q (q (w 0x98204bc5831116 0xad438e42f784e6 0x160e056800e894f 0x139a04bc8ab012d) (w 0x111c24545ad89d2 0x17b6120873a8b9b 0x17be1148029044d 0x11023abc3f11025)) (q (w 0xa6c15b44418822 0xba614e82e8856f 0x110a0d1c1670345 0x104422244438822) (w 0x12a620a84a8888b 0x11aa0f5c16903d5 0xa7c19c446b8826 0x5fe0b2817e8673))))) (q (q (q (q (w 0x100a0bec16502f9 0x5ac202440382d6 0x1d6e20a84f6880b 0x1a27cc4f9000d) (w 0x13d400344fb89f6 0x13d6292816e800f 0x5ba292c52702dd 0x14b40b745278a52)) (q (w 0x14a62b482a482df 0x1452152c56d0549 0x177428545158bd6 0x14362d0850c8a17) (w 0x145a287c5650a1d 0x178c2d245178aca 0x14c62f185308a5b 0x149229ac5e30a69))) (q (q (w 0x179429445258bca 0x1e2eb80068a53 0x15aa293c5d70a4d 0x170c2d345658bae) (w 0xa962e182a48ad3 0x162a284c5990a11 0x166427c456b8b32 0x15b62cc856e89f3)) (q (w 0x14da289c5570a25 0x155c2a545378aae 0x13ee2ab84fa8a97 0x1012201c2a10805) (w 0x103c20144058542 0x101620784048807 0x2192207c1690eb5 0xe542b6455782a6)))) (q (q (q (w 0xc44248456f873a 0x10f421f852e8b17 0x166602981ac887b 0x168600580af0f59) (w 0x11fa2d2c1ad04cd 0x13e42a445a78a02 0x12f43d483728b87 0x17761af88328baf)) (q (w 0x178e24e83610945 0xc842f2c7cd0285 0x1d6e13684fc8bd7 0xd2218ac4ab0629) (w 0x169c14147c9816a 0x1f3e0cf88608b4f 0x21023e9c1e91055 0xafc1c747d7818a))) (q (q (w 0x175e06485d69027 0xdca412c0bd0719 0x94007482b8192 0x175e11d85d69067) (w 0x17022ddc56d0b75 0x11022e0c46b0ada 0x3a292c5250b72 0xe2445485b98156)) (q (w 0x2ac02a800e90cb 0xe2445483cf07a2 0x11a4233852e90e3 0x21f6134829490f7) (w 0xf3a443c1090281 0x22c2445c33505ce 0x1404240489d8212 0x2d42d048c3850a)))))) (q (q (q (q (q (w 0x2326013838e8b43 0x11aa465c4350915 0x1124216446b8b7e 0x81413045bf8572) (w 0x233e42f8630919b 0xa5a457c8af0cd1 0x101c2df48d183ca 0x15ae2b585a88b7f)) (q (w 0x234e27681e50925 0x1172457c4ed115d 0x161c2fa48d5880e 0x10400a84fa8b0f) (w 0xce246bc31f0636 0x23661b883750142 0x28419c88d70b19 0x1d0a050c37106ea))) (q (q (w 0xa9246dc13d0892 0xcd42c48097058e 0x19ac33a837111b2 0xcfc04b48d98cfa) (w 0xaf400748dd855a 0x11ec26e84b891bf 0x11b4175845c89bb 0xc6c02082e891c3)) (q (w 0xc2404548e3863e 0x65406f817a91cb 0x656072881282f7 0x204e1f8834110e1) (w 0x2372438c4fd0b79 0x112446a88e785d6 0x22a474c74311b6 0x3c0a4804b009e)))) (q (q (q (w 0xb6416982bd07f6 0x118c3d0813d0b3a 0xd1c1e1837111aa 0x23ae1578407066a) (w 0x45e3ab811707dd 0x23b6140878307f5 0xae43a182df0709 0xaa408b48ef812e)) (q (w 0xd0404b82ef054e 0x47417783d2822f 0x235e46b857a91e3 0xcd41e888750c61) (w 0x1d8c3d3889506e6 0x237a44ac5a30b36 0x2354231813d0356 0x237c46e48f3880e))) (q (q (w 0xd1c47982eb05de 0x11ca46fc8e91156 0x23a646a813d054e 0x134c1b987a90971) (w 0x225431883f901aa 0x10cc21a81870cce 0x237400782bd0e86 0x23a41e382eb05de)) (q (w 0x19fc4558335068e 0xcac20387e30cde 0x1ea633e88df0cf6 0x23ac46a88db11d1) (w 0x1f8c33788ab0786 0xb5c217489587b2 0x22543d448db8866 0x21b41fd47a98cfa))))) (q (q (q (q (w 0x1ea63d4867890db 0x127c204845b10c1 0x199a44ac1f9109a 0x18c40a788951122) (w 0xf3c08481190c26 0x1ea433b82b507a2 0x224633787e30cfa 0x127c44ac20b1149)) (q (w 0x237e33e87a903f2 0x100422a88cb083d 0x19ec191867910de 0xf5417384a70636) (w 0x1d8c3c2875d10ea 0x3541ba85970b26 0x139431888df0cce 0xad433e87e31122))) (q (q (w 0x21d633787a90cee 0x2841b883530e9d 0x16742be87a70e72 0xad419583f90b36) (w 0x83c08c82609123 0xa9c154849f07de 0x232e33c809703f2 0x99c06a81e90a99)) (q (w 0x13b4437845b0c62 0xfbc08c83d709ce 0x19e404b82a70552 0x224433d88cb0cce) (w 0x19fc337867707b2 0x1ea443a866b0c9a 0x124a2a6c7e30cfa 0x107c1fd843506aa)))) (q (q (q (w 0x21bc3ae859d0802 0x23042c987a10646 0x232c33380d506ea 0x18c41ec87e30cde) (w 0x224433d854d09ca 0x1934335887507b2 0xad433e87e30cfe 0xd5633787a90cee)) (q (w 0x116c2a6c20f0939 0x7e41e9826104ce 0x18c41f188ac90eb 0xfea456c1190c26) (w 0x74404848df89a6 0x1354140827f0292 0x158c33487fd097a 0x23ae3d385d90b2e))) (q (q (w 0x244046816100b9 0xc8c01988eb03ca 0xc6c46e867b00be 0xb9c17584a70642) (w 0x23c400783d310ea 0x1e1433e83470cfe 0x167445686790b26 0xd5419a83710f42)) (q (w 0x19bc3d48677056a 0xc8c24540338fc6 0x107c42f843507fe 0x127420084570b1e) (w 0x19fc0fc889504ce 0x234a02ec4e50cee 0x12f425c87fd086a 0xfec1ff84d30646))))))) (q (q (q (q (q (q (w 0x1e9c2ec87a10b3a 0x163e272867f119e 0xcac21b84dd1121 0x18c402e858f0cf6) (w 0x19ac33c88ad0066 0x1d7433e867f0c9a 0x1e842ce85930fc2 0xcd41b887a70bb2)) (q (w 0x19dc15a87e306aa 0x139a019c66f0f52 0x16741ec83fb115e 0xefc448867b0f42) (w 0xcd41b8803307b2 0x1ea433b82b506aa 0x19bc33f864d0cd6 0xc141b540338fc6))) (q (q (w 0x19c202ec40711aa 0xafc1c640338066 0x1376100826286ab 0x166c456458f84ce) (w 0xe3c05e81410e46 0x204c1c8809705aa 0x464309814f0212 0xfc41a083d10c62)) (q (w 0x1ea6019867d0cf2 0x99a3c6c78d0281 0x20ea3f1c2bb0eea 0x122c0e884ed1046) (w 0xb7c05e817b091e 0x1f8c1c2838f05b6 0x4643ab845b08aa 0xa9c154886f07de)))) (q (q (q (w 0x232c33c8097022e 0x1d2a3fec34107e2 0xec40bd85f50476 0x16c41578385071e) (w 0x100408c875705ce 0xaa433b886f07de 0x25c4778117054e 0x19fc46586670cf2)) (q (w 0x19ec195834107e2 0xcc3d4867d0ffa 0x6ac08a82628067 0xce019867082f7) (w 0xbc6178800d0691 0x11721d8c7430ced 0x119c23d45b188e6 0xf4a193c3270cff))) (q (q (w 0x7e411347a985ce 0xce01986728ffb 0x208e1f383e50559 0x11ca41dc1e50531) (w 0x14aa42fc45d0622 0x15de471852b8aee 0xe5c15a887585f6 0xd5e1ab832b094e)) (q (w 0x622448c5bb0885 0x22b6217842d005a 0x1322457c3910995 0xab2465c285045e) (w 0xfe2475c3af0756 0x22e2477c3db0726 0xab2479c42d05aa 0x1c7a47ac3b7076a))))) (q (q (q (q (w 0x133a38fc3630616 0x224247bc4eb04aa 0x11ec23f82d10336 0x23e627d857a9123) (w 0xe2a47dc1f70459 0x132c11583610856 0xd8612680e1099e 0x98247ec2470995)) (q (w 0x240613a88ff83da 0xb54479837b012d 0xe121bdc743080e 0x23f2479c09705ae) (w 0xfc447948fd895a 0x239c47448f38682 0xd1c251444b8896 0x240e061814091cf))) (q (q (w 0x24161888307079d 0x982483c0bd071d 0x25c33c490983f2 0x19c40198341075e) (w 0x100422e490b8cfa 0xdc42c9875d083e 0xbac46a8677056a 0x25c09e88dd066a)) (q (w 0xb7c33c890d8ce2 0x19bc33e8391086a 0x1604318490f9216 0xe4404b83b70bea) (w 0x238c435852a9223 0xfe447782fb09ae 0x1e143f0859d094e 0xcd41b885930f42)))) (q (q (q (w 0x19ac33a832b1222 0x19dc15a83910ce6 0x19f4019890f06f6 0x161a295c90b0cde) (w 0xdd419a8097076e 0xffa2c3c39106e2 0x232a467c391119e 0x19a42fa84ad02b6)) (q (w 0x4f40e888d3076e 0x233c191848b0926 0x165c3d085630b3a 0x14ac33d84e90b0e) (w 0xcc1bd8677056a 0x242c337867d0ce6 0x23bc050413d921e 0x4f609e867886f7))) (q (q (w 0xec615782b50761 0x23642bc83970ac9 0x19ac33a83b111c6 0x14ac1fa88d88a57) (w 0xcdc46b43f58762 0x1e9c46c88e306e2 0x12cc2cd84670afa 0x193433583f91182)) (q (w 0x1ba295c32b0cf2 0xff4284801702aa 0x1c843c085a90846 0x22042e285cf080a) (w 0x1042bb8467064e 0x19ac33a84a7063e 0x14ac1c983970656 0x159c202406f856a)))))) (q (q (q (q (q (w 0x171420f8327094f 0x14262bf857d102a 0x12940a4887d09c5 0x1e042f484cb07fa) (w 0x173c2e384eb04aa 0x1bc23383270cd2 0xe6c2fa85090aee 0xad429583970726)) (q (w 0x11d4195844b0cee 0x19bc21a866b0cea 0x1be33c867111e6 0x12542fa82530995) (w 0x243404b88e10736 0x10d4274844d11ba 0xc9e33888f30cde 0x1e9c3c0835706f5))) (q (q (w 0x11ec2e285cf0afa 0x1bc33b84d7056a 0xc9c33d844b0656 0x19d421a88f30cde) (w 0x19e4338864d0cd6 0x128c22d87e280df 0xe1443287750eae 0xfc408b88a9012e)) (q (w 0xba204bc8130682 0x54151833711f2 0xc7c05083710082 0x166c2be87a70e3a) (w 0x10619583f91182 0x17d425682530999 0x19341d880410736 0x19e404b866f0cd6)))) (q (q (q (w 0x4f4339806f0ce2 0x131a020c0330cfa 0x25e33d84e9095a 0x19cc09e806f0082) (w 0x19da020c0330cfa 0x15dc173886b11d2 0x19d43c287e10e3a 0xcac23a86790cd6)) (q (w 0x10ec0ee84fc822f 0x11ec23f88910cd2 0x15c42fa85c511ee 0xfd41cb839b0afa) (w 0xcac08b859311b2 0x12c4326866b0cea 0xec41ef83db09ae 0x1041ec88130cde))) (q (q (w 0x4f403786790ce2 0x25c33e80330ce6 0x19cc019867d00de 0x1f2424e4033827a) (w 0x7e445240418936 0x25e29684f480df 0x63208bc46d0559 0x1d241b8413d888e)) (q (w 0xa8e1cd882a83bb 0xc9e267824d1159 0x81419bc20f04c1 0xdee41183d286af) (w 0xee0db803b0fdd 0x5121d8c5db07f5 0x174c25443f581aa 0xc1440c444b8ada))))) (q (q (q (q (w 0x131e08e8882892b 0x13361a3811b07ad 0xee2284c3450711 0x99a295c2a70556) (w 0x7d424f456783fa 0x161e182881e83eb 0x13942038447064d 0x11ec1f683fe864f)) (q (w 0x10b416f88ba8b8f 0x176e1f684808ba7 0x19b22fac277026d 0x30c42840338066) (w 0x19b6203849c8c9b 0x22ea33ac2df08a5 0x2bc0074677880e 0x14d40d146798052))) (q (q (w 0x12240e5467b89ea 0x69413147c988c2 0x204e0aa86328fc7 0x1ee240fc3e3114d) (w 0x1a5a415c26f07c6 0x69c13348658482 0x21f6029800e90d7 0x1a12440c40708c5)) (q (w 0x904476489180da 0x75c27a48a78752 0x75c0b748c183a6 0x78c24948cb83a6) (w 0xd941ae849a919f 0x236603981cc91af 0x98a46ec1e30395 0x101c46b48e9834e)))) (q (q (q (w 0x23b61ae834891af 0x1ca22e6c4e90b99 0x7cc12f4729818a 0x18cc0a9868a91e7) (w 0x23e6127829491ef 0x108a485c1fd04c1 0x1d3a3acc4bf0eb2 0x12cc2ce84d10e72)) (q (w 0x2352259c43707f2 0x7cc45b490d88e6 0x98c058825e916f 0x24462cd83fa921f) (w 0x1bea489c54903d5 0xecc301491583f2 0x108248bc2330a42 0x1d7c2104919902a))) (q (q (w 0xe1433c838c8ebf 0x10d40b884f29237 0x71248ec42d0866 0x1e6c14245438a86) (w 0x247e16a82c48f37 0x128a490c38f0712 0xd0443749238682 0x249e0d887ee924b)) (q (w 0x1e6a494c26904c1 0x624219479b8466 0x245e48b868a8313 0x712495c2bf0865) (w 0xae4156492d82f2 0x1cbe39781c0925f 0x24c616f82d70719 0x24ce2ac87970431))))))))) (q (q (q (q (q (q (q (q (w 0xe3c1c48027123d 0x940138432923f 0x24de15c838c926b 0xd2a49cc02b0865) (w 0x5e437a434b86be 0x24f6057849e9277 0x45a49fc4610dd5 0x129439d41178fbe)) (q (w 0x117c18384628fbf 0x250e15a831e9283 0x1a2a2e3c32b0b8d 0x3541b9493b9276) (w 0x251e1378620928b 0x18ea4a4c06d0c75 0xf8c1fd494b82a6 0x253e06a8850929b))) (q (q (w 0x117a4a8c32b0639 0x15fa4a9c94108e6 0x1b431a44ff89fe 0x77c35549558d36) (w 0x724026883292af 0x98c48788338396 0x60406e822c921f 0x256e105849c92b3)) (q (w 0x124c186c30d08e1 0xec425e495d891a 0x257e20384328763 0x258635282b50d39) (w 0x97a4b1c407085d 0xabc2194965840e 0x25960ff896492cf 0x25a631683a90be1)))) (q (q (q (w 0x25ae37883a90c01 0x24824b6c93108a1 0xf8c30f496f868a 0x25ce15a868492e3) (w 0xa524bac2710529 0x25de272827112ca 0x1b924bcc49f0d55 0x22a4073497b92e2)) (q (w 0x24cc13f497d8712 0x117c02b845c9267 0x2606029826092ff 0x260e102820f10c2) (w 0x11f24c2c32b07f9 0x1ebc18d4987886e 0x178c156498986e2 0x18f4470898b83e6))) (q (q (w 0x12324c6c6450c92 0x14142cb498f888e 0x264e19982ac9323 0x1d0a4cac11907a1) (w 0xd224cbc2df05aa 0x3a161c2c30016 0xb0a4ccc2bf068a 0x3a4cdc2ad05d6)) (q (w 0xa9c15e836b068e 0x128c2f189991336 0x101c22c805703e6 0xd1c177800e9337) (w 0x1e240e242f185e2 0xaf4178886e933b 0x266c4a082a90572 0xcfc44642f1880e))))) (q (q (q (q (w 0x250417882ad111b 0xbc631e84071336 0x118a4cdc95b0451 0x101c178899f8356) (w 0x101c4cc886e9343 0x101c161886e9333 0x101c0f985e28587 0xb0e4d089990586)) (q (w 0x223415688e108a5 0x223616184071172 0x22343ab80531331 0x101c17884630586) (w 0x7040e8808c8587 0xbc61a3886e811b 0xe7c2eb82290c65 0x19e405481030be6))) (q (q (w 0x21bc1058335016a 0x3c1788041094a 0xb6446d863b1342 0xaa416a82b9057a) (w 0x106203864b0586 0x104054c407116d 0x11b422482ac8083 0x114c153890c8587)) (q (w 0x22dc2c884af0586 0x1043a1840708b2 0x9841e6863c88b3 0x21bc107845911aa) (w 0x254c2038591040a 0x11244c64459880e 0x101c020874308b2 0xb7616e84528083)))) (q (q (q (w 0x11661cc839f0c05 0x1164306839b0df9 0x1b5c1d485fe8baf 0x175e2eb86e3111b) (w 0x22e62fe839b0d85 0x26361c282d71125 0x2666305839b0df5 0x192214cc1df0531)) (q (w 0xd9408b49a18082 0x45e267895d0992 0x160a481c14b1205 0x268e1308263034a) (w 0x26961ec83d112f5 0x17141fc84d708fd 0xfe24d3c57d0b36 0x14dc2bd49a989ae))) (q (q (w 0x70c02382e90346 0x11a44d485a30a0a 0x68a4d4c47f08ce 0x15ec2b2853702da) (w 0x11c1ef82e90af2 0x1e040e188ef07f2 0x26a42e885cf0a0a 0xc7418f829d0562)) (q (w 0xa520b6c32b134e 0x159612a827309d6 0x25322e7c1a710c1 0x512477c7230b36) (w 0x1b40a349a79086 0x26ae05c81069353 0x1e4a4d6c32b07fd 0x1164446479387e2)))))) (q (q (q (q (q (w 0x15960af856488b3 0x245a446c4ed09cd 0x1054225491784f2 0x112e1cd8580882b) (w 0x20aa193c3270b59 0xeac1b0458182b2 0xeae209887a86c3 0x3b221ec4110879)) (q (w 0x229a075c0eb0016 0x8c46440ed82b6 0x1d0c20388b49057 0x229e15a842290f7) (w 0x22d602f81710399 0x8b2464c2010451 0x236c22949af83f6 0x126420549b1885e))) (q (q (w 0x110e43884429367 0x21c6206849907ad 0x47a4dac1a7121d 0x2ac13049b78156) (w 0x26ee07082289373 0xf424dec1f912b5 0xfc427349bf8e3e 0x270e21b84ba9383)) (q (w 0x22a24e2c3410935 0x42c27d49c78682 0x4641e949c9821a 0xad444b83769397) (w 0x273e1778522939b 0x3a4e8c2b50c71 0x99a4e9c7dd0ed6 0x1cc0e749d583da)))) (q (q (q (w 0x27660fc825e93af 0x7e43fe80290451 0x27760f6822893b7 0xb5440c49df8052) (w 0xdda16ac389071e 0x78c0e64819856a 0x278e071822893c3 0x19124f2c183044d)) (q (w 0x46c41949e78356 0x28615a80a093d3 0xabc15a87930c75 0x27ae26784350846) (w 0x27b632480410c89 0x8ec1cf80c909e5 0xcde19b886889e7 0x27be02980570ead))) (q (q (w 0x1b124f8c79504fd 0x5e434249f387e2 0x1cac0e249f58d96 0x27e6395842093ef) (w 0x17fa2ddc5bb0889 0x1a1a4fdc0d50186 0x27ee4fd85f7018a 0x27f60bc80c30c09)) (q (w 0x1f524ffc78b0afd 0x1e2418e4a0182f2 0xb541e847898386 0x280e1f883411092) (w 0xb5e16b82df0f25 0xb4e16982db0f25 0x17743c984271319 0x1d5c16b82ad092a))))) (q (q (q (q (w 0xd041f883d11092 0x2614036875285af 0x26360368320884f 0x35410e4a05856a) (w 0x118c4d98266940f 0x1394291811d0356 0x1b9420b86f71367 0x1b9417786f69413)) (q (w 0x1cbc13f4a099412 0x28360ed81791417 0x1ddc21084a50fa5 0x1ce43c588150976) (w 0x283e0f487768fa7 0x2132508c3410dad 0x13341a3826708b6 0x1f5a509c4e50236))) (q (q (w 0xd040a686d70bae 0x127c310863f066a 0x82c08481190c06 0x90c35087e9048a) (w 0x1b94509800f13b6 0x1bec37b89151412 0x284c00789db048e 0x1bec3728a09122a)) (q (w 0x1c944584a158dee 0x18fc0a68853142f 0x286608481190c42 0x67c33982691419) (w 0x2864133886b04c2 0x1be435089c70dae 0x139427484eb098a 0x1a2c37b86fb0dca)))) (q (q (q (w 0x127a262c22f142a 0x286e1a08a0d8416 0x5e450388030841 0x97c21b81a70ce6) (w 0x1a8427682870df2 0x18fc50d86d71432 0x1bf44ad84010fd2 0x1bdc37d86e5098a)) (q (w 0xa1e1178a150d16 0x18fc262c06d0d8d 0x109417385e69007 0xa1a50dc2b5140a) (w 0x702143c6fb03e6 0x69c2c74a1d833e 0x53450b8282943f 0x188431f81d104de))) (q (q (w 0x163c08481191066 0x205c3b24a218016 0x1b5c511c3411056 0x288627281a71442) (w 0x156439184c50285 0x18fc137814d0502 0x289608481190c42 0x1cd422a81d1091d)) (q (w 0x21bc277806d02a2 0x23ac36386030c7e 0x212405e80df0e3e 0x1d5c50182d707a2) (w 0xd044e38917144a 0x1a84510867309ca 0x9f410e44558d16 0x1d8c2aa81c507ea))))))) (q (q (q (q (q (q (w 0x1b450285850a0a 0x1b1c31f817901aa 0x19cc27283d705ce 0x1b5c34586a11442) (w 0x1bec37b8a1508aa 0x76c1414a258dca 0x1c8c37c8559144f 0x53406a814109d2)) (q (w 0x188431f852104de 0x1a2c08481191432 0x20643634a198d42 0x51428e8a298f42) (w 0x131406a8a25066a 0x19cc22a86d71432 0x285434586a11442 0x28ae37286f70df6))) (q (q (w 0x281c36389cd0aa5 0x289419a817904fa 0x1a8451086731432 0x115436b868b01aa) (w 0x1b9437d86f7142a 0x28a429e427d9456 0x354262827d038a 0x289419a81790c7e)) (q (w 0x19cc22a86d71432 0x1bdc34586a11442 0x9f63728a150df6 0x12e4437856f1421) (w 0x101417e84d10b52 0x1084240847d0802 0x1d1c39c88150b8a 0x1ad426281c50a7a)))) (q (q (q (w 0x10dc37d86e50de6 0x13ac37e84ed0df2 0x1a2c0bc863f04fa 0xbac2304455942a) (w 0x58c13882908adf 0x8ec3cf8902939b 0x18844e686030186 0x273637e81090232)) (q (w 0x10840cf840112a5 0x284629f875d038e 0x35436b80bd05a9 0x12640a383d11092) (w 0x68c13389530086 0x16d428281c7033e 0x16ac29a84050842 0x284428f84fd09ea))) (q (q (w 0x7540ec89cd098a 0x1bcc0bc845503a2 0x1bec37284e50cb6 0xa1c50a868b0dee) (w 0x1bf427686f9086e 0xa1e31f827d09d6 0x20ca22ac4e51445 0x69c435825f0512)) (q (w 0x9f4143867303e6 0x9f637b86fb0016 0x159c143c45b0945 0x1dd408d84cd068e) (w 0x1bec37b827d001e 0x9f62728a090dca 0x13942668347050d 0x8cc0a88280850f))))) (q (q (q (q (w 0x117c24489528ce7 0x277e4ef822a939b 0x28260fd893d0451 0x263a49ec5831279) (w 0x37c007498f89d2 0x26e40074a1181b6 0x285610789831373 0x82c11382290052)) (q (w 0x1b43ea4a19840a 0x23e0f3808e9443 0x1b0a511c1df052d 0x256c4524a259112) (w 0x119422e86dc9453 0x1b0a515c2e70802 0x171423f8a2d8656 0x5c4517c1c10e8e))) (q (q (w 0x7e424e84c1044e 0x1b7c0ed86d70802 0x28ac275869d09d2 0x67c23186dc8983) (w 0x28ba518c2e70802 0x28c4260868702f2 0x1b7c0ed86d71456 0x1306275869d09d2)) (q (w 0x1b0a515ca2d0dbd 0x28ac24084190e3a 0x15043a387870b8a 0x1b7c34e81db0382) (w 0x5e427484eb0dae 0xcac36b44198d0e 0x1d1c2e284810d86 0x10dc34381790382)))) (q (q (q (w 0x75427e4a2f8dc6 0x28bc519c1d91463 0x1012517c6570db2 0x28d632b86d9012e) (w 0x28a637081f91451 0x1b5c51bc1550c75 0x74c51a4a398d3a 0x28d6276869d03ae)) (q (w 0x28ee37085cf0b21 0x1b7451a8a3d8cde 0x15b251ac6df0802 0x100451d4a3f87b6) (w 0x27c10e4a418dba 0x24cc2ac81eb0f2e 0x283c494493384fe 0x18742f081190aaa))) (q (q (w 0x24cc26a826f0976 0x1b5434385ab0a96 0x10fc11f8a29080a 0x1b8c20b840102ea) (w 0x28d436f84ed0d3a 0x24ca507ca410cde 0x16ac0bc854b0eb6 0x28a420286870f62)) (q (w 0x105c20086570db2 0x28d436f84ed0d3a 0x283e5078a410cde 0x9a40d389cd121d) (w 0x19fe196867e946b 0x12fc1d083a5094d 0x290e0cf8952894f 0x28ec3378a29145e)))))) (q (q (q (q (q (w 0x105c20084050b56 0x283e50784750dba 0x1b82517c1a712a5 0xa12522c4a510d2) (w 0xfc0d14a47946e 0x71423481c11493 0x28ac240847f0836 0x19bc20285ab0a6e)) (q (w 0x157c3a387e1145e 0x1b7c36b84010ab2 0x106e36e8a0f09d2 0x13040378a430831) (w 0x291c11784170dc2 0x1a7420d8a2f0cde 0x283c27486d709d6 0x19ba20cc4010dba))) (q (q (w 0x1b7c20c81db145e 0x1b7427484eb0d3a 0x15c220cca0f0802 0x118a20dc3df07b6) (w 0x29240e244c185de 0x6ac4304a0f8382 0x21343b487fd0cf2 0x2262524c9bd10d2)) (q (w 0xf7c51f4899874a 0x292e232897e947f 0x29363708401116d 0x24cc156817111b5) (w 0x126c34387b1067e 0x1b6c20084a5148a 0x291637082790832 0x24cc1d281730881)))) (q (q (q (w 0x1a1c3d884bd0976 0x11d44708a451492 0x1b5452686e309de 0x1004520866f0dc2) (w 0x16ac2a586dd04f2 0x1064201852d0b6e 0x16de2ae87390dae 0x5cc08c89090d0d)) (q (w 0x13f450786e10daa 0x9bc136866f0c3a 0x1d1c2db8269146a 0x100432b86d90ab2) (w 0x100c2d585370dba 0x37411545b78832 0x1f740078933830e 0x8c411e86870bfe))) (q (q (w 0x9b430e84fd02f6 0x8bc141826904de 0x28dc32b86d9148e 0x1b7436d86d70b6e) (w 0x8f620c84030b56 0x230436e84011479 0x100c29686570db2 0x98211ec23d0832)) (q (w 0x283e08885b783e2 0x120e253832d0905 0x119e2418467094d 0x11f211cc23909f9) (w 0xac21a85831496 0x10cc217822b044e 0x129e4a486c28907 0x13ac20c89b10db5))))) (q (q (q (q (w 0x8f434e84ed0802 0x87404f81ea946b 0x1a1c51a81710432 0x152c3cb86e11492) (w 0x1b7420c84030b56 0x2924370454b8802 0x17642338435115a 0x1b74517854b0b8a)) (q (w 0x1b6c20086d90d62 0x13b436f86d70832 0x8f434e84eb0dc6 0x152e52181c088cf) (w 0x19bc3a38a3502e2 0x13b420086dd145e 0x8e251ac23d0d3a 0x10d4343847d08d2))) (q (q (w 0x195c36c842f0906 0x1b7c20c86db0802 0x8bc27586e309da 0x3c016842c8907) (w 0x254c23e81ab086a 0xbc4343823908d2 0x120c37086d51492 0x119c2d58a350b8a)) (q (w 0x195c36c86dd0806 0x1b7c20c86db0802 0x1a7427586e309da 0x129c0e24467847a) (w 0x16ac519866e88d3 0x1b6436e8403145e 0x1b7c20c84010cae 0x119c11e869d09da)))) (q (q (q (w 0x1b7423a8a2e847b 0x10660c189b08807 0x1b52233c111001d 0x16409b44838232) (w 0x13bc45b86e09467 0xcfc1564a3588ea 0x11fc26b83fc947b 0x15843c0855f0fc2)) (q (w 0x290e08c861c9483 0xa0c134826f04c6 0x28dc36a8a2d1482 0x19bc34e81a70dae) (w 0x290c4944a458dba 0x28b45204a4384de 0x3a525c6d7146e 0x8bc4ed8a4d898e))) (q (q (w 0x284c5218a4b04fe 0x292e37086d503f2 0x1b6c234c17908d1 0x292c34386e1080e) (w 0x29143a38a350d3a 0xb2c4714a358dba 0xff41ef841b0d86 0x15ec36c86b107fe)) (q (w 0x1da44ed89b88597 0xa14134822f0f6e 0x20322bdc1f90506 0x13841fe4769868e) (w 0x28dc1418a2d08fe 0x15ec3d844e18dae 0x1a722bdc69d050a 0x17142cd855909c2)))))))) (q (q (q (q (q (q (q (w 0x159c37044e1946a 0x1c400786d513d2 0x69c0e481cb004a 0x13840ed866f03a2) (w 0x1b82270c6dd0d3a 0x203636e8403080e 0x5c40e4828911e5 0x12042e287210842)) (q (w 0x102c21b81a7145a 0x100c40686db0812 0x13ac37186d7047a 0x273c3ba428989c2) (w 0x72c13380250932 0x1b540d389e90392 0x74427284030816 0xa2636e880d0512))) (q (q (w 0x2542201c3a10755 0x70a406c6d71292 0x11d44d848e39292 0x13844dcc40709d6) (w 0x67c4a48788945b 0x19bc22e845f05ce 0x252636b832b0512 0x11fc2e885050a95)) (q (w 0x28b40b8894908ca 0x101c144866f08ea 0x152e36b86c30656 0x174627089b90dc1) (w 0x1ce416384030971 0x2034016857f1176 0x11744bf82e7001e 0x1ac4232847709a2)))) (q (q (q (w 0x13ac37186d70cae 0x1b8420382f10d86 0xb1e0ec84750daa 0x2032201c4071159) (w 0x1714486857d05ce 0x10d42298889054e 0x152c2e882c70806 0x1b842038a490d86)) (q (w 0x138436b84eb08ea 0x15c2163c2890cde 0x12ec1d083a50472 0x75426b84d10966) (w 0x176433f848108f6 0x5e421087210b8a 0x1ac451486871456 0x11d411e86570db2))) (q (q (w 0x10dc144866f0dae 0x138427586e30db6 0x8bc3fe868683ab 0x108425d817102f2) (w 0x17142e487210e72 0x1344361832b0902 0x102c36d8437047a 0x1a1c12187fc8473)) (q (w 0x11f223bc17102f2 0x8e636d84370472 0x9cc30e814f0c75 0x12ec0a4822f0522) (w 0x11e426b84d107fa 0x13ac37184370dae 0x17142ec8239144a 0x10842d987210f02))))) (q (q (q (q (w 0x10dc0ea840b08ee 0x1b5c11e82c70db6 0x19bc27084eb0dc6 0x7442a542c78512) (w 0x11ee37086dd058e 0x10dc23b875f0471 0x1b8423d86db03aa 0x8f436e82c703a2)) (q (w 0x138427586e30dae 0x21aa0eac2890cde 0x7cc2e7849f079a 0x8e60d3848908c2) (w 0x3c144c2ef1365 0x72c4f480250ace 0x101c36a82390392 0x28ec0d381d50dbe))) (q (q (w 0x238a163c6e10473 0x13ec1654477833e 0x27c01f806b0632 0x8740e081c5084a) (w 0x1a1c3d881790eee 0x1b8c11e86570d62 0x28dc163866f09d2 0x1b7c36b84ed0d3a)) (q (w 0x1b40a1406b83aa 0x7e413381090c76 0x1e04361847700d6 0x1d1c3cb857d0e42) (w 0x15ec2ac85610e46 0x13a420386db146e 0x1b7c276869d0dae 0x8f6163866f03aa)))) (q (q (q (w 0x1d1c36d806b0d85 0x1564390857d0f2e 0x1ec452385610f02 0x1a74274823d1492) (w 0x75436f86d709da 0x10bc016874280d7 0x117c1778485001e 0x1b54178847708c6)) (q (w 0x15643a3806b0d86 0x8f452487b1148e 0x13b434e86d709d2 0xb1c33781d50dbe) (w 0x1b72035c6dd0dc2 0x46c2b342398472 0x1dd40078287047b 0xc941d0852e850f))) (q (q (w 0x1e0444c83fd07f6 0x13f420d42c78ac2 0x15843c08899058e 0x19bc0eb81d30d86) (w 0x1b8c51b806b0472 0x1b5c276869d09d2 0x1b7c35886d90cae 0x276c3d8406b83aa)) (q (w 0xa1c0358281045e 0x1b5c51b84e90daa 0x75436f84ed0d3a 0x1264231406b8dba) (w 0x4744e782ef04ce 0x1b7403581ab0daa 0x7cc521406b89ca 0x13b434e806b0daa)))))) (q (q (q (q (q (w 0x1ae37081d50dbe 0x13220eac347093d 0x149c2354239888e 0xb2e236856e850f) (w 0xc6625185e30691 0x117e13b824f10b9 0x132a235c1710391 0x13c223bc4ad04a2)) (q (w 0xc54156447b81a2 0x2164198833311ea 0x121633686da862b 0x63a244c3a10ae1) (w 0xcac3a544d1804a 0x1f2c08b898e89c3 0x13c636d806b0dbe 0x108421282cd0889))) (q (q (w 0x149e0b08290888b 0x108223dc0cb08f5 0x1014222454b880a 0x15be12882948acf) (w 0x1dda2bdc4050849 0x7440e245d1903a 0x19c03084f88cdb 0x1d7e4fd863a8cff)) (q (w 0x232a406c76f0385 0xcc44c9481d947e 0x1124199849290b3 0x804103822690bb) (w 0x45e08b848c91c7 0x7aa246c2350c29 0x137c25e45c38b86 0xffa486c5d90502)))) (q (q (q (w 0xdb41f947538ea6 0xa0426f83fa9293 0x15642cd897f897a 0x264e28e87230e72) (w 0x1e042ac85d912fd 0x281a4bfc5530f2e 0x227245ac3f5116a 0xa142ac87e90e46)) (q (w 0xa024d9c22f03a2 0x156445883fb024a 0x154c3cb85030f02 0x99c0d38690824b) (w 0x33401d49b983e6 0x50c0a0812b01a6 0x145c34a89b90212 0x16041fd85a30ec6))) (q (q (w 0x185431983e304de 0x8fc346864f0d06 0x1a5201dc399046a 0x1d9431345179372) (w 0x17c0e881710b02 0x145c1fa88b5140e 0x22741cc897f1326 0x264c40f860f0c2a)) (q (w 0x1c5201dc3990076 0x17c28bc1cb034e 0x168c3b1889d87ea 0x1a5c2c083fb03a2) (w 0xc1c1ea49b987c6 0x124405781a708e2 0x7c438c810304ce 0x1b4c0078985016e))))) (q (q (q (q (w 0x1cc038807b07e6 0x18b41f184e50292 0xff4191851702ba 0xdb444e87230b36) (w 0x18b41f1864b0292 0xcb420a407b82ba 0x17a43c084e307fa 0x1c642ad85610756)) (q (w 0x1b040e881e30506 0x1ec34b40af8cca 0x18b432589b90722 0x1ee0a4815d0076) (w 0x4ac0db82ff0a5d 0xa0c1fe807b0212 0x1c8c28a85590b36 0x8c4057889d0a36))) (q (q (w 0x1a5c33287070d82 0xe4c1cb826f07c6 0xec316864b1372 0x1b4a03dc14902ba) (w 0x22d40f18719130a 0x158439187970f02 0xf8c03d88530ab2 0xec31686970c96)) (q (w 0x1aaa03dc15d0292 0x1a6c4b086a71156 0x1e9c4a28375066a 0xf8c06a83fb0b36) (w 0x1ab430b86810732 0x13e2057c36d0c6a 0x50c06980cd021a 0x1d8c342806d028a)))) (q (q (q (w 0x75c0e985a302de 0x18541f1858107f6 0xe64346864f0d06 0x1c288810e816f) (w 0xc1e03080a3036f 0x50430c861102ee 0x207c503821b028a 0x8d406a899312fe)) (q (w 0x207a05bc399016e 0x2dc319860f046a 0x42c33f41778732 0x232c3b183f51162) (w 0xf8c2c083fb0b46 0xf5603686d28757 0x12a4271447187ea 0x13f42b685d505fa))) (q (q (w 0x12460e982311196 0x166c14183fd10a6 0x146c39185e90ab2 0xeac1cb839308e2) (w 0x1a5c32583e304de 0x1b0438386650c5a 0x2bc03d803302ee 0x99a03dc15d0292)) (q (w 0xfca254c1ed0f76 0x1f7425489d3023a 0x221a254c36d0ed6 0x7e43154511817a) (w 0x5143b781c68a2f 0x5c405e819f0a5f 0x156e113822904ce 0xcc30d806d0a2e))))))) (q (q (q (q (w 0x50c036861a8bab 0x19fe1fd85a30ec6 0x47400789db0c55 0xe64084867f12f6) (w 0xcc3ee860f0baa 0x1c143f745d58952 0xcd414f849f0cc6 0xdcc03080670216)) (q (w 0x2f410781450282 0x3a33fc22904c2 0x99c33f80dd13ce 0x19fe3ee81ed0452) (w 0x1c1435f84f91195 0x33411481f90cc6 0x5040308067017a 0x276c007476b8286))) (q (q (w 0x2524324876f823a 0x1e9c33f81090ed6 0x74c2d1859b0ec6 0xf8c2c083fb03ae) (w 0x12a401987dd0baa 0xf542ad45d58732 0x12a438d803303f2 0x5240ae85d50c96)) (q (w 0x3c08e86f087ab 0x17541ea871b13b6 0xf563ee815d0292 0x83c1b9833512f1) (w 0x12a61148261017a 0x12a233fc1f90d55 0x1d8c33f82290a22 0xfec2cd87a70b46)))) (q (q (q (w 0x1ab430b83e30732 0x1ec1ea86350953 0x22d203dc15d0292 0x5dc30a86131366) (w 0x207c307899312fe 0x1446122822f0732 0x14462888245015d 0x11c44d988b51145)) (q (w 0x1ab4117836d0d2e 0x15643918797048a 0x18b43258853103e 0x1ec11785110d5a) (w 0x170a03dc14902ba 0x86c01e80170216 0x1e5c1fa88b1140e 0x35442985590e46))) (q (q (w 0x1ad432d868b0a42 0x5e35086210c7e 0x3743de84c50ab5 0x11c63ee82670452) (w 0x1b92262c245122a 0x8a406e800f023a 0x131412289150fba 0x57431f80170cff)) (q (w 0x163203dc14900f6 0x29419c810f0a26 0x4002810e814b 0x28fc2b8816f0a26) (w 0xdda000c3db07be 0xa0a002c29b053e 0x10f9482 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2028481148842970340616565392900123),(2,188022327369750),(3,14647012050793696149510),(11,74960485185572213831163936),(25,1425454),(29,450663070560415699974119497760),(32,133606435250206),(46,8966180598543021744346),(53,17248731222),(55,1094501165637755054),(61,74961629054861365235359831),(70,747778653110495542407445430310),(71,72543223887199210361176204),(73,936845488912662561),(75,1598832846251032610),(80,56831271399655020895491023859905740834),(82,378348000310943754),(84,136905507037415),(87,614076294640207576254651039776),(91,3691784821730446159345905312202783),(93,73752592536779443454320793),(117,117659959230615),(118,4464548965583463874585),(135,34155733432787282182930464),(139,9445854494553227591856),(146,51675705947773902220299130318660821021),(148,29319698112943135964528654),(158,9187564044322335940742),(182,279803768576640410459081924622),(183,1819509227992186914),(187,450657326871392353435779457056),(189,129205234016395),(190,10847144907794660253702),(191,10847144912192706764806),(196,8523413684433464967302),(202,8523395679382683443335),(209,163830185680906),(219,19948530528354027813552134),(234,1099011914439475347),(238,29319845722928921512034336),(245,20535730194),(250,134156727763091),(284,9445854496203099398328),(286,133605361008787),(293,127558852821127),(318,17247821920),(323,33853944789819432706048034),(324,1157554312287314059),(332,1153027619828392096),(337,12618009843415447429145),(338,14794739153262386675778),(347,12027736550504451858438),(353,8892398125847945208020),(355,436942665728402382480547806154117156716576),(357,1085496717511073962),(361,1094495120404390089),(362,8191349782456284315798),(363,1094502817254269082),(366,136355549880529),(370,72846304000435343800713352),(372,181424519471114),(376,133605831172243),(377,8634076146574324023500),(379,106114818744474),(387,1338765317931150255464446771191814),(390,15906717905),(394,75264598474125007723561113),(396,8966135553199758000274),(403,616567590700050082070653157529),(411,1094498966547349658),(412,185823102918674),(421,1089992620221554834),(426,8523395679932774531207),(427,2007194),(432,77380439974334700256157849),(437,1062978719844090060),(445,8191340768109532520602),(469,1115169304108169167897934259841332670466613277),(472,36574286124867380446691360),(490,5030589758580475480509102217158721),(501,14832844956),(502,3023201),(506,10551929453568162258958),(513,8966176093294126612654),(514,2900067),(519,526949196901974034),(522,4427745545031283966018),(524,9150666051479267631279),(525,15052993577442286829634),(531,279803768724178316658479456278),(542,299613227610234533880162254882),(544,13282160193960348811304),(545,297137347494842340576483147810),(546,891425031574052344718489354278),(549,3579060207452397232153),(554,77682450086326070702104711),(556,117657945710681),(559,140750441652377),(563,86322065784966),(564,91281795051286094688944175),(565,96768768688167),(568,455617249381001839149918191647),(571,1153058410113728705),(573,117570471175457090184601610),(577,117658281533526),(578,73753441172575774621614166),(580,1010195645752699359689353789506),(582,6715317470896962609180),(584,2329483025912159857325592742491698087317916449729457545250),(586,121510599155912),(595,117653515919375),(596,41209962547593541749827775182844198943),(601,36574175471427285001371728),(608,1058470171944239243),(610,6752201969439393185823),(611,1094503916765634699),(614,1094496769940209811),(616,126456052375695),(622,12013879450),(624,299615645461932311582263738393),(632,75263528306233309789995094),(633,4464580488031405129753),(634,1747451633954258978),(635,3689578522514846662674),(636,14942159955973048975366),(637,15089733908562725388294),(638,1842027226129039394),(639,1508763056686546982),(640,3023169),(641,3514655),(642,3547439),(643,91582698169463164836765710),(644,8966117537701803770003),(645,3449113),(646,3514649),(647,3547417),(648,5030513006599275081609346244337696),(650,3416349),(651,100617327706140),(652,124828527067180799864594446),(656,1116998272918749241),(657,999919527894007947),(658,277330306866276256178097160226),(659,869298094524989597),(660,14499591248083033849922),(661,136354006221005),(662,3187043),(663,14206428078128464511811598),(664,3186983),(666,3186987),(667,3350827),(668,10551974489564368805902),(671,3481903),(673,34155991687194967395319822),(674,3186995),(677,1612483287136919590),(678,133605830926514),(679,2548015),(682,3547447),(683,3579060201952221806617),(685,455617249381001780871506944014),(689,3547457),(690,136902150955161),(691,891425040207164604959716343846),(692,3285347),(693,2908499),(694,14942313105852063088706),(695,1153058406758056096),(696,15052993570294320398402),(699,6774572421017909044438524787998786),(701,1612483287069540390),(702,3383631),(704,436897546729029661),(705,98416425255046),(707,121510196502728),(709,9445818454759481909424),(711,1392794),(712,16376553698),(714,11437373169657520209951),(716,128654538793115),(719,2941281),(720,1035943925054292115),(722,1053940181017772170),(723,34156139261156903793066016),(726,16712081630),(727,2941263),(728,1080993118353457354),(731,12617728147),(732,85222285721734),(733,2434166482744992868098160277864488),(735,8966203116541158547657),(736,277331515718236839119298248748),(737,2435199920003562422278),(739,34156139369260888915304480),(741,864757652734271518),(742,1121528814205984976),(743,16443596975),(744,299601136580997818730529767462),(745,9150666051479267909830),(746,37055962799004809995214454692631814176),(747,136353804386393),(749,1589832797848731696),(750,133605831188693),(751,8670969634721743126733),(753,133605831123122),(754,1508723469435748366),(755,129206173646947),(756,3416445),(757,23879015370781403396653070),(758,36574286084320138514137113),(759,101167352135815),(762,7121163874714264961164),(806,16926990841650492131713038),(822,1360184397399375886),(825,11806208974138932191257),(826,136355549880537),(827,74962367014719950362837190),(828,116009685147786),(829,3689546996767699255306),(831,824242850891038751),(910,12322934001327489499206),(911,14832836817),(912,3383655),(913,3383583),(914,2629919),(915,1445673074652561430),(916,26599578080260235488075790),(917,2941231),(918,1117019159009239136),(919,1445681871819456550),(920,1117024659184681049),(921,2941215),(922,19647110820264355939139598),(923,12617924635),(924,3449209),(925,36574286084320138514333728),(926,1445722008624889912),(927,1697919189174255696),(928,1117012018828288152),(929,1094503917638443206),(930,119311441690777),(931,3383599),(932,1544788004676763680),(933,299615645461932312132019552281),(934,36574286124865180886564896),(935,13872496542763753201752),(936,1292586425275514912),(937,29319698112917294823948302),(938,3088695),(939,1094495120404332698),(940,36573843430029008950460454),(941,15089887047995372142626),(942,3481959),(943,963870386016665623),(944,1094475876802961555),(945,3547423),(946,129204361674894),(947,11142297321521979711530),(948,1094496770007457939),(950,11806425149669892284448),(951,8966104009308588171410),(952,8191322754810400415879),(953,1044962120431952007),(954,133602676392070),(955,11437526296992653131814),(956,1364608281359892494),(957,11945877531),(958,9445854489604284416153),(959,19647258394216945615552526),(960,3514721),(961,2892097),(962,3481935),(963,3514703),(964,24181431311148993462222862),(965,3449143),(966,29319845686869884500394006),(967,69521204589670402100478086),(968,10537361542),(969,1094495120471548102),(970,1445681871819423758),(971,3383607),(972,2629943),(973,19647073926779507122053142),(974,2810167),(975,1292563883072208918),(976,3449175),(977,2810143),(978,1292581477405999126),(979,3383639),(980,999920078253408331),(981,2547999),(982,8486326530506415587462),(983,2810191),(984,9150548936445525671993),(985,1117010367546597430),(986,2892119),(987,12617924747),(988,29319845722916825407553568),(991,129204428857510),(992,129758144315567),(993,1094504467595583658),(994,19647258394225192422604814),(995,1508759207657734176),(996,77682376299340427330666638),(997,9187528005075795230806),(998,2744607),(999,2007083),(1000,12282388510),(1001,8539496118570289373311757392994342),(1002,14508844000472858901004302),(1003,26599578134303431016529945),(1004,12617965738),(1005,12953510058),(1006,101167351931027),(1007,74051170959814380025741344),(1008,3481969),(1009,103365838323851),(1010,1035947773276839975),(1011,67103316034431699526033558),(1012,1515674),(1013,1400645325454360590),(1014,2028448957264014187361744988487686),(1015,247607956756593337525648572422),(1016,13872496542762679066649),(1017,1117021363333701687),(1018,19647258394225192691040270),(1019,121510196510876),(1020,1441255788969918496),(1021,1116976274834137143),(1022,133603012305062),(1023,13872496542762075086873),(1024,13208332681418425950255),(1025,6442835983),(1026,129207784136843),(1027,129207784038539),(1028,13872496541113814548536),(1029,19647258430258388293386262),(1030,1292559484488859662),(1031,13208413754460270772294),(1032,9150449786876590481433),(1033,819708462857895969),(1034,3449191),(1035,999917328870465671),(1036,12618036865013211848726),(1037,77380403125894095123906760),(1038,2028481148842970340628110869127202),(1039,3579064702804747878429),(1040,13872496542762007986201),(1041,121510733349021),(1042,999917878962077719),(1043,1914056233065988110),(1044,134154512908366),(1045,999917328870269063),(1046,133602945056918),(1047,133602945089690),(1048,8966117539351138853014),(1049,792729753094414482),(1050,8966135555399117086874),(1051,12986944727638752886809),(1052,1400655221998616608),(1053,1153054008711512224),(1054,995408229403050120),(1055,1292581477406097430),(1056,26599578134303431016529942),(1057,1292586425544015904),(1058,29319845722898681519357974),(1059,1153054011597365424),(1060,999919527894032538),(1061,10551929440923711389721),(1062,133605831098551),(1063,1099011915513651410),(1064,16926990841650492131688462),(1065,1441187618644819997),(1066,15906717917),(1067,9445854494553160679600),(1068,16174973137),(1069,29319698144468883111936022),(1070,1153054011261788336),(1071,1080993118353596618),(1072,2007210),(1073,29319698112917294823981070),(1074,9150404751430072582169),(1075,7933050323380293140618),(1076,134156727894199),(1077,129204563075226),(1078,29319845722928921511723030),(1079,16309305554),(1080,70730536269184798213693594),(1081,6789122479188201341063),(1082,55497297295262840561903855236347904066),(1083,29319698112943136233275424),(1084,1292563883072307222),(1085,8966176093294126874824),(1086,94018647244934),(1087,1950088878576943126),(1088,1094503917571096746),(1089,1094503914349478027),(1090,29319698112917294823981078),(1092,13577312604388730871887),(1093,999920078252826699),(1094,16175055041),(1095,26599578080260235488083990),(1096,819684822149750799),(1097,8486502191785355919560),(1098,1103508364825346222),(1099,3514711),(1100,12987052816778052313120),(1101,950360688727310483),(1103,120406926311558),(1104,13577312604388260962352),(1106,1035929081647349934),(1107,13208337187767973437478),(1108,999917878962176135),(1109,133606435250386),(1110,1044962122311057582),(1111,1153058410180575321),(1112,10551929453568162258970),(1113,1153058410113728696),(1115,16712098018),(1116,963853889651286094),(1117,9150666051479267770566),(1118,134156727763127),(1119,136905506832567),(1120,14315123796898765725730),(1121,34155991687204313848217632),(1122,16376553682),(1123,16712098002),(1124,103916198355094),(1125,14905419607257471377442),(1126,16443211930),(1127,1153054011328954543),(1128,1153054008711544992),(1129,132506722107585),(1130,1094504467595583690),(1131,1094503917571219669),(1132,96768768655495),(1133,127008761258150),(1134,132502896590990),(1135,1585331396774920224),(1136,1085496717980950733),(1137,12685074598),(1138,7674768884197953224840),(1139,1094498968963268755),(1140,129205234163866),(1141,136903762043084),(1142,981904030141407378),(1143,1292586425275121693),(1144,1058467972988493963),(1145,16308994218),(1146,136903761952921),(1147,100059182276633),(1148,1153027620096704665),(1149,100616455241875),(1150,1153058410113728695),(1151,12617965722),(1152,12282208410),(1153,10551785325185745502233),(1154,1067475172176052429),(1155,999917328870719511),(1156,133603280740506),(1157,133603280502931),(1158,1020159310901253465836785958944),(1159,103365905604778),(1160,1855536378965327904),(1161,27112398866),(1162,12282388576),(1163,8006855301971831169081),(1164,1896072624640639014),(1165,8191327264457341853834),(1166,571996609764109550677930729494),(1167,8486502191235264069775),(1168,8486502191235264069766),(1169,1094498968963571890),(1170,133605831172311),(1171,2028404386888058061867123749240838),(1172,11946639421),(1173,1040455773166289031),(1174,11142297321521979711502),(1175,1040449725651321031),(1176,1049460773398061206),(1177,1040432681274515591),(1178,127008760782983),(1179,8523395679932774949014),(1180,1040455769877831815),(1181,1035927976296177703),(1182,9003105565702706249862),(1183,129757003464874),(1184,129207784546474),(1185,12322888959833724805134),(1186,12617969311018801094687),(1187,85768349950013),(1188,14967062615),(1189,963823652342865945),(1190,1585320401054203933),(1191,26296202859679909463449614),(1192,12322934001327489499150),(1193,131957167767722),(1194,105557411618831),(1195,133052786663488),(1196,824256600088977543),(1197,133605830893746),(1198,1153054011463368880),(1199,1094503917571063974),(1200,8486466149785069477952),(1201,1094503917638443174),(1202,1515690),(1203,127008760971335),(1204,9150287705671201398812),(1205,1117012564556652633),(1206,9150634525731852050582),(1207,73450730043779953600913542),(1208,119857237205085),(1209,819711762869313590),(1210,140750441873568),(1211,122608499900576),(1213,14631010397),(1214,67103352950441142543122578),(1215,93998447024000802773991456),(1216,103366039789707),(1217,2007179),(1218,12987016787981905813536),(1219,13577348635934797389872),(1220,26599578134329822517215302),(1221,133605831049416),(1222,12322780866295170981919),(1223,1121528814205984944),(1224,2810159),(1225,86744892106313027725754400),(1226,999920078253867165),(1227,1094503917571219657),(1228,133051108237399),(1229,1094498966547349654),(1230,1508732266602610702),(1231,129207784521867),(1232,15772475422),(1233,846772947549085830),(1234,999914576467411037),(1235,29319845722898681519325198),(1236,10551893420373029634070),(1237,7969822190145430036616),(1238,12987016787981637378080),(1239,1094475325906272403),(1240,1117024664487215270),(1242,129205234172079),(1243,981870491076845706),(1245,968375087236792473),(1246,133605830893751),(1247,8191340776356541243546),(1248,17181663447),(1249,13872496542763753201720),(1250,1099011914909573335),(1251,8966117539351138852999),(1252,123615100178952994481725446),(1253,999920078253801629),(1254,1157554312018534570),(1255,1058467972921311371),(1256,56630687883294),(1258,12282314906),(1259,96218677297287),(1260,133603280740522),(1261,133603012305031),(1262,12349530262),(1263,101167351906439),(1264,132502896558222),(1265,968375087236792467),(1266,1040432681274720431),(1268,986385087162826907),(1269,487326889777570693352502436104439022796830),(1270,1892382),(1271,1094495120404078731),(1272,19647258430254539801411598),(1273,14967038030),(1274,1035927975088218151),(1275,1616818657659502606),(1276,1364647868610920486),(1277,963870386016215063),(1278,69518842685763405895426071),(1279,2744631),(1280,255032272593907155633241767950),(1281,1094495120403939478),(1282,100949106358957323512569887),(1283,11437373169657520111647),(1284,1099011912090706067),(1285,19647258430254539801444390),(1286,133604757151922),(1287,12617752723),(1288,118207768879242),(1289,77682450086326068554645651),(1290,134702121017478),(1291,11843201538727830872090),(1292,2007223),(1293,59489727718065806582250451057600938015),(1294,1360181098931675174),(1295,15772016794),(1296,23878056036510077672480790),(1297,1153027620096827552),(1299,11806425149670160719904),(1303,131957167767727),(1304,123616834470143395398746146),(1305,6936696433977169445003),(1308,117660629778465),(1310,1094495120135913672),(1311,14942313113000029519938),(1316,133606435209399),(1318,8966176086144079511686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570493,get4 s2570493 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570493 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c40df81cd0065 0x170a0dfc1d100be 0x1702051c1690146 0xff40dc847905fa) (w 0xe4448841b989c6 0x171c38b41cd8e46 0x1b44230846508da 0xe4421a88f50e26)) (q (w 0x1e3217ec4cb0992 0x9bc30d447987c6 0x163620386268a27 0x170627184130371) (w 0x23b22e1c2b51001 0x132c37788c70166 0x171e272836d10c2 0x47c05988c70ddd))) (q (q (w 0xbf22e3c5c700a6 0x124217ec4e510c2 0xeac42982830726 0xcc19485e90ab2) (w 0x69c3c6851b0e46 0xf8c13780d51162 0x198c38286d10e26 0xbf431586950d7e)) (q (w 0x171c1e583c9118e 0x42403d84b10292 0xbf603d825302ba 0x25241e488c70c91) (w 0x21b217ec07b05fa 0x231c26583350722 0x3541d5c4e5095a 0x21fa248c97b0797)))) (q (q (q (w 0xfec3dc85a3037e 0x7a410284cb0722 0x124437745c789ca 0x147c13d88268923) (w 0xe4c20a81b88ed7 0xff41fd8329064a 0x17a42ac859b0506 0x17020dcc51b0e46)) (q (w 0xbfc1cb8393082a 0x4ac002828307f6 0x17a43d085590b36 0x146c28e87230a2a) (w 0x9bc06a88b10f1a 0x132c25285c08257 0xfec1c883970726 0x15642cd80050506))) (q (q (w 0x147439185e90f42 0xca17fc4e50a36 0xfd40368415943e 0x1b44389826f05fe) (w 0xf2e06a83cb0c56 0x275a28ac4330c49 0x1dc18b45c1834e 0x113c0078331005e)) (q (w 0x3ec47a818b0582 0x6ac07b8077876e 0xf1c20381a708ae 0x99c0ea84cb0992) (w 0x7cc25688c7116e 0xf2c1f186270c56 0xbf40a4836d0922 0x62e03d84e502ba))))) (q (q (q (q (w 0x1da160c2ff0289 0x2f40d384570356 0x132c26483c7080e 0x22dc1d5826703aa) (w 0x1a540f984ad118e 0x18541f186910d12 0x13940a4836d0316 0x94c0ae82fd00f6)) (q (w 0xe440ee407780f6 0x12b446384cb066a 0x19243218639056a 0x1ec272814913da) (w 0x62e03d825300ee 0x1d920eec3e30c1d 0x7740c542fd82e2 0xfd203bc15d00ee))) (q (q (w 0x35403688510ed6 0x132c0e683f48317 0x35427282050b8e 0xe5c194885a839b) (w 0x3dc47e41dd8562 0x93427281f90452 0x83c07b84ca8563 0x93427282610452)) (q (w 0xcc602181c681ef 0x7e411480bd0755 0x3a1dbc97b0dde 0x4740f6822901ba) (w 0x9343ee8149076e 0xedc0f680f6876f 0x1ec0ae8077076f 0xf1e1e488c680ef)))) (q (q (q (w 0x1aac1d5c2530755 0x185c1f1863501aa 0x1ec0a4868102ba 0xac435543cb80ee) (w 0x1de03d80770796 0x5e415a852d0af5 0x1be418a86f51182 0x14740e881db102a)) (q (w 0x1bcc03683f50efe 0x1bec06a826f0cb6 0xf2e0f986fa862b 0x69c1e583c704cd) (w 0x1bec36383150066 0x188431f86f70dca 0x1ec0a4868b02ba 0x1bea1e3c0770d42))) (q (q (w 0x245423886e50ede 0x1f7403b81490c7e 0x1de1e3807b049a 0x1ee11c8497085d) (w 0x1ea1e3c39907f5 0x179a03dc4e5088e 0x1094227c2e7033e 0x5e415a8a05038e)) (q (w 0x1de0b1807688e3 0x1372248c1bf07e9 0x125e0f98713034e 0x1b44137806d0581) (w 0x125c01981f30c56 0x125e06a83c107b2 0xfac24b81f30d55 0x125c0f98694892f)))))) (q (q (q (q (q (w 0x125e03b815d0292 0x2bc05b803b0065 0xec0f9871a8077 0x2be0a4815d092e) (w 0x2be05781f30c91 0x2de098812d04c1 0x20f40e887b90d55 0x168c3b183f500be)) (q (w 0x1a541ec814907f6 0xe441b180fb07de 0xefc27288c70996 0xf04130820f04d2) (w 0x1dc05780b707d6 0x3ec01d871a81f7 0x984107849f0292 0x2dc1f583bf0782))) (q (q (w 0x127c3248077015e 0xefc1e08261041e 0x1dc05780b707d6 0xfac1e087e88077) (w 0xec0ff80af816e 0x5741db803b80ee 0x4b61ea84a881f7 0x3ec0ae803b0292)) (q (w 0x4c4288871a8263 0x57401d81f90292 0x3dc09640fb81f6 0x2dc05783eb0782) (w 0xec03b814901f6 0x3dc3e8803a81ef 0x2bc1db83d481f7 0x3dc31a80fb016e)))) (q (q (q (w 0xee0b180770076 0x245434540af8796 0x83c24f86fa81ef 0xfac1df83c104c2) (w 0x1dc01d80af016e 0x1de44886328077 0x2be3fd88650bed 0x3ee3fd88110bf1)) (q (w 0x17ca096c659036d 0x4c61b689fb0192 0x28fc1dbc8cb0efd 0x1b40a243bf89b6) (w 0xa121eac0c50783 0x12462b187630922 0x20a224bc2450451 0x251425e8335094a))) (q (q (w 0x12440f485970bc2 0xe64092821d0436 0x1b4c30d80d5046a 0x2282092c6390d0a) (w 0x3744ef449183b6 0x1b42ad44a9849a 0x12441f6898489bb 0xcac2ed898487db)) (q (w 0x15ee137877e8ab7 0x1a7c37681db0ab5 0x176e13786288b8f 0x179e4c287830ed9) (w 0x1b5c32dc3f10dc9 0x1dae13a88cc8de7 0x2c06d80b30f1d 0x111c4c18357023e))))) (q (q (q (q (w 0x132c21a85c7089a 0x94c1d984e50efa 0xd5e1f9897b13e6 0x139426584ad0dc1) (w 0x50c02181a2889b 0x14143b18179038e 0x23042d184f10a6a 0xfec0e881db03a6)) (q (w 0x1b6422683910b02 0x94c03683e30cae 0x1b0c343863b0c3a 0xd5e1ab83f10d3a) (w 0xec0a4815d0de6 0x15b4465444d8066 0x34419287ec89e3 0x5141fe810b021a))) (q (q (w 0xe9439187810286 0x14d62ac85610742 0x1b442983e3103e 0x18ec37187b10c3a) (w 0x195c34e86c30d0e 0x214a2e3c6b10db2 0x187c11a881f0a6a 0x1bc437386590d66)) (q (w 0x188c30884f08a6b 0x1a24036853489e3 0x25ec4f9869f0c7a 0x57437985c707e2) (w 0xcc01d8149089a 0xa1428c8558889b 0x272419284888a33 0x50c44c83fd07f6)))) (q (q (q (w 0x15642b087230f02 0xf841ee85708913 0x71c2a7877687bb 0xb9c232893e87c3) (w 0x15f43f089510922 0x1fd42ac855f033e 0x14d603681db0506 0x1acc27d83dd0911)) (q (w 0x187c373810d0cb2 0x51444c809d01a2 0x158439187810286 0x157e11a82810ab2) (w 0x113401d82b10dc1 0x10ac1a6838a8563 0xc40c68361069b 0x7e411582030206))) (q (q (w 0x26ec1d980e10efa 0x9343ee82b107e2 0x632158c44d09ca 0x20b44cd8011080e) (w 0x15ec14180bd0912 0xf8c137803300da 0x1dbc26e436183f2 0xb1c429822f0fba)) (q (w 0x7e41b081d303ae 0x1ac41f186e10dba 0xcc37186570db2 0x18741f9863b058f) (w 0x1b5c34e86c302ba 0xac401d844d0292 0x7e412289ba8077 0xd861f886ef0563))))))) (q (q (q (q (q (q (w 0xea1c5c1ed092d 0x250a01dc44d06c2 0x214a215c179133a 0x29c207444d8e4a) (w 0x122605e89a6881f 0x281a267c447099d 0x115c206457b8f32 0x132c18988f4881b)) (q (w 0x13943b5813b026e 0x1bce05c825304ea 0x1dae0aa857b0509 0x1dbe26d84d30e75) (w 0x1b42379c1190de5 0x3540aa83e30756 0x1b0c379861b0d0a 0xc1a1d5c03b07e6))) (q (q (w 0x514458821b00ce 0x8d4090899312fe 0xeac36981250732 0x1abc32a868501aa) (w 0x4960aa80330d86 0x3742f7820301f9 0x46448043078062 0x93428886d28757)) (q (w 0x46c007478f860e 0x2223dcc11d0f33 0x229411c80f903ce 0x13c27284cb0716) (w 0x7b450c82670096 0x1e3c3ee800f0f72 0x4941f986c30756 0x1b4a025c03b02aa)))) (q (q (q (w 0x1b0c1d5804b0baa 0x12e1f98155024a 0x9343698399103d 0xeac30d804b045e) (w 0x55409283f30d86 0x3e611a894e8097 0x26ac07e83910911 0x3bc08041258172)) (q (w 0x49401a80310772 0x4ec0f883d907ca 0x46413a80b904c2 0x4ee40e81b8824b) (w 0x9ec26d84d50761 0x1c1c332813a8373 0x15640028281046a 0x1dfc28e87230f42))) (q (q (w 0x55406a83f503ba 0x5ec3ba413b80da 0x1dbc1fd41e784c2 0x554092427b8722) (w 0xec379803300da 0x4643f4804b07e6 0x7e4370412587e6 0x240409243b989ba)) (q (w 0x4aa092c3f30232 0x231c315869507c6 0xf2408484b102aa 0x18aa095c12507e6) (w 0x5540c581cd07c6 0x9840f9869503d2 0x13c20e6c263033e 0x141f183df07b6))))) (q (q (q (q (w 0x1dfc28e87a105fe 0x55406a83f503ba 0xc400742ff80da 0x99c0ea80fd0356) (w 0x2f4100820f041a 0x1a441f186950582 0x73413482ff0c2a 0xec095806d02aa)) (q (w 0x49402583f30066 0xcc0aa835704a6 0x9bc316412b824a 0xcc0aa81770276) (w 0x4ec0bb86968277 0x494025803302aa 0x55409585c70256 0x227a095c1250066))) (q (q (w 0x7b426e413b8fba 0xfcc183813b02ef 0xcc01d8155049a 0x4ea0e6c12b0096) (w 0x214c316413b860e 0x156409d822f0a22 0x55408481430e46 0x4ee019806d0076)) (q (w 0x4ec019815502ed 0xfcc092812b039a 0x4ee09582450096 0xc1c007811d0771) (w 0xb1c0aa824d0fba 0x494095813b0c3a 0xcc01d804b07e6 0x4964f9804b82aa)))) (q (q (q (w 0x10140bc89f70889 0xc9c2d585bd0dd2 0xfb411886ed0eb6 0x9a426c84db0a32) (w 0x1bbc019806d02aa 0x4ae37586590dce 0xc9c3a3892d0dd1 0x14d414186ed0ab2)) (q (w 0x1bbc34486eb0256 0xfc4019806d02aa 0xb2415b412b8766 0x71c190831d02f2) (w 0x4b42ba819f008a 0x9a4137875b04c6 0x1acc32c86e706da 0x4b209dc10907e2))) (q (q (w 0x34409d412d8086 0x4ee0a281430196 0x16cc28287630f0e 0x16f420284450b6a) (w 0x1b9c036875b0b56 0x5de0bc83f10cb2 0x230421a852d0a95 0x1564140822f0efa)) (q (w 0x139428e8723102a 0x7cc13041cd82f2 0x425284e283ab 0xc9411782870996) (w 0xc8418e82810566 0x1d1c2f487870ab2 0x1140e3853b0a82 0x76c27281b70086)))))) (q (q (q (q (q (w 0x60bc81d703a6 0x344000812106ad 0x7340a281430196 0x1bac19386e902ee) (w 0xecc1b681550dde 0x196437381d700da 0xfc437686890d66 0x12c092812b03b6)) (q (w 0x1cac0e340018066 0xda41a6818c824b 0x414080801f03f2 0x8a43ee877d0996) (w 0x4070824d0456 0xfc401d84e50766 0x12c1f886f10096 0x48409681428003))) (q (q (w 0x3442af87f50e46 0x1cd413485590196 0x1b40aa8519050a 0x4ea095c2350d66) (w 0x166c28287630afa 0x15b419283fd0b46 0x6e446583a50742 0x1b9c036815509b6)) (q (w 0x4ac0eb86b30cb2 0x27cc1f8868907e2 0x4ae02580010066 0x10d429483a1097d) (w 0xc9437484310ae6 0x5c40bc82af056e 0x1140e38321063a 0x27406881b70086)))) (q (q (q (w 0x1e040a181451132 0x1c8c3a3857d0e72 0x4842ac855d0ac2 0x8d4095855f0502) (w 0x1b9c32c86b30d12 0x1b41f8836d02aa 0xcc025800113e6 0x4ae203892a8003)) (q (w 0x2096c1f9092d 0x402000c04b06c2 0x17bc007404b8172 0x1ec206413b8f6e) (w 0x1bd4223842f131e 0x87c37c817102f2 0x8bc3c581d103b6 0x253c28e86fd0efe))) (q (q (w 0x3541fa80f90316 0x3dc0cf81e900da 0x1b5c019826104c6 0x9d41f981190d8e) (w 0xc5400b407b8002 0x431080330d16 0x1f7448a813a802f 0x50c08484c481ef)) (q (w 0x8bc14085590e46 0x400b894701ee 0x148200bc03300da 0x1c8c2ac8281062a) (w 0x9a4036868b07ea 0x1ec31080170cfe 0x436b80330d8e 0x1ee3f5821e802f))))) (q (q (q (q (w 0x9d408c83cb04c1 0x5c0a6862107e6 0x16404540178002 0x432d801681ef) (w 0x1c8412989ea8003 0x9bc1c882830ab2 0x1bcc30781590b02 0x27b4324864302f2)) (q (w 0x18e427283f30c66 0x190c0bc85d0802f 0x98c0f4819f13da 0x1604307811904c2) (w 0x18ec319864b0732 0x4318801707e6 0xc4c04540178076 0x1f743e8813a8077))) (q (q (w 0x46447f40f9849a 0xe642c0860f07e6 0x3e607c863b0c96 0x5de06e80d9001d) (w 0x27640fc81ab092e 0x5c00080f88317 0x3e61f8863c802f 0x22ca00bc001002e)) (q (w 0x73627281b984a6 0xa1e272846d108d 0xa1c47a81cd0c91 0x28215bc0010567) (w 0x12f2050c57d0f4e 0x17641fc82c189a6 0xab41a780a10b36 0x10d424983230666)))) (q (q (q (w 0x190c15a81790eb2 0x8d41cc89ed0c72 0x139415b80a18c96 0x18cc31d86370c5e) (w 0x76c3238645050e 0x5c0e880010c62 0xade0bc88a6802f 0xb1e11a8399097d)) (q (w 0x230217fc2b50849 0x62c32443078a5a 0x3e400b80010c8a 0x9d430740178002) (w 0xace15986448317 0x7341c885810315 0x13e20c5c0010c92 0x27c48980d7007e))) (q (q (w 0x1ddc10e8a0b13e2 0x1924020864302f2 0x8d413f85590f2e 0x18c4322818b0c96) (w 0x18cc31b862f04d2 0x191a020c0010c76 0x431881db0566 0xa1c050804103a2)) (q (w 0x7440ed86450c8e 0x18bc31b86330082 0x431884e50c76 0x12343164041802e) (w 0x1a1411a86d28143 0x10400080f88317 0xace13a80168083 0x183c2c08a19115d)))))))) (q (q (q (q (q (q (q (w 0x10412684e50566 0x4f411342b38002 0x76c323811703da 0x18c425482b303a2) (w 0x1394020824d0002 0x207c11785d4822f 0x192c1cc860f02b2 0x408b863b04ea)) (q (w 0x407c8041002e 0x1060ac861a802f 0x600080170c7d 0x18d434d895508e1) (w 0x164c28287850eba 0x1d7450d40178b2e 0x1ec2a8819f0f0a 0x45e06a8179043e))) (q (q (w 0x16cc19287871285 0x10042c485c3054a 0x7a405384a30672 0xe5c1c98335022e) (w 0x3544b0837506ee 0x1a7434d8955002e 0x1a9c34f86ab07e2 0x18d435086990d46)) (q (w 0x434086a50cd2 0x29e00086a6802f 0x45e00088b70d55 0x5c08b84070d55) (w 0x22b208bc001014e 0x2384203898b0892 0xa9c33b413d880e 0xc7c17382af0b62)))) (q (q (q (w 0xa96195840712a2 0x71c1ba817112cd 0x16142bf85050f42 0x1aa44a9819f054a) (w 0x1a7406a8399027a 0x1aac34f840707e2 0x1a6c4aa81170d5a 0x18d434086690d42)) (q (w 0x5e05380170002 0x293208bc0010d55 0xfcc12289db0fba 0x5c053811706da) (w 0x1a741f8869e802f 0x185a000c001002e 0x1b43664017829e 0x45e100854c814f))) (q (q (w 0x4f61c083790201 0x216042807f062d 0x1394152c27111f1 0x600081630002) (w 0x982159c1631075 0xc560f685ef0f72 0xc5e13087b7023d 0xc9e0aa81530bf1)) (q (w 0xd360aa815b0be5 0x9843db89b70451 0x53c2f8434f83da 0x55c307435782a6) (w 0x1d420abc3570be6 0x1c2a1abc3d50656 0xea43694361856a 0xfc44b543698bfa))))) (q (q (q (q (w 0xf8c31643a58bae 0xf2e1f1861a8773 0xa540b08315069d 0xc56138824309ca) (w 0xff41b4832b0e61 0xeac30b434f87f6 0xf521b4c3e30d3e 0x1a7434d839b1086)) (q (w 0x18d419385f907e2 0xda434f81bd0002 0x13b44684315862a 0x1c5a1edc16106d3) (w 0xe6c0a986d106ae 0xfe627584e687cb 0x2922206c2b50e51 0x90c0374445880e))) (q (q (w 0x1c42238c1bd088a 0x54c23886cd06ae 0x9e418a888d0736 0x11c6011882c86af) (w 0xf92206c06d0819 0xd5c13c8315111a 0xf960f688a486af 0x3a170c2e10779)) (q (w 0x1d4a244c0e301ca 0x139a246c06d0656 0x3a24bc279062a 0x7b43ed82711302) (w 0x131607180e50953 0x1ac262824313b9 0xf921abc357092e 0x9cc29343e5837a)))) (q (q (q (w 0x131603686d0892f 0x97c11480ab10f9 0x276c13884dd84c2 0xd5c32484f183f2) (w 0x13b415943578486 0xd5c22286068567 0x182a288c3570c16 0xd5c0de851100de)) (q (w 0x1f7425443578486 0x12a61ab82491266 0x1c4c478834b139d 0x12a41f245118dde) (w 0x70a124c3570492 0xfc44e343578ef2 0x146613a8a0e8953 0x4c211cc4e90471))) (q (q (w 0x7b419b41318426 0x149e0fe8a12866f 0x1442294c00b1279 0x81c4644511801a) (w 0x110e20884428a6b 0x1bea29dc159103d 0x9f4273454b8492 0x152c37b84450dea)) (q (w 0x274432144458492 0x1600286b08a97 0x181a13ec27d0de9 0x3a2a6c6dd073e) (w 0x52c310455f83ee 0x15ce15788248297 0xf3a2bac9690c41 0x111401945898682)))))) (q (q (q (q (q (w 0x9843db85b8888b 0x3a405589a28b63 0x102c51787128b8f 0x174627384ed088a) (w 0x13c62e8824309e1 0x60c2e8c1ed044d 0x111427882430bab 0x13c60fd89e2888b)) (q (w 0x18d2318c32b1285 0xcda33fc327069a 0x1bce44183378812 0x139a395c18d1059) (w 0x1eb2398c44509de 0x1a6a3a9c1f701c6 0x63447d477992c2 0x19223c7c0d90efb))) (q (q (w 0x45430b47ad82aa 0x18d4007814f0de6 0x183c08a86f28f77 0x1eec0ac8155001e) (w 0x157e2af82608f77 0xa0a3dec1150c1d 0xf64436472f8e5e 0x1f461eb83d3066a)) (q (w 0x130200bc0170c69 0x38c47d44c18352 0x1fae0ae81368fb7 0x1fb60d381f704cd) (w 0x5c0ac81550c1d 0x1a6c0aa8638802f 0x1a940aa864282b3 0x207623380169023)))) (q (q (q (w 0x192a40fc1fb11cd 0xad4368482582aa 0x20a603888dc904f 0x1d4c007483b834a) (w 0x1fb63f6800e8ea7 0x7e413381a7066d 0x209e413870c866f 0x8bc12087610c01)) (q (w 0x14a44b587de907b 0x1bcc007878f107a 0x98413483370e56 0x111434f86ef03f2) (w 0x1f8e3f1855e8fbf 0x226a162c2d90589 0x1bcc00742d9816a 0xd1c10788bc8de7))) (q (q (w 0x1bce0fc86f304c2 0xf4447885a1001d 0x3b4305483d8e26 0x2f406c83750ef2) (w 0xfec2cd87a70dc2 0x9a429a80d90bae 0x273c2af8753001e 0x1f7c41e83d90e26)) (q (w 0x209c1b8455f888a 0x1d4c37083990e92 0xcd41e184630356 0x1c4c41e83d90abe) (w 0x1fb21e1c40b0fbe 0x1f7c38983c30982 0x1bcc3ef43c38816 0xf8c30b43c38786))))) (q (q (q (q (w 0x20143cc86ee8983 0x157e389840b0786 0x2182379c1d11065 0x21a4059800f00a6) (w 0x10242af83c3109a 0x2c405984a28e93 0x14c4b2806e8ea7 0x1f7e2af83c3001e)) (q (w 0xf0c3ef80ab0ef9 0x13402987c88efb 0x283411447c980aa 0x3c05880ab0166) (w 0xf0c3be84e70f92 0xf0e2af87490e62 0x1a7a1b1c3631125 0x20722afc63d02aa))) (q (q (w 0x1eea3a4c017022a 0x1aaa3bec67f0f1e 0x1df422283c30f5a 0xfa23bec4450786) (w 0x1fb438945dd8bba 0xcdc398877d1076 0xf0c22287490efa 0xf0e0718a02866f)) (q (w 0xe32222c9bd13b5 0x76c3ca477d805a 0x4c43af478f8eda 0x21bc2c3885e8263) (w 0x1d7e49787928b0f 0x4123cac1ab001d 0x1a0207fc0ff0412 0x2804340420981f6)))) (q (q (q (w 0x1eee31a89550d4a 0x1f7e01380230719 0x1a9a0acc1590d8d 0x1fb632286f702aa) (w 0x1c9a402c23b1239 0xfa2339c6730186 0x1b9240ec2a70552 0xc442ee48278abe)) (q (w 0x162a02ec05d080e 0xc4440d458b8616 0xa2c45945dd8616 0x109a145c4ed0b16) (w 0x1bb240dc1530186 0x1dc241dc6c50656 0x53431f483d8576 0x5e00b86a10c42))) (q (q (w 0x2172423c79f0281 0xcac323485f83c6 0x5c401748658c72 0x21f640d860090db) (w 0x21f243fc1491445 0x584511487d8002 0x106020869a910f 0x1df6416877d0e55)) (q (w 0x224630482330d25 0x236244dc0df06a9 0x394416489d830a 0x14c23348a1830e) (w 0x992233c9d91212 0x1dca451c269033e 0x6142194773857e 0xc2c01d48a7857e))))))) (q (q (q (q (q (q (w 0x22be06183c08077 0xa040e88269121d 0xc4418287c09167 0x1f4e11a87d2916b) (w 0x141a1b1c35f06c5 0xf860e383e103d2 0xef2464c40113f1 0x6ac244877d0562)) (q (w 0xfa4188830508c2 0x1bac02e881d06c6 0xd7c1b388bc8efb 0x20b4012808e919b) (w 0x2dc2ee83810e56 0x20741f5877d09ca 0x22f41f483130616 0x1bac02e88cd112a))) (q (q (w 0x74450e408f83f2 0xc14188858b08c2 0x1c2c0bc8692816f 0xfa41af88c68627) (w 0x1cda3bec8b50e57 0xa2c2b7473783e6 0xde4463428b8e56 0x9cc272828b0adf)) (q (w 0x22d4123806e8517 0xd7c1b388c480df 0x17440e85dd07d2 0x1f4c0d3846a8bbb) (w 0x230c2ce867103a2 0xcac21b89850bce 0x1ba42af85dd0dda 0x1a7c11a805d0dca)))) (q (q (q (w 0x1a2436286eb07b2 0x7442ad446b8de2 0x21fe139887f136a 0x10dc43f887d0ce1) (w 0x1ba427385dd0dda 0x11ac31e805d0dca 0x1b1437583eb07b2 0xf82235c6f10d12)) (q (w 0x5e431e855f00da 0x22d42308671033e 0xd8c1f48311060a 0x207402e86e50dd2) (w 0x1b14375869f046a 0x11ac27286f10d12 0x1b4092842087c3 0x1184338819f02f2))) (q (q (w 0xfa41888305116a 0x1ba41b184370802 0x17437685870c7a 0x13941f084ed103a) (w 0x1b1437586f108d6 0x10d448c41258d12 0x1174245853d0802 0xc14188830b016e)) (q (w 0xfb426c87c4816f 0x76c31e855f00da 0x13a405b430b8d3e 0x19c40bc830b0dda) (w 0x1ba439583d9116a 0x1b14375805d0dca 0x223205bc1250d12 0x19c440d86ed0516))))) (q (q (q (q (w 0x18f430086e50efa 0x1a2409280b70aca 0x1b1437583eb07b2 0x174037808e816f) (w 0x2dc46683e9116a 0x22d433882490dd6 0x2dc46686e507d2 0x1e7c1e0405d8dd6)) (q (w 0x23e459828480df 0x1a2a05bc8250df9 0x14c4ec41259026 0x259411440539212) (w 0x8c0e7424983da 0xa2e0fb8225001e 0x2882185c1cb0065 0x4c4319431183a2))) (q (q (w 0x1b4394413193f6 0xfa606d850887c3 0x1a3a1f5c7a306ed 0x11ae36d8643129e) (w 0x122e0e484d10395 0x18ec3438a010db5 0x133e27484ce89a3 0x15c218fc573063d)) (q (w 0x11fa1d1c3a3074e 0x166c2e283fd0602 0x13143244301865a 0x14263e68950874f) (w 0x1b422afc1e30e2d 0x15ce1f18565930a 0x249a2c3c80d0289 0x27402180190326)))) (q (q (q (w 0x5140a181c50386 0x215a00cc7630a0a 0x1684490404389d2 0x67422145a18016) (w 0xa1400c82828887 0x2640a040198ac6 0x1bba04cc0bf01e6 0x177631580bf8232)) (q (w 0x5b2338c24f092d 0x1d1437086d100da 0x19f438b89ab0722 0x7440ef81e500fe) (w 0x192402d824f0ce2 0x2e42fa46718c56 0x182c2ee862b0ce2 0x5243248153029e))) (q (q (w 0x4fa2eec7ad0d56 0x177437d45f58102 0x4a619581288bbb 0xa1414081910eb5) (w 0x7dc05582668323 0xc5618a86a083ef 0x79a338c11b07e5 0x26441bb41e78f22)) (q (w 0xb7e16f84c88e57 0xf52104c0af0411 0x179418e477d82a2 0xddc44583208bcb) (w 0x147428f87a10f0a 0x50a3cfc3f501aa 0xc0c1b547ad8212 0xf641fe480d88ba)))))) (q (q (q (q (q (w 0x30c0a8879a9027 0x19ce0a88672903b 0x1a6a412c1db1185 0x3141b9418b8316) (w 0x5444254857873e 0x1d8c140877b10fb 0x127a3bdc1510ac6 0x243a43fc20f0402)) (q (w 0x222e0d381e104e2 0x93c2ff894b0dad 0x5240358271052a 0x1ac27348959472) (w 0x9d40ea86e09167 0x135414044838906 0xec445ac5a30ac6 0x120c30e48cd87f6))) (q (q (w 0x2cc1e4834891a3 0x45c13084a30bc6 0x101c27385e383e6 0x234246cc06b0dba) (w 0xf2436a48e784de 0x7cc430886b093e 0x23642f18409034e 0x23c60ed881c91db)) (q (w 0x862253c4a70cdd 0x1db42ac879703d6 0x2406035897491f7 0x152627c854911f5) (w 0x13440a1810d08f5 0x225435886570c76 0x187413584f50d0e 0x8c42a085030906)))) (q (q (q (w 0x76c3c781c50f8a 0x225432b86d90d3a 0x19bc3438179082e 0xf8c40d86c284d7) (w 0x58c31d861d0bfe 0x9ac48086d702c2 0x9ae253866f0d0e 0x11ee36d88d90dc1)) (q (w 0x4c4037426b84d6 0x129e34388950c76 0x11ea268c24f04d5 0x11ee337868702f2) (w 0x1b0a27ac1310439 0x19bc268847b094e 0x13d2268c26b045e 0x542a444f58aaa))) (q (q (w 0x86410e803f013e 0x1e5c23d878f0382 0x76c3b685590e8e 0x9ac11784d10d3a) (w 0x225435886570cde 0x69c04740158d0e 0x1b8447688b2807f 0x66c2924015802a)) (q (w 0x1ec439e8852811f 0x66e25888950d3a 0x9ae00a81e30dbd 0x11ee44a88e70505) (w 0x1b7a268c3e311a1 0x97a292c01503ca 0x151a2a4c2610b32 0x27c0f584050ad2))))) (q (q (q (q (w 0x5e410c821d0842 0x1e5c36e84850a8f 0x238451e44858e42 0x15a62248407109e) (w 0x1b542b485470db5 0x1b743908797086a 0x1a7444a88530ab2 0x139a2b4c2750c3a)) (q (w 0x8cc2ff85998002 0x1ac343869d0ad2 0x6f400a86df0dc2 0x69c36e456984e2) (w 0xe444a686d68e7b 0x1ac44a87b10996 0x1b7c0f1848a9167 0xcc36e81a7002a))) (q (q (w 0x101c08b45698ad2 0x83c36e86e10ad2 0x1ce42eb84be822f 0x1fa408481410a3a) (w 0x8bc31d81630262 0x1ac44a82970526 0xa5e3718117086a 0x225442984850ab1)) (q (w 0x1a7421a86e10d0e 0x66c468448591a2 0x7cc242419b886a 0x1b8c370819b094a) (w 0x1cf4487419b8f62 0x45c14b819b0066 0x158c4608284852f 0x151c0f585b50a8a)))) (q (q (q (w 0x5e410e8219013e 0xa14183840483d7 0x1e5c3ae85590842 0x195c36c81eb0aa2) (w 0x272a0f5c179112a 0x18742c5830785d6 0x132c45988f50002 0x1e0400a86df00d6)) (q (w 0x100421085b30daa 0x9e40bc81bd0b22 0x7ac11782330bfe 0x1b8421a82970f96) (w 0x13d20f5c687002a 0xa4c2da822f04aa 0x7ac200869d0842 0x1b8403584ad0b22))) (q (q (w 0x1a1c0bc8117086a 0x1b7400a82970f96 0x26d420488b683d7 0xa5c22381eb0066) (w 0x45c37080150dbe 0x97c0d3840883d7 0x99212ac1f3116e 0x67c36a8461079a)) (q (w 0x10842da85050382 0x22dc46384010812 0x954337817903e6 0x1b8434384470f96) (w 0x121c0e88117086a 0x95600a86df03d6 0x5436f81e50335 0x97a0cdc25503d6))))))))) (q (q (q (q (q (q (q (q (w 0x66c01981f30e7a 0x1b6a08bc6e1022e 0x9ac08b86e10806 0x15643a384690dba) (w 0x19bc0e8868708f6 0x66e292869d04d6 0x4c20f5c4d107f9 0x87c11782558566)) (q (w 0x5436f86870432 0x124c19181ea84cb 0x1b7c03588950b46 0x7ae0cd8117002a) (w 0x132425588590925 0x1874429822f0f62 0x1ac44a869d0906 0x45c00a86df0dc2))) (q (q (w 0x9ae0f585630336 0x225410a83c10c75 0x5412a86de842b 0x95412784a684ab) (w 0x9943618215043a 0x1554135868702f2 0x7ae36b81eb0ec6 0x1b6c42e887b0db9)) (q (w 0x1b7c370806b03d6 0x7ae0cd8117002a 0x124c199887b0915 0x1b8408b895d034e) (w 0x5436f819b00d6 0x15c200ac1eb0cde 0x1fba08bc393072e 0x2640cc8013036a)))) (q (q (q (w 0x6660a280f5050a 0x1f8a0cdc2070451 0x1bb20dac5350302 0x46c37641eb823a) (w 0x6040da81eb001e 0x6d44168716836b 0x6660cc8280836b 0x6d401187db0b8d)) (q (w 0x694026825c83d7 0x88c01181eb001e 0x7ae10381b50442 0x88c0f587650e21) (w 0x7ae1138245036a 0x1aa40a687270505 0x9a441981d104e2 0x1e4431481090c8e))) (q (q (w 0x2f413381eb0302 0xa2a0f5c1b503ee 0x7ac11281cf00e2 0x13414541eb836a) (w 0x97c1318225039e 0x1be20dac1b503d6 0x102442641cf82aa 0x69c3fe81830cf2)) (q (w 0x69c38841eb834a 0xc9c35041b5836a 0x7060ed81c0842b 0x2392110c5010921) (w 0x69c46e42238606 0x8861108a26844b 0x76c4c280190b45 0x20e43bb422780da))))) (q (q (q (q (w 0x5443264255846a 0x1e9c151425d8466 0x54c4b5884484c7 0x21e04385f484cb) (w 0xfd2135c2330439 0xf5a145c0d507d6 0xf8214bc3d30fee 0x1812193c2b502a6)) (q (w 0xcce32186f502a6 0x180c31f81510429 0x123436842158cfe 0x1aa42ed828287c3) (w 0x41f880e887d7 0xf043e6898c8807 0x11a6036864288c3 0x11ee08e811512f5))) (q (q (w 0x120e0f685ef09b9 0x172242c24304e2 0x110a243c4e51382 0x82c16c42cf859e) (w 0x7e4434884d0632 0x18a411c862c8633 0x76c1038275041e 0x67c13481710e5e)) (q (w 0x124606483748473 0x15c3e844938736 0x9d405e800f0082 0x12141c582070fba) (w 0x1b4c36386c30732 0x242441784e709d2 0x9144ed40418f72 0x1b32020c041094f)))) (q (q (q (w 0xcdc18c84c9880e 0x1b4c3638041094e 0xdc2020c4e709d2 0x9d423344a7866a) (w 0x17f4120853b0c36 0x1b1c36183990082 0x1a6c27384e90da6 0x46436244d1890a)) (q (w 0x186c26889db0fd2 0x1042fe82410a76 0x1a6c36386c30732 0x139c27486d3090a) (w 0x205c1a086c48083 0x1040fc80e5045a 0x1b141a0899489a3 0x119c13480ed07b2))) (q (q (w 0xea4120853b0c36 0x17f226ec4850d36 0x10426884dd0562 0x139c27486c70da6) (w 0x2cc3f48a088083 0xac41644d1917a 0x9423844dd805a 0x42419a884088e3)) (q (w 0xe7c10587e9117a 0x102421884c30da6 0x1b0c41680bd137a 0x17f4242869b02a2) (w 0x13d608487e88987 0x1db42ac872310fa 0x54426187650066 0x3942fe86c30c72)))))) (q (q (q (q (q (w 0x8bc26e882d01ba 0x1a6c367847113b6 0x23240e044c3890a 0x2594105819f10d2) (w 0x1a6c36586d3086e 0x1b3c4ed8247090a 0x61c0c0803302e2 0x1cc2261c0410986)) (q (w 0x2852280c2470082 0x7e428082290986 0x149426488688a4b 0xa0c37980328993) (w 0x5043918559144e 0x1e4430d8639029a 0x7e40fb82670212 0x7de05e84850d36))) (q (q (w 0x9a40fb81eb0319 0x140411486cf0986 0x16c402084c903f2 0x130c0fc85010452) (w 0x1ff410385b08083 0x130c0fc8041105a 0x8a410389088083 0x104273418d83f2)) (q (w 0x5360a686448083 0x1d3a0fbc25913d1 0x1b400c42598732 0x129e15a84a68987) (w 0x1baa264c2b50f3d 0x82c45e84e70792 0x8a2280c7131212 0x5443eb41eb83d6)))) (q (q (q (w 0x2284035854d0c8a 0x1344204800f066a 0x1c543038869117a 0x91410585010d4e) (w 0x4240f58243048e 0x242402989d90a92 0x216424740538e26 0x1cbc0e881db0e22)) (q (w 0x1bac1e9814d10aa 0x20bc0cf80570806 0x60c214811d0066 0xcfc2048347001e) (w 0x276c11481710c4e 0x1a9c3758869117a 0x83c10388e304ea 0x1c4c029826904e2))) (q (q (w 0xd1c1a080e880a7 0x53628381c681d3 0x53c37b415180da 0x4640c1c6450c4e) (w 0x60a0f5c6eb04c2 0x60e3f681eb04e6 0x16220f5c00d0a51 0x13ac23b424387e2)) (q (w 0x10a6153883c8807 0x23a1b1c2a906c5 0x5940c8408f8822 0x3c607882648323) (w 0x72a113c155044d 0x12c419b41cb834e 0x38e07185a084cb 0x248c1c782bf0811))))) (q (q (q (q (w 0x5405e83f10682 0x14c38988b10282 0xecc25443378306 0x13464a686f688ef) (w 0x227401945018722 0x744267871103b6 0x149615a86cc899f 0x1c24251833506ee)) (q (w 0x35428084cf0812 0x8d438a8477002a 0x166c1418281045e 0x147439187a10ab2) (w 0x9bc3398607066e 0x1c4c35386270d22 0x464084818300a6 0x1bac08e811b001e))) (q (q (w 0x25141c88402899f 0x42419b851d0f42 0xcd446345018e26 0x47408d800f0a02) (w 0x140626787130dd6 0x103e1b9840f0979 0x134438a83990ded 0x1c8c2cd86270a02)) (q (w 0x4640848183066e 0x1bac08e811b001e 0x14a613882608a03 0x3a29ac2e70e39) (w 0x161a2a2c5a5113a 0x60c053877f1146 0x14c34880d50a02 0x263c18680428a8f)))) (q (q (q (w 0x12ec1ce8440861b 0x64426a840f0b7a 0x8d41408a070b2a 0x35420b830d0e2a) (w 0x1c4435387010d22 0x14743d0878b0e72 0xa2a186c7230ab2 0x1c2425183350a4a)) (q (w 0x1c4c0a2830d0812 0x14c34880d50306 0x76c0e981d703a2 0xc3605386a70a8e) (w 0xe76391859b09a1 0x1a4428085290619 0x1c8c458430d80a6 0x202c2ac80a3081f))) (q (q (w 0x1c54313823510a6 0x35438988b704ea 0x5f2220c2690d76 0x202c10f85330462) (w 0xf408580a309f2 0x156439187971162 0x440e8877f0506 0x189c1a3800f0a8a)) (q (w 0x60c1078275093e 0x1aec32f80d50dd6 0x99c0d2826104d2 0xcc02986910a02) (w 0x1c4c20b86a7061a 0x22c411a844c8217 0x22dc313810d0e2a 0x3c00882750882))))))) (q (q (q (q (q (q (w 0x42c20484a3068e 0x1bac0c187130d4e 0x140413381a504c2 0xc3401980530d22) (w 0x1a44280826104e2 0x19d43b9410b80a6 0x47408d800f0952 0x139c44684eb0a52)) (q (w 0x1bac491840907e2 0x15c2d2410d8e26 0x1bac389875704ce 0xe441ce4057821a) (w 0x189c00784a9066e 0x42408e81190236 0x1bac348818300ae 0x1c4c029810b002a))) (q (q (w 0x3ec1d886f680af 0xe443a288eb0e2a 0xf441ec83670ebe 0x60c02b84cf1092) (w 0x248c20483f10d22 0x1bac1a0849f094a 0x1c4c029810b002a 0x15b448940578c8a)) (q (w 0xe641d8409b8136 0x42e284814481f7 0x2062086c5cb0c65 0x6fc503417d81aa) (w 0x14e0fc80528307 0x6fe15a84ff1285 0x180a186c2b508c1 0x254a0a5c1570296)))) (q (q (q (w 0x3c0d487c30586 0xdfc19e88a70e86 0x6a64278407068a 0x1a22161c47306d5) (w 0x128a19bc6010186 0xdfe1a2836b83fa 0x1ab21cec55b0d35 0x43432540b7816e)) (q (w 0x1aa411a8718821b 0xcac30d44418d26 0x15643fc825e889b 0x191c03686ce899f) (w 0x138611d84e089a3 0x168c28287cf0385 0xcc4bd806d069e 0x5240ef816103ca))) (q (q (w 0x83c14981d1052a 0xd3e36284ad0416 0xd3a27fc5cf0dd5 0xa5432d83f102c6) (w 0x18f410584e5041e 0x1cdc078434f87e2 0xcc24686ec81e3 0x25ec0b0888706d2)) (q (w 0x30c1d4827101e2 0x1a24378860102a6 0x3c6272863d0d8a 0xfc4078856f0805) (w 0x9c418b40f18cb6 0x117c0f9849f068a 0xd3c07883f109ca 0x216042874481e3))))) (q (q (q (q (w 0x4f6103820d0279 0x3f423782f50109 0x218450881a70202 0xfc410582111306) (w 0x21600081e3090e 0x127c1a2813d062d 0x2161f881f3010a 0xc5c103820d0205)) (q (w 0x127c1bc8381068a 0x20c27f83f103e6 0x21600083f1010a 0x40d481a70915) (w 0xd140fa4085810a 0xfc404286ea8203 0x2161f8800109fe 0xcc130806d0f59))) (q (q (w 0x1d8c140803f04d2 0xfec34f85a30ac6 0x196c4f983a503e6 0x3c410480f9002e) (w 0x1bac1f8897b010a 0x81c265408587e2 0x7cc463831706f2 0x139404284ad0202)) (q (w 0x4ac3f2408587e2 0x147c29f81c702e2 0x85431e806d0286 0x69c00780010066) (w 0x97c0848111033e 0x27cc13a87b704c2 0x15c04280f107e2 0x1b4362408583e6)))) (q (q (q (w 0xcc18a863d029a 0x924233819f0302 0x1214158821507e2 0x81c1168171045e) (w 0x2140f783810452 0xd141148207062e 0x2140f783f10702 0x82c278813a81e3)) (q (w 0x7bc078887f093e 0xad41b84085810a 0xf4c1a583d681e3 0x87c3ce837681f3) (w 0x4ae1b086ce8203 0x4ee34780d50c85 0x4f6354832b0d35 0xbbc1c485b907a1))) (q (q (w 0x21412183411152 0x5864ff8a06829b 0xc6c17d829d0aed 0x25144b9813a8353) (w 0xdc42a5837306e2 0x26b43da80f083eb 0xffc194841a841b 0x55c31f424987f6)) (q (w 0xbd612782908563 0x90430a84850c2d 0x1d5c02e43178476 0x2c042896e8653) (w 0xc5e18b85f08697 0xd3e38981f300ad 0x64e0ce81930841 0xe221b0c4070ea5)))))) (q (q (q (q (q (w 0xda6042833d075a 0xae44cb891b11b5 0xbf21bcc407010a 0x74404942fd80be) (w 0xfc41a0882a8127 0xf1c46386ac8703 0x1a021d2c3cf07b2 0xcd41d6c28b105a)) (q (w 0xb9c2fc8001074a 0x1cc0198a050aae 0x147c39187850b36 0x18d4011805f0286) (w 0x1de434d86a50d3a 0x9c4af869f0702 0xdbc1fd43a5804a 0x15f43b1859b028a))) (q (q (w 0xb9c1ec83210b0a 0xdbe19a83d707a2 0xe6c2fc85c10001 0x17e403980008807) (w 0xeb41b784030e52 0x8c02f83a50212 0x1de434d869d0c6a 0x9c4af869f0702)) (q (w 0x28a1d2c6a1004a 0xcd40a38101008a 0x1a041eb80d502f2 0xc8417384710232) (w 0x165c2c987630f0a 0x1a74008869900be 0x8bc0b040118702 0xe441fb81051286)))) (q (q (q (w 0x1a0406a817906ea 0xcc0008011105a 0x854039869b0ef2 0xe940a486a1002e) (w 0x18d434f83810d3a 0x6c013895f0d4a 0x4602f8023004a 0x960268113001d)) (q (w 0x1d4013c77510d5 0x144089c01100eb 0x51e008802507ae 0x5e419180930389) (w 0x14143c280331286 0x165c2c98071006a 0x3541458377042a 0x1a02024c04900be))) (q (q (w 0x1a6c3bc80491106 0xdec20b836d0c6a 0xcd41a3800f00a2 0x960088025028e) (w 0x20bc34080170515 0x1441eb83350ef2 0xdb431a805f009e 0x960898025082e)) (q (w 0x44012804d0f31 0x134338800e804b 0x1c401340498022 0x166c41b85f90002) (w 0x13e35080110e46 0x51434080bd0319 0xf8c027407187ea 0x185c00b804900e2))))) (q (q (q (q (w 0x94350863500be 0x9d40f3402586da 0x3a012c0250022 0x1a94203880705e2) (w 0x280a012c011004a 0x248c00780ad06c2 0x1a740088407100e 0x2ac48f4049804a)) (q (w 0xfc4008804d001e 0x124012869d0682 0x1d5c02880748093 0x44012869d0092) (w 0xfc404286ee8023 0x12613881d4804b 0xab2027c27111e5 0xd3a038c8d7132e))) (q (q (w 0xe641b840758396 0x14e02986ee8127 0x17b2056c1cf0c8d 0x5c11c411388b2) (w 0x99c0d28033114a 0x174427586170962 0x1e320a3c5170f6e 0x1d243de847b089a)) (q (w 0x188427581470212 0xa405e84e90c52 0x51e2e885170452 0x51c33c88bf0c55) (w 0x51e2e885170452 0x18aa0b0c4eb002d 0x13941ec89710ed2 0x21ac31341cf8c42)))) (q (q (q (w 0x9841348a270066 0x13ac30b84e90c52 0x79c3ba862a83cf 0x73c1fe85a30ac6) (w 0x13ac00b800b0c42 0x79e2268628839f 0x73e0e7862109d2 0x73e0e7811b0c3d)) (q (w 0x8e630f83410c55 0xefa1b6c1850b81 0x1b406a842703ba 0x186430886230c1e) (w 0x18a40a386150c42 0xdee275861709d2 0xdec019836d0c4d 0x3c275861b002e))) (q (q (w 0x73e11c861d039e 0x166c18d887507f9 0xddc2c987a70f0a 0x183c1cb839301aa) (w 0x18643118017041a 0x18a419582b5066a 0x51c30a84eb09d2 0x186c11c861d0c42)) (q (w 0x183a0a3c1cf0c4a 0x18aa0e7c1091162 0xa220a3c147118e 0x18ac30f81ab1102) (w 0xbbc30f420d8c4e 0xdb60a382398c4e 0xdee0e881db0615 0x51e0a3836d0419)))))))) (q (q (q (q (q (q (w 0x25940ff81a700ad 0x179c30d436d828e 0x185c0a3822f0c42 0x18a41b6803309d6) (w 0xe96275801709d2 0x18721d6c247028d 0xa041218559081e 0xeb430a84db0c56)) (q (w 0x8bc27586170c1e 0x25c41e98109028e 0xe941ec84e50c42 0xdb401943a582c2) (w 0xb9c30d85e500da 0x188422683a50c1e 0x58427a84e90c52 0x8e41064147828e))) (q (q (w 0x836454806a82c3 0x8e611782d90141 0x8e216cc7530091 0x5c07d4239828e) (w 0xd1430e862d0c42 0x2d424e84a5028e 0x25ec16c86170472 0x106a11cc36b05e2)) (q (w 0xdc43bb82c90322 0x2694130833503d2 0xe6427286190c46 0x73c0a3862d0c42) (w 0x158c3b185550f4e 0x1d342f085d904d2 0x28407d84bd0e76 0x185c00b84450c2a)))) (q (q (q (w 0x13b40b08239001e 0x51c31686210732 0x107415785148323 0x1ddc1b882c702e2) (w 0x15743cb87a70e72 0xe6427686170ab2 0x73e0a3862d0c42 0xb1c20e82cd011d)) (q (w 0x1e9c39c877706e2 0x168c2cd859d0aaa 0xa1413684df07f6 0x185405081cf0502) (w 0x126c0f48335088a 0xe640c884a5093a 0x11d40a3862d0c22 0x3c30b8621002e))) (q (q (w 0x64627681610472 0x21bc0e7c3410c3d 0x6460c8826d80d6 0x51c11789db0141) (w 0xb260b08239001e 0x79c21a88250065 0x51c0c3842f0832 0x9e431080170c52)) (q (w 0x270c2528868859b 0x51c31682cd0c4a 0x157439c81910c52 0x8e400780170502) (w 0xb36164827902c2 0x184c3ef87650dd5 0x5e41c8806b138a 0x12fc16384a502e2))))) (q (q (q (q (w 0x139421b89c30fa6 0x1ce40c886290c5a 0x188400b82810aba 0x9e40b08239001e) (w 0x51c16686150592 0xe6444d806a859b 0x79c1ff83910aea 0x15843c082cd0c4a)) (q (w 0x139431080170502 0x8e400781470c5a 0xb2413c819102c2 0xb3601489388593) (w 0x3a16cc1d10f7d 0xdae0b08239088a 0x5c05081e71185 0x18a421b82790c42))) (q (q (w 0x1d21b6c1470c5a 0xdac039836d03a2 0x58411c800f0322 0x6160c289b086d7) (w 0x8e4007836b0c4a 0xdae0a3819102c2 0x1f4c2e484d9130d 0x3c222861502f2)) (q (w 0x76c16481610472 0x18a421b836b0066 0xb260a3862d0322 0x256a0c3c1871361) (w 0x84424e436b83fe 0x13cc2f881030406 0x10b41aa84350c3a 0x5c400f802d0ba6)))) (q (q (q (w 0xdac30a862d09ca 0xb2431282cd030e 0x58411c800f0322 0xb2431289b1028e) (w 0x26c20c3c191028e 0x58411c800f005a 0x1232164c191028e 0x3fc307814901aa)) (q (w 0x13cc30d83990be2 0x10cc49881710c3a 0x10d416488bb0ba6 0x188416686290c5a) (w 0x6440c2861309ca 0x51c0b08239001e 0x61c30b84850c2a 0x58411c800f0496))) (q (q (w 0x5e43b28612830b 0x164c3ae84230c4e 0x17c40ab874a830f 0x18b40f380df062e) (w 0xdd20f3c629028e 0xe6430d82b5030e 0x61e0a3862d086e 0x2f40c381e700d5)) (q (w 0x962017c629005e 0x12cc26984d70e7e 0xe643148625086e 0x11340c3c1470c5a) (w 0x9b40c3862083cf 0x6443148185089a 0x61c13641858c42 0x8400f844d0866)))))) (q (q (q (q (q (w 0x6443148621030a 0x6160b08239001e 0x139400e81cf071d 0x7ac1b282e08323) (w 0xd141a5838501b6 0x51c2728191001e 0x84162419182c2 0xb8c22941918322)) (q (w 0x92e2c681848473 0x64212cc1fd00ad 0x9940c741918496 0x10c40c3424b803e) (w 0x8423a844d0472 0x9b60a3861d003e 0x51c117822b0141 0x7c00e882c8457))) (q (q (w 0x176416083c6858b 0x170c2d987210f02 0x18544f086130c36 0x18741cc801b058a) (w 0x8ac00b81470c5a 0x9b431484ed0c2e 0x61420081910c42 0x189200dc01f003a)) (q (w 0x6e0c2801b0b1a 0x61400ec40704b1 0x8ae0b0801b001e 0x1554142818307e9) (w 0x18820c1c5630ec6 0x18b425e826d8732 0xda160c1470c3a 0x17840c1861501b2)))) (q (q (q (w 0x7ac25280170582 0x6c00781910c3a 0xde30b860f02c2 0x5c16081830bc1) (w 0x7ae30786170c3a 0x183c30b80170305 0x165c13689448583 0x18b424f83350582)) (q (w 0x129430e860f028e 0xf1a0f5c19103d6 0x1e043108017134a 0x2c405a85950aa6) (w 0x26bc30a81eb03d2 0x18b4272860f006e 0x3c0c8861d028e 0x188201bc1610036))) (q (q (w 0xdc276862903ce 0xde0c8861d0456 0xa9c1f787690c3d 0xdc0b0800f0552) (w 0x92a01bc01b09ca 0x139401b8621003a 0x3c0a381850c5a 0x79a00ec1610036)) (q (w 0x64430e8185080e 0x185c31084ed0c52 0x18b418b87610142 0x8bc0b0801b001e) (w 0x3c12c801d028e 0x12ca00dc1610036 0xf64254801d8722 0x13942668243001e))))) (q (w 0x187c0b081470c5a 0xc5c1578758806f 0xe443a2802f02f2 0x12a41c088170c26) (w 0x6c31684e508aa 0x51c27784850c2a 0xd040c284070c4a 0x37))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14966702233),(2,188030850195478),(3,14647012050793696149510),(8,8966176086144683466816),(10,14362787926),(11,12886179873),(12,71946493676246668789299004826024402958),(13,2865976552353439007960885024592642108021284892),(14,65588690335122859691311184),(18,1827031),(19,8966176061952877478022),(25,1425454),(27,42706378522499383175444992360146665500),(29,995408228329308296),(31,11806974649298175066144),(32,133605562441806),(33,1121528813870252208),(36,16309035162),(37,7969822190145430036630),(39,16309035178),(41,15705260215),(43,1917106),(46,133605495619799),(53,17248731222),(55,195611453197918226425913270294),(56,1094503917571219660),(58,11812593806),(59,100059182391311),(61,16624574905800796888285198),(66,16309280983),(67,8117508748120295710868),(70,747778653110495542407445430310),(71,33853797224871843596697634),(73,12618117935304398225478),(75,1598832846251032610),(76,708186330525489717430808944659),(77,30226244885683271100686357),(80,9150404801458388541468),(81,297265614764982278),(82,378348000310943754),(83,128646014820367),(84,136905507037415),(86,131948912058401),(87,1116992773347090489),(91,136352327729185),(93,73752592536779443454320793),(95,16241631387),(113,8486502191233452327059),(116,8966104024149914738822),(117,117659959230615),(118,4464548965583463874585),(120,12618036865563303231567),(123,7674566196924746129544),(124,73148203427459771806204050),(125,36574286124867380379582496),(127,972865490711134344),(128,26297162157928486757777430),(133,279803768244540444497489870862),(134,1116998272918429726),(135,34155733432787282182930464),(137,529884280459922632698105167897),(139,123314123386405015691821122),(146,100059920646177),(148,34155733468823776454246414),(149,1080990361923018823),(150,133602944950422),(152,117659959230487),(157,1035927976699158551),(158,1080969470195408960),(163,141303955554332),(165,85772107784223),(166,8966176086696251818199),(168,3610464523623315241312299130290207),(171,85772108308513),(172,12885540897),(176,141297714290716),(182,279803768576640410459081924622),(183,1819509227992186914),(187,100615582834826),(189,129205234016395),(190,103366957998188231465033759),(191,10847144912192706764806),(193,130869429999517199419834399),(194,1157558710064873500),(195,636373724228067227829048836124),(196,8523413684433464967302),(197,1116998272918601785),(198,133602944958614),(201,1612345298024603689),(202,8523395679382683443335),(204,239478555724302879372056982676053456799775627191435274),(205,103916131205270),(209,163830185680906),(212,826974172819597133426425659462),(218,131953677688944),(219,19948530528354027813552134),(220,1153058410113728665),(223,31435871731116696058249230),(224,11142342363015744405542),(229,129204428857486),(230,1121529912845074585),(231,1094492921112264732),(234,16308994202),(238,3579060206902842753046),(250,12618608874393092939858),(251,986392234055557275),(260,1116998272919207993),(262,9482626371765335547990),(266,12886147105),(272,279807093454649707523289243680),(273,923349534779752584),(274,132506923163790),(275,18777373921610477701906416211834716191),(284,136355549880457),(286,133605361008787),(289,1094495670428688586),(292,1010265461218782103974638534688),(298,36572404367797585294180384),(302,2398324455051618361358),(305,15237447501882203758617),(306,8486502173637977514081),(309,11437274089914821189654),(317,106393478558004242907856928),(318,17248862304),(323,1085496717779509424),(324,1157554312287314059),(325,26297162157928485549760526),(331,8191340769209178357914),(332,1153027619828392096),(337,12618009843415447429145),(338,140750441676953),(344,85772107784222),(345,132504104665241),(347,108202698242195238399959087),(353,1080993118353572044),(355,113643491624268673533354039),(357,1085496717511073962),(358,127008760848519),(359,36271648864106050285305890),(361,1094495120404390089),(362,8191349782456284315798),(363,1094502817254269082),(364,129204361674801),(366,136355549880529),(367,9445854496201488539832),(370,72846304000435343800713352),(372,181424519471114),(376,133605831172243),(377,8634076146574324023500),(378,869298093987987609),(379,106114818744474),(382,129204360634383),(383,13208332681419566997542),(384,15200626076826045120544),(387,8670969634721743085725),(389,96768432914478),(390,255041945144283810672975011862),(392,53497882315201062444982294),(393,8855473083357954695207),(394,1004408282301333551),(396,1094498968896454839),(399,827011049595584393299989028878),(403,255044967790932804961032200217),(404,1094496219915960474),(408,11142045110595588571147),(409,126454038577185),(411,981884784525697047),(412,185823102918674),(421,1094501167717859475),(422,83569393803297),(423,234),(426,8523395679932774531207),(427,14508844018487257410519054),(432,1094503917570711699),(433,1035949974918717653),(436,1094492921246458006),(439,302207132565909233254675094136168426758158),(444,8966176092743297212554),(445,765690009562390577),(447,133605831139475),(448,1094495120403849351),(453,12282175638),(462,475403131077349805912721063968),(465,123314123386405014953541657),(467,16240730127),(469,14698340509),(472,36574286124867380446691360),(475,67128042189048957477225389354087792654),(476,1116978477548707933),(480,10551893420373096783894),(481,8966104026351018393747),(483,12987052816778924843040),(485,85768417288270),(490,86441406191725022686732313),(493,132504104698013),(494,123314123386407213708361757),(496,599197134747592859232894181398),(498,126456186724399),(500,8966117537701803794579),(501,96722920871102612439957536),(502,279807093454708262015361998880),(506,10551929453568162258958),(508,16711925953),(514,2900067),(518,255042247670909137507758366745),(522,15771844654),(531,279803768724178316658479456278),(532,999917328266371207),(533,255041945181199821217651351566),(542,299613227610234533880162254882),(544,9150666030035837517881),(545,36271648864101102482980898),(549,3579060207452397232153),(551,129199260655659),(554,77682450086326070702104711),(559,140750441652377),(560,23879015370789649801011222),(564,1035883994690215951),(565,569517102317698549896393785358),(571,9187573043827760636039),(572,29319402748838783467339798),(577,12617973943),(578,1581239),(580,118209782145162),(582,279803768576604364068803043350),(584,12617969311017995788313),(585,12618009843414642122777),(586,121510599155912),(587,106115221553309),(595,12618523262569463603279),(596,1094495120471548039),(601,36574175471427285001371728),(608,864776896872423488),(609,71946493708433412669367604883407241247),(610,133044061331471),(611,1094503916765634699),(612,36890539555393089097514834859869331470),(614,1094496769940209811),(615,15200918850933193375776),(616,131948911910927),(622,133604018937991),(624,299615645461932311582196629529),(633,4464580488031405129753),(635,3689578522514846662674),(636,14942159955973048975366),(637,15089733908562725388294),(638,1842027226129039394),(641,3514655),(642,3547439),(643,91582698169463164836765710),(645,3449113),(646,3514649),(647,3547417),(648,133055806881931),(649,85767141990461),(652,1286291),(656,1116998272918749241),(657,999919527894007947),(659,9482720957803475165331),(660,12953469082),(661,136354006221005),(662,3187043),(663,14206428078128464511811598),(664,3186983),(666,12323339334091253866566),(667,3350827),(668,10551974489564368805902),(669,436897546729095197),(671,3481903),(673,34155991687194967395319822),(676,128655478374574),(677,126449676247070),(679,2548015),(682,3547447),(683,3579060201952221806617),(687,133052786663536),(689,3547457),(690,12987597761130265280544),(691,891425040207164604959716343846),(693,2908499),(694,14942313105852063088706),(696,15052993570294320398402),(697,12987597761130264789021),(698,1116978479696125980),(701,11843201539279130247199),(702,3383631),(704,436897546729029661),(705,98416425255046),(707,14508844018487257410486286),(711,1392794),(716,17181294745),(719,2941281),(723,34156139261156903793066016),(726,16712081630),(727,2941263),(731,12617728147),(733,2434166482744992868098160277864488),(735,8966203116541158547657),(736,129204361674887),(737,108202661326189092844003375),(742,1121528814205984976),(743,16443596975),(746,127005942538415),(747,136353804386393),(750,1982497),(751,8670969634721743126733),(753,133605831205078),(754,24181431311140196295327758),(756,3416445),(757,23879015370781403396653070),(792,100949475365906288218857486),(806,16926990841650492131713038),(822,1360184397399375886),(825,2398346975798534291481),(826,136355549880537),(827,74962367014719950362837190),(829,3689546996767699255306),(910,12322934001327489499206),(911,14832836817),(912,3383655),(913,3383583),(914,2629919),(916,26599578080260235488075790),(917,1364638521352568854),(918,1117019159009239136),(919,19647258394225192691089440),(921,2941215),(922,19647110820264355939139598),(924,3449209),(925,36574286084320138514333728),(928,1117012018828288152),(929,1094503917638443206),(930,119311441690777),(931,3383599),(936,1292586425275514912),(937,133605830647955),(938,3088695),(939,1094495120404332698),(940,36573843430029008950460454),(941,15089887047995372142626),(942,3481959),(945,3547423),(946,129204361674894),(947,11142297321521979711530),(948,1094496770007457939),(949,240186664156269352916145717279),(950,11806425149669892284448),(951,4464530948985931104288),(952,8191322754810400415879),(954,133602676392070),(955,11437526296992653131814),(956,1035945574924869696),(957,130872787406022754229805081),(958,86441406191734919298015257),(959,19647258394216945615552526),(960,3514721),(961,2892097),(962,3481935),(963,3514703),(964,24181431311148993462222862),(965,3449143),(966,29319845686869884500394006),(967,34154552733070276633559054),(968,10537361542),(969,1094495120471548102),(970,129204093075590),(971,3383607),(973,19647073926779507122053142),(976,3449175),(977,2810143),(978,1292581477405999126),(979,3383639),(980,999920078253408331),(981,2547999),(983,2810191),(985,1117010367546597430),(986,2892119),(987,12617924747),(988,14698111110),(989,569510453225519528251844984854),(992,129758144315567),(993,1094504467595583658),(994,19647258394225192422604814),(995,1508759207657734176),(996,9482711950601267404939),(1001,1042418959786412277015595376678),(1002,14508844000472858901004302),(1004,12617965738),(1007,999917878961627271),(1008,3481969),(1010,1035947773276839975),(1011,67103316034431699526033558),(1012,1515674),(1013,6936682921528952782988),(1014,15705047073),(1016,13872496542762679066649),(1017,1117021363333701687),(1018,19647258394225192691040270),(1021,1116976274834137143),(1023,13872496542762075086873),(1024,13208332681418425950255),(1025,6442835983),(1026,571996609764109550677863374870),(1028,13872496541113814548536),(1030,1062978719844090065),(1031,13208413754460270772294),(1032,1035933474257379361),(1033,1585388571379499040),(1034,3449191),(1035,999917328870465671),(1037,279803768724178321057532600345),(1038,2398324453952576544793),(1039,1094498968963309715),(1040,13872496542762007986201),(1041,121510733349021),(1043,14631305249),(1044,132502896590987),(1046,133602945056918),(1048,8966117539351138853014),(1049,792729753094414482),(1050,8966135555399117086874),(1051,12986944727638752886809),(1053,131956025860177),(1055,1292581477406097430),(1056,26599578134303431016529942),(1057,1292586425544015904),(1059,16926990787607296603275286),(1060,999919527894032538),(1061,10551929440923711389721),(1063,1099011915513651410),(1064,16926990841650492131688462),(1065,1441187618644819997),(1067,12618117929806504124441),(1068,16174973137),(1069,29319698144468883111936022),(1071,1153054011261788335),(1073,29319698112917294823981070),(1074,131947905556510),(1075,7933050323380293140618),(1076,134156727894199),(1077,129204563075226),(1078,7305586271207541497895),(1079,16309305554),(1080,70730536269184798213693594),(1081,6789122479188201341063),(1083,29319698112943136233275424),(1084,1292563883072307222),(1086,10551929459065653248025),(1088,1094503917571096746),(1090,29319698112917294823981078),(1092,13577312604388730871887),(1093,132506923311279),(1094,16175055041),(1095,26599578080260235488083990),(1096,8855256894083166642233),(1097,8486502191785355919560),(1098,14362001441),(1099,3514711),(1100,12987052816778052313120),(1103,120406926311558),(1104,1094501717473943687),(1106,1035929081647349934),(1107,1040455773166362759),(1108,999917878962176135),(1109,133606435250386),(1110,1044962122311057582),(1111,86441110935733452277014553),(1112,10551929453568162258970),(1114,1589834994254544928),(1115,16712098018),(1116,963853889651286094),(1118,134156727763127),(1119,136905506832567),(1120,14315123796898765725730),(1122,16376553682),(1123,16712098002),(1125,14905419607257471377442),(1126,36573585126072380780118048),(1127,1153054011328954543),(1129,132506722107585),(1130,1094504467595583690),(1133,127008761258150),(1134,132502896590990),(1135,1585331396774920224),(1136,1085496717980950733),(1140,129205234163866),(1141,136903762043084),(1143,1292586425275121693),(1144,34154552728566677006180377),(1146,136903761952921),(1147,100059182276633),(1148,1153027620096704665),(1150,1153058410113728695),(1151,12617965722),(1153,10551785325185745502233),(1154,1067475172176052429),(1155,999917328870719511),(1157,133603280502931),(1158,1020159310901253465836785958944),(1161,27112398866),(1163,8006855301971831169081),(1166,571996609764109550677930729494),(1169,1094498968963571890),(1170,133605831172311),(1172,11946639421),(1178,127008760782983),(1179,8523395679932774949014),(1181,1035927976296177703),(1184,129207784546474),(1185,12322888959833724805134),(1186,12617969311018801094687),(1190,1585320401054203933),(1191,26296202859679909463449614),(1192,12322934001327489499150),(1193,131957167767722),(1194,105557411618831),(1195,133052786663488),(1196,824256600088977543),(1197,133605830893746),(1199,1094503917571063974),(1201,1094503917638443174),(1202,1515690),(1204,9150287705671201398812),(1206,9150634525731852050582),(1210,140750441873568),(1211,122608499900576),(1213,14631010397),(1214,67103352950441142543122578),(1218,12987016787981905813536),(1220,26599578134329822517215302),(1222,12322780866295170981919),(1226,999920078253867165),(1228,133051108237399),(1231,129207784521867),(1232,15772475422),(1234,999914576467411037),(1236,10551893420373029634070),(1238,12987016787981637378080),(1242,129205234172079),(1243,981870491076845706),(1246,133605830893751),(1247,8191340776356541243546),(1248,17181663447),(1250,1099011914909573335),(1253,999920078253801629),(1254,1157554312018534570),(1255,1058467972921311371),(1258,12282314906),(1261,133603012305031),(1264,132502896558222),(1266,1040432681274720431),(1268,986385087162826907),(1270,1892382),(1271,1094495120404078731),(1274,1035927975088218151),(1277,963870386016215063),(1278,69518842685763405895426071),(1281,1094495120403939478),(1282,100949106358957323512569887),(1283,11437373169657520111647),(1288,118207768879242),(1291,11843201538727830872090),(1295,15772016794),(1296,23878056036510077672480790),(1299,11806425149670160719904),(1303,131957167767727),(1304,123616834470143395398746146),(1305,6936696433977169445003),(1311,14942313113000029519938)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570493 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbac00d823d001d 0x58430f803708b6 0x51c3168625086e 0x614203818700d6) (w 0x189c23a861b0656 0xfa4035401b8c42 0x13941c8839912d2 0x133a017c1470c5a)) (q (w 0x5440a1819f0e46 0x634084860f00da 0x7e4114822f0082 0x20b40b881810c26) (w 0x13b430b801709ca 0x184a01bc01b0c52 0x101c3b28625064e 0x15d430780410c4e))) (q (q (w 0x8c06e861d0be2 0x139401b84890052 0x5843108185028e 0x7ec2038056806f) (w 0x139401b800f04ca 0x18840c281470c5a 0x13b400b403782c2 0x25ea05ac01b0c52)) (q (w 0x12941d883d90ed2 0x139401780b3093e 0xdc05086210c5a 0x18a42768617028e) (w 0x136c39d40b38036 0x284310862d0762 0x13b430b8147006e 0x127c252801b0c52)))) (q (q (q (w 0xe441cc820c82a3 0x18b40a8818189ca 0x25120a8c1470c42 0x183c30e81830b2e) (w 0x28430a861f0682 0x13b430b8147006e 0x61619a801b0c52 0x61e1cc81cf00d5)) (q (w 0x2cc0078151030a 0x51c0b086210c5a 0x61c31640b3816a 0x237a0c2c1470c42) (w 0xa0439d85610f02 0x1884316826104d2 0x185c0a380370142 0x61400d862909da))) (q (q (w 0xec20c2c0b3016a 0x2694252800f005e 0x2cc0c2849f02a2 0x18840b0862d09ca) (w 0x185c0a380370142 0x2d400d862909da 0x158c486401b83e6 0x18aa017c5970f4e)) (q (w 0x1e0c4d6401b8036 0x13c20540378eda 0x69c0e581e112a6 0x180c27986fc8143) (w 0x9444640b38d16 0x51e262864c816b 0x1c5c38d83a907c1 0x13b427585dd0df6))))) (q (q (q (q (w 0x121434a80c3052a 0x12140a3869482a3 0x13142c341478292 0x7440b0c58f033e) (w 0x8ec38d84eb0526 0x30c0a88149028e 0x19240f486950cfa 0x51e24281ff0402)) (q (w 0x3a0a8c3991299 0x5840d580bd10e6 0xa440e8858f0e26 0x51c30585dd02c6) (w 0x7fc10086490cfa 0x50a0a3c1f10406 0xabc4364161898a 0x155c510807d0106))) (q (q (w 0x1b4437d81d10c16 0x437089fb01d6 0x25dc01282930292 0x804324867d09ca) (w 0x96c084848503fe 0x1f60a386ef0f72 0x139a041c1630c15 0x19d4218407d80fa)) (q (w 0x3f4083802b0052 0x8ec43c402b8062 0x182c075c0c31206 0x254c38d840b0056) (w 0x1f427684eb051e 0x7fc32481e90d2a 0x96c08484850406 0x46431587b90e26)))) (q (q (q (w 0x20a015c1470dde 0xa4c275871b01d6 0x464315802b0522 0x7fc0a381090dde) (w 0x1a540f486490402 0x15cc38b402b890a 0x166c27685dd0df6 0x15cc37d407d8e46)) (q (w 0x20e391859b0bba 0x982075c0b50dc1 0x2fe0158273017e 0x52407581510df5) (w 0x9c4041871711f2 0x18ac391859b0e36 0x2fc315807d017e 0x20e0b182a480fb))) (q (q (w 0x1f433e85dd02c1 0x1f4084852880fb 0x20a03ec6490056 0x123203ec07d09d6) (w 0x1b4437086fb1332 0x30c27584e7004a 0x20e30584850d2a 0xd64197832d0135)) (q (w 0x1fc41fd83ff01e6 0x193437d823b0752 0x166c041871b0476 0x147439187390a16) (w 0x1c1435f80c3028a 0x192430584850d2a 0x20e33e871700fa 0x192430581530df5)))))) (q (q (q (q (q (w 0xe9c03e80830137 0x9cc1ed40838cfa 0x3ae4cc80ea817f 0x1b843b183d50c91) (w 0xf8c1fd80b50b46 0x20c30586fb01d6 0x1f633e807d0136 0x1b42041c11905ed)) (q (w 0xac041862b00fa 0x1354076402b8dde 0x9041d4876f0762 0xac355860b02b6) (w 0x1b843be864880fb 0x19f427489c10da2 0xfb204dc02b0d56 0x2d651386d109b2))) (q (q (w 0x158c3b1809b0e2e 0x56c33e83fb0b46 0x19f204dc02b0d56 0xac355815b016a) (w 0x2d42d68716816b 0x159438b40b58ac6 0xfc405a85a30b5a 0x56c04d89990dc2)) (q (w 0x1c6c01586ab0c16 0x135c110409b80fa 0xac355815b09b6 0x10a05ac6d10cfa) (w 0x10c419181710622 0x166c157844707fe 0xc9c39187290e1a 0xe6c062877d00da)))) (q (q (q (w 0x13a44e086e10c92 0x19f436880b50e2e 0x182c01586ab02b6 0x1bbc03e871b0136) (w 0xf8c11340438df6 0x1bec38286bf0cc6 0x1b4433e802b0d56 0xf643d4895080fb)) (q (w 0x1b426182270b0a 0x1f431581190da2 0x1c1435f86630dde 0x10c00085dd0df6) (w 0x19f401586ab03b6 0x1b8406a852e80fb 0xf5c34a834302f2 0x19f4005811b04ca))) (q (q (w 0x10c00085dd0df6 0x118c0cf870d0dde 0x3fa04dc7130816 0xa5c07c815d0e8a) (w 0x2d602180310002 0x138c14084b507f5 0x9bc2f485590b36 0x18ac28d872307c6)) (q (w 0x2d408481190286 0x1174232809b001e 0x1aac2ee86fb133e 0x19f4368806d0056) (w 0x1bbc389840b11c2 0x1b8204dc07d0e2e 0x17ac15782b50fce 0x42ee8109079a))))) (q (q (q (q (w 0x1c3433e806d0086 0x1bbc389840b11c2 0x2d6173807d0e2e 0x10c00780010ee1) (w 0xaec433889281d7 0x10c000874501d6 0x1ebc07840eb801e 0xad41cc836f140a)) (q (w 0x10f420f40f980da 0xff420283a1064a 0x13f451f852d0492 0x75c46588c11132) (w 0x15f4261859b03a6 0x1afc33183210b0a 0x1aac2ee86fb0e0a 0x51e33e806d0056))) (q (q (w 0x51a075c34301d5 0xe1c15783210b5e 0x3e4370874501d6 0x26c17382ef016a) (w 0x10c00085dd0df6 0x1c3433e86d100da 0x1bbc389840b11c2 0xdd204dc07d0e2e)) (q (w 0x267a05ac2b50732 0x36c00780eb85de 0x1e8405a86e101be 0x26c05e83c10a3a) (w 0x1bec021870d0816 0x1b4438986ef0bba 0x23c25d409b8cfa 0xa0414284d503a6)))) (q (q (q (w 0x105c03e8663046a 0x156428e87390136 0xf04391859b1132 0x177436886fb0cfa) (w 0x3a07cc02b0d56 0x37406c80e10a22 0x405e80f90d2a 0xe2c34a40d98086)) (q (w 0x37606c804301f2 0x2332070c38b0085 0xb2a07cc2350ede 0xae400782ad0356) (w 0xe341aa83430676 0x1bec07c83910712 0x1c4c02180010bba 0x1b8401586ab0dde))) (q (q (w 0x364070869501aa 0x26c06e807d0e2e 0xf643e3831c8057 0x26e1eb83d105ce) (w 0xb9c2cd8813079d 0x4240a185e50e46 0x1664021409b8136 0x1c5c015871b09d2)) (q (w 0x12dc2dd402b80fa 0x1922021c19d05a2 0x6942c7402b8056 0x1ee4377407d8056) (w 0x1d9203ec00900fa 0x21aa06cc0290046 0x36400785830156 0x1f6015807d0e26))))))) (q (q (q (q (q (q (w 0x124206ec23b0439 0x93411440e1873e 0x27a4100886a81f3 0x1c4c37789b5034e) (w 0xcac2af41478056 0x43c38b415b8056 0x177401581e312ae 0x56c134814703a2)) (q (w 0x1702087c6d1028e 0x14743c5821f02e2 0x7b434a80d51162 0x7a43dc81090bba) (w 0x23a40d3864904be 0x1bbc0158713021e 0x1c6c1d9810282b7 0x7c40e82550c16))) (q (q (w 0xac4ab85c102e2 0x1f40e887130bba 0x7b44b282030d2a 0x7a4324815b0dc2) (w 0x43c474825f0f72 0x1bbc389802b034e 0x2792015c6fb028e 0x19a40d381ed12ca)) (q (w 0xd7c24f407d890a 0x257c015410386ce 0x51e1a68602821f 0x5320adc9230055) (w 0x814041415d80e2 0x23120b0c1470bf2 0x55c0b0860b0682 0x10dc05941618c06)))) (q (q (q (w 0x1bf449d86f50df2 0x616246812a8167 0x5cc50381970389 0x147c29f851d0f16) (w 0x61e251802a82e7 0x61a0c8c3350e55 0x1c4a0c3c3350802 0x3400580570eea)) (q (w 0x6761a5802a832f 0x1d4c24e820f1215 0x13041fd41a583fa 0x31409685f88397) (w 0x4b6042869d017a 0x4b442d82250279 0x1a741f987790022 0x5c31a80850d42))) (q (q (w 0xc54353807d0066 0xe6447e86ac80fb 0x1a74272807d0722 0x17e2096c0850d42) (w 0xe641cd86ad039a 0x1a7435081cd8722 0x42450f41cf810a 0x213c25782ac83cf)) (q (w 0x1de409e833510be 0x79c44788851082 0x7ae042869d09ca 0xf04391859b0395) (w 0x73c34d81eb0066 0x1a9c096868101aa 0x1a7431a80170d42 0x2354352412d810a))))) (q (q (q (q (w 0x17e4354832708da 0x18d40198001091a 0x1a6c04286a10d3a 0x4f40f182868397) (w 0xbac0e581e7110a 0x1f434080d50d3e 0x214350812d0d3a 0x73400b86350d4e)) (q (w 0x1f6042869d0d42 0x1ea042c1230149 0x1ee0b3816902ca 0x25d2091c7c30055) (w 0xaa096c25109d6 0x7bc01541698682 0x7360f9802a8397 0xaa0e7c4ad0055))) (q (q (w 0x127c01541eb893a 0x7be250802a83db 0xaa0f8c4070055 0x126401541f38eea) (w 0x7ee19e802a83f3 0xaa100c33f0055 0x12ac0154205868e 0x7f60fe802a841b)) (q (w 0xaa110c7570055 0x21bc0154227906a 0x8f6416802a8457 0xaa125c8bf0055) (w 0x16fc01542559156 0x9b63a1802a84b3 0xaa137c8d50055 0x23f401542878f26)))) (q (q (q (w 0xa4e266802a851f 0xaa14bc6770055 0x22dc01542a5924a 0xae64ad802a8553) (w 0xaa15dc4a90055 0x276c01542c1938a 0xb26434802a858b 0xaa168c8bd0055)) (q (w 0x27bc01542e1918e 0xbde22a802a85c7 0xaa16bc2d70055 0x280c01542d385a6) (w 0xc5e4de802a8623 0xaa18ec5270055 0x220401542f185e2 0xcbe3b4802a865b))) (q (q (w 0xaa19dc81f0055 0x174015433d8786 0xcfe450802a80bb 0xaa121c2430055) (w 0x1f4c01541d583aa 0xd162f1802a8683 0xaa1a3c9630055 0x63401540418082)) (q (w 0xd2e23b802a831b 0xaa074c0e90055 0x534015434d89ba 0xca6194802a829b) (w 0xaa1acc37f0055 0x124015435f86f2 0x13e027802a8093 0xaa1b0c3610055)))))) (q (q (q (q (q (w 0x44015407180e2 0x9e013802a8023 0xaa1b2c4c70055 0xda4015436b9062) (w 0xc6618c802a86d3 0xaa1b6c3810055 0x57401541038206 0x6960d2802a82bb)) (q (w 0xaa0dcc1b90055 0x2a4015407d80fa 0x2a60fc825e8057 0x7e623f82cf08f9) (w 0x18ca167c32b10ed 0xe6c3a8436f829e 0xdbc345437987aa 0x1dc0b6436f8c2a))) (q (q (w 0x77c34986670d0a 0x54092868103ca 0x52408383910e8a 0x1a020b6c68b03a2) (w 0x2e40b641e5824a 0x524045809100b6 0xa440f2408b86de 0x4ce1b781490266)) (q (w 0x1a24148812f137d 0xab4092835d0d02 0x524099810705b6 0x206040836f061e) (w 0x21c097c27703c9 0xdbc0a481070e3e 0x22c04080890172 0x1faa040c36f0292)))) (q (q (q (w 0x125a043c36f04ee 0x494340808700f2 0x8c1b7800f0156 0x1e6040814901fa) (w 0x13407783290271 0x1e4006805900a2 0xdbc0a480fd0046 0x93c1b780b90102)) (q (w 0xdba011c1250d02 0x208c3444079825e 0x206011803506de 0xbd2043c0b906dd) (w 0x21c040813f00fe 0x8c03c81250d02 0xdba011c36f0292 0x79401184e508be))) (q (q (w 0x8c47b85f68047 0x1a0410481988047 0x1fe0f88a2e80f3 0x76421d81750a85) (w 0x21e13981d48103 0xe12044c4a50975 0x20fc0a2408b87e2 0x96c22b81ea81df)) (q (w 0xf8c195878c81fb 0x8c1de85cd0d26 0x2f406f868b0c66 0x1a1420482bf071e) (w 0xaac48282eb0606 0x42412182a5054e 0x265430a82bb07a2 0xbca092c169004a))))) (q (q (q (q (w 0x23bc1e0412f83e2 0x102406c86850cce 0xa9401180bd025e 0x944ca86150722) (w 0x49434581690c66 0x1dc2f5412f8576 0x1a1417987650cce 0x494097838f055e)) (q (w 0x90c17380230c66 0x205c1b683d10212 0x3a092c02502d2 0xf4402a8125065e) (w 0x1560b480250486 0xafc33385c10811 0x8c157812900ee 0x205c3c689070d0a))) (q (q (w 0xa4c08e800f0c66 0x9424a83290212 0xcac1ec82a502d2 0xe4434280550d16) (w 0x12cc34741258046 0xcac1ec869100e2 0xa9c1c886850d16 0x4941d7869700aa)) (q (w 0x234c03c41258d26 0x17dc0a08145007a 0xc444758745017a 0x1a341e2830505ae) (w 0x158c38f86830c9e 0xfec2d1850f0ec6 0xf641c880230d16 0x1e6092863300aa)))) (q (q (q (w 0x205c03b89e10ccd 0x424007814306da 0x1e419482930a46 0x5a401281250c66) (w 0x1a2c1fd85a30ec6 0x1541ec83910046 0x4964e7800e80f3 0x1e41b582bb0156)) (q (w 0xe8a055c169004a 0xc94034806309f6 0x166c18d832107f6 0x18e28f87230f0a) (w 0x18c1e080270ccd 0x8c341864f0d1a 0x2f4157805507b2 0x25417382870d0a))) (q (q (w 0x3c31980db0bee 0xdac055822105de 0x1a2c03c82bb004a 0x22e436340558d22) (w 0x1e60d981a280c7 0x39c0af82771465 0x39c05c84850012 0x25608a84850012)) (q (w 0x172055c8eb12f9 0x32406e412987ce 0x37612382c48193 0x12097c98d0d5d) (w 0x4ba099c6b101aa 0x1e1c31b829d0536 0x57e0aa86b48273 0x8920b6c02507e5)))))))) (q (q (q (q (q (q (q (w 0xa6c0bac28b00be 0x5a412a41a3853e 0x1ac40ecc6b30367 0x1aec30c814f0346) (w 0x76435d41a38d6a 0x17ec276845e83b3 0x7960aa81530d32 0x7940ec81750d61)) (q (w 0xa7c14d86b50346 0x1e1409741758d76 0xab41b3815c8347 0x7c412c88e10582) (w 0x164a0aec6bb0d66 0x1ac406a80050346 0xa6c0ba866b02ba 0x4920aec637053a))) (q (q (w 0x5a41b582bb01b6 0xe441d485fb0d66 0x1ad427486c109ca 0x8ac22d858e824b) (w 0x1acc0b481190442 0x1a64092853b0c32 0x1aca092c6b509da 0x4960928409054a)) (q (w 0x5e413f82d90cd5 0xa6c21284d502e2 0x176425e86bb0542 0x164c3d385630eba) (w 0x1ac41cc83710b2e 0x1b0435a8235024a 0xa6c27684e90d32 0x4960ae86b9053e)))) (q (q (q (w 0x107c1918435119d 0x164c3c2875d0636 0xa7414d80d5000a 0x1ae435881250542) (w 0xbf4212417582ba 0x164c3c2875d0642 0x68e150829d0536 0x5d635781750c6d)) (q (w 0x4940ba802509cd 0x22621a8088824b 0xa8421281390b65 0x49433581790536) (w 0x2002092c15d0d72 0x18da09cc2a10536 0x1e220aec69902be 0x67c357806d0656))) (q (q (w 0x1ad435e829d12a6 0x7c409286bd03b6 0x19ac35d86370d32 0x8c40d8867a82bf) (w 0x1d9c0ae82850506 0x4e42da85630a0a 0x194c35b815f0d72 0x1af434c81db0006)) (q (w 0x1ad2001c66b024a 0x11820afc7870e3a 0x17ec09886b502a6 0xa7414d80010c6e) (w 0xfe436041758cd6 0xa6c19589890732 0x5d435a829f053a 0x1af435786b10006))))) (q (q (q (q (w 0x1ae2001c213024a 0x205409c86bb04aa 0x5a435a871d0afe 0x1af414e829b0d66) (w 0x19ac3578003024a 0xa7c14d80928007 0x42c10b803e8127 0xfe402f869902ba)) (q (w 0x158c31b80030eca 0x1af414e871d0b0a 0x1aec0b8829b024a 0x205440784250d82) (w 0x9435a871d0afe 0x1ae4150829d0536 0x4e635781250d7a 0x1af414e829b02bd))) (q (q (w 0x18da0aec6af024a 0xc842bf87a10266 0xc14e876500be 0x10940b881390d5e) (w 0xa6c150815d0b66 0x1fa099c6bb0d72 0x4cc35d8003024a 0x4960e580568007)) (q (w 0x17ec36080bd01f1 0x1e841cd8399000a 0x1c74195857f1312 0x1a0c14f829d0536) (w 0x72c35786b10006 0x1af435a80030d06 0x1a0c0b4824a800b 0xcb207cc0050006)))) (q (q (q (w 0xcec00782e305de 0x1ae40ca86bb03e2 0x205407c86c1101e 0xa7414d871d0afe) (w 0x1ad400186830542 0x140b480250d7a 0x237433540058d5e 0x1342f5806d01f3)) (q (w 0x1414e829b0212 0x121434c863702aa 0x4ce35a80030d06 0x2f4028846101f1) (w 0x55409983110442 0x1a6414e829b0c6e 0x1ad40018683090a 0x3e635782e3000a))) (q (q (w 0xc341811b0679 0x4e6072823c8267 0xc341800f102e 0x4cc07c8169004a) (w 0x24c3da83c681f3 0x5762d680048267 0x42fd80c508c1 0x1abc14e829b0cd6)) (q (w 0x1ae40d180f0818b 0xa7c147802b0722 0x3e435880030d06 0x314357800509d2) (w 0x121434c815502ba 0x18dc35a80030d06 0x161a780f90d62 0x1a0c242802f0d31)))))) (q (q (q (q (q (w 0x24c09983990006 0x1ae40d186ae805f 0xbc11785d5024a 0x3e4358809302aa) (w 0x121434c86b50c6e 0x19aa001c0030d06 0x164c3c28003025e 0x1ac414e829b0126)) (q (w 0xe35a863701f2 0x1acc00180050d81 0x161a482548007 0x752017c2750b6d) (w 0x3941c6409384ea 0x3c1a680dd0bae 0x223c31e40c58722 0x225c25381ec81e3))) (q (q (w 0x5c421285b30416 0xad407880bd045a 0x7c437484e700d6 0xb140e583190802) (w 0x104242821500a6 0x7441ab406b82da 0x13bc31e848f00da 0x1d0410584e701fa)) (q (w 0xe341c7835d12da 0x31403580e5067e 0x42410a816d0082 0x3741a682c5033e) (w 0x14c0d38033001e 0x3c1628245090a 0x31613a87d880d7 0x45408c811100d6)))) (q (q (q (w 0x17f443e86c280d7 0x3e619283fc81e3 0x27d207ec18f0ec9 0x2240f5411188d2) (w 0x5c402b81f1068e 0x1ce410d821d03d2 0xafc44f40898f16 0x5a4188838f0162)) (q (w 0x2c601286eb00ae 0x941568071126d 0x1ce425c86f0825f 0x2034184808d0a7a) (w 0x7ac23684a504de 0xcc15481cd052e 0xe44004835f114e 0x5c41368435126a))) (q (q (w 0x25040cf810f003e 0x5a40f8835500e2 0x7e01282bf071e 0x1c409781fb0711) (w 0xd643ca408d804a 0x7c400f808d1282 0x5ac17f865c811b 0xe641ff412f82ca)) (q (w 0x5760f388b08267 0x57e10d87ab0281 0x7c01482bf021d 0x23e0e9808e803f) (w 0x1aa2056c0ad0d51 0x7c44a9410f83be 0x53c37c41758356 0xec20c7c6290c8e))))) (q (q (q (q (w 0x1c6437c823b02a6 0x6561ec8391075e 0x68e32381530df1 0x7cc2db820f03d9) (w 0x81408d800d0016 0x7963aa84bc83b3 0x3220f5c0db05a9 0x76437641f382f2)) (q (w 0x81606d838883f7 0x13e2003c003000d 0xc27d420b8006 0x85e001856c8427) (w 0x28fa112c0030ae1 0xc1ee422b8006 0x6de00181b6845b 0x62051c0030145))) (q (q (w 0xc1d140198006 0x6660018198847b 0x130a08bc003022d 0xc12442478006) (w 0xe00180428493 0x1c42021c2ed0a45 0x7f415f800f02ea 0xdf402186ec8497)) (q (w 0x92c13340438e8a 0x5a404587b905c6 0x3407380430dda 0x3a006c485004a) (w 0x36006804383f6 0x1bb43dc82e304cd 0xd8c1f7408b8086 0x5a43dc83d11092)))) (q (q (q (w 0x10c37681fd012a 0x36012800d0116 0x3437687b90621 0x88c01d8242801b) (w 0xaec1b6874502c6 0x940b4838f0042 0xaec1c8894c8043 0x1c8c2cd86f9001a)) (q (w 0x1a4c01086091206 0x1be2010c00d090a 0x504391859b129a 0x63c1c88021017a) (w 0x24314811f0576 0x86084800d0016 0x191c01081190dd9 0x15540f4821a8043))) (q (q (w 0x10e25285a303da 0x68c11d819507f6 0x182432386f90e32 0x37c1ec84950156) (w 0xf444248391017a 0x5a415d83d70622 0x3400580210dda 0x2e01284850d26)) (q (w 0x66429c803d0281 0x168c2b187630a1e 0x1a4c30483fb0ff6 0x39406f83d90156) (w 0xc441e88849017a 0x5a401286610e06 0x55415d839103b2 0x3cc09383fa801b))))))) (q (q (q (q (q (q (w 0x1474391850b0b36 0x8cc06186731206 0x110429d402182aa 0x18a401086090696) (w 0x1aa400681090232 0xaec1c886f90016 0x5a440b81390d26 0x163a005c647004a)) (q (w 0x2c3dc800f05c6 0xd12005c6ed03b2 0x121418a400d804a 0x22e1f8836a8043) (w 0xa04ac14b0561 0x54c1bc40038822 0x47e1cd83268157 0x6da093c16907a1))) (q (q (w 0xf407a80990026 0x3d60f882b88027 0x26a087c1e3021d 0xe6c39441398656) (w 0x30c0af414b856a 0x6560f1803282bf 0x3fa0afc23b02bd 0x21a0d1c0df0062)) (q (w 0x55c31e80878232 0x584300415782a6 0x9cc4da415782ae 0x55c04a86f703be) (w 0x7fc04186e482c3 0x52413b829102ae 0x4dc10187b683b3 0x3a02cc27700b2)))) (q (q (q (w 0xbe3c88059005e 0x24ec3b3854f0439 0x67c0d6801f0dea 0x8ec0178009009e) (w 0x744242812d0dfa 0x180c019863f0186 0x8c0ab816103b2 0x22b2017c149090a)) (q (w 0xbc04a413783e2 0x55e06f8872805f 0x55c007811500b1 0xbc0a4824f0172) (w 0x8440ab40598a32 0x5a408d800f03da 0x27b402481cd0512 0x9c414a834f0c7a))) (q (q (w 0x4560178149049e 0x1524508808d04f9 0x4540a781cd0f6e 0xa4414a81df0036) (w 0x52402c824f04e2 0x1d14045402f805e 0x5a4482874480b3 0x2c208ac0250116)) (q (w 0xbc10a40b1811a 0x1bd20b0c1490346 0x81c09f41a39022 0x16c0a480b902ae) (w 0xbc0b080170e8a 0xbc00b87450252 0x4a6017821502c2 0xca06dc0db0339))))) (q (q (q (q (w 0x14407b41579052 0x208c007803505a6 0x49c110884903d6 0x524012811902d2) (w 0xbc00b82150252 0xba2017c02f104e 0x39a003c0070af2 0x10c07d405186b2)) (q (w 0x134c3ff404387f6 0xf243f484ca81cf 0x3de27282e1039e 0x942eb816d0722) (w 0x87c0f481868253 0xca0b0c1790b86 0x79c01941878782 0x77e1ea884b03b3))) (q (q (w 0x1c3c0ef82b50f49 0xb420f1c6d30c96 0x215c41084a5066a 0x72c3bd85970bc2) (w 0xeac1dc41e78482 0x77c391859b07f6 0x94371864b0da6 0x77e0b681290e2a)) (q (w 0x24a408984d301d9 0x4a429d861d0232 0x1a7412081cb02da 0x44e0ef8025090a) (w 0x1dbc07684d501f5 0x46450f40ed8482 0x8403e81eb8066 0x5b4242812901da)))) (q (q (q (w 0x3b2010c11303be 0x8435381fb8252 0x8624281df0226 0x9436b81e70c7d) (w 0x121401086a10dfa 0x98a010c485042a 0xfec021859b066a 0x44e0ae80328087)) (q (w 0x572009c1510025 0x520efc03f0e4a 0x79e34b802503f6 0x1d20fdc1f10019) (w 0x17c019832b021e 0xad40a5840d0896 0x1a140f381fb0d1e 0x9401080150c66))) (q (q (w 0x1d601086910252 0x4a40fd80ed03c5 0x840128131002a 0x4642068414821f) (w 0x32203ec07d0d4a 0x72428e81710f16 0x7260d381e102ba 0x166c04181510c49)) (q (w 0x47c235872303d2 0x20e00a806d07aa 0x1ca42cd89ad0255 0x5740e4805f0e46) (w 0x1f404180330142 0x1f601280150476 0x140c3c0801307e9 0x7cc42385530a1a)))))) (q (q (q (q (q (w 0x1b2c32a823b13ea 0x1b3c39c88088027 0xcc0ae81c90a3a 0x1f434d86cb0026) (w 0x43c0fd81e30476 0x5b409880150252 0x4e03a8021004a 0x166c2ec80e707f5)) (q (w 0x26842a584930f4e 0x5409480130c96 0x4e03a8021004a 0xa8c3ff835b0109) (w 0x143444b85d901e6 0x86c01e85530f2e 0x15c0f4815f10a2 0x4a438a823b0086))) (q (q (w 0x840128131002a 0x4c322801300ea 0x10e0ae81868027 0x324070841d0de9) (w 0x1e2c3d08089097e 0x1b1a03ac23b0e72 0x1d428e863f0086 0x4c345834f0dfa)) (q (w 0x8400a81290262 0x21c04a4013804a 0x4c0b682150043 0x3a410782d08027) (w 0x72c16284830452 0xfec3da80b480eb 0x8bc07a876f0c0a 0x183409481cb00ea)))) (q (q (q (w 0x180c2fe80250bfe 0x10a03ec013028e 0x17dc104876f1086 0x17fc306812900fa) (w 0x180c2fe85f3004a 0x4c2fc816d028e 0x4c4117807480fb 0x1ac0c64075804a)) (q (w 0x4c403a853b0be2 0x5b4301807d017a 0x4c2fc80250252 0x1f603f803280eb) (w 0x166c0a880870be1 0x17dc30680430e46 0x4c401085f3090a 0x942ff816d0c06))) (q (q (w 0x17f40098075090a 0x4c30340218026 0x1fa416f40138042 0xb841ae83c90776) (w 0x9427281cf01ee 0xca009c16d0026 0x94c0254021807e 0x59c0b281c6804b)) (q (w 0x12e0fd834e807f 0x173c2c783c903d9 0x40d3816d039a 0x102400640018026) (w 0x16aa000c04b0002 0x9b2006c4050426 0x104c23e40138892 0xf7c1fe404b8822))))) (q (q (q (q (w 0x8f41244075864a 0x20e03a84fd00ff 0x1572042c17f0661 0xaf417240a18112) (w 0x1044209888881c3 0x8941d0824881cf 0x62074c0751132 0x51200cc06d03b6)) (q (w 0x8b407c40f381a2 0x3d60b784fd042e 0x39600080e504c9 0x2d207bc0010271) (w 0xf640a640f981aa 0x43e4d689850722 0x1a039c0730065 0x250c19082f9008a))) (q (q (w 0x1a4079400781a6 0x1d8c18f8144808b 0x42cd857d0b46 0x3ce173898c80d3) (w 0x1c2094c0010bbd 0x52414c40718a56 0x5ac006413984a2 0x51e000888c801b)) (q (w 0x5e403380a3043d 0x5040a2803d807a 0x162051c7630aaa 0x39c0d440598596) (w 0xe4c1958985056a 0xd0c10240e7872e 0x15540f941458002 0x41c6414d8b2e)))) (q (q (q (w 0x576000838e82a3 0xf5a0afc00109cd 0x411341678002 0x5b600088a882d7) (w 0x24120b7c0010b59 0x44b6417f8002 0x6a60008994830f 0x21c20e4c001139d)) (q (w 0x413241cf8002 0x78e00087de83c3 0x272a0f3c0010851 0x407141ed8002) (w 0x7ce00083f881c7 0x1322020c0010081 0x404d41fb8002 0x7f600083068137))) (q (q (w 0xca000c001024d 0x6f40d64127834e 0x6b60de88ac834f 0x6220ffc7c10065) (w 0x20cc0194189837a 0x8164ac80328407 0xca103c7650065 0xbdc019421191ba)) (q (w 0x8860de88a48437 0xca111c9e90065 0x6f407142258f92 0x89e435803281c7) (w 0xca114c88b0065 0x7dc01941b5836a 0x9e013803283ef 0xca116ca2f0065))))))))) (q (q (q (q (q (q (q (q (w 0x3f401940d981b2 0x4de0de813681fb 0xca0dec1df0065 0xbc44a40338272) (w 0x77e21b83408273 0x200415780bd02b9 0x5e43cb8721043a 0xd4c2b583388483)) (q (w 0xdc425e8405019e 0x225c2ec85c306ea 0x15442a987970eba 0x90e1c98002819f) (w 0x8041da81030175 0x10d41a340bb841a 0x8e40d6410382e2 0x11940fc41ad83e2))) (q (q (w 0x5161d9814483f3 0x1fa106c781021d 0x49c027407580ea 0x5c260839c80ff) (w 0x1054185811903a2 0x1a843528011086e 0x49c03f86a90d5a 0x92e277815e8473)) (q (w 0x1e3211cc23904f2 0x5c260801501aa 0xcac08481190436 0x18d4350841501fa) (w 0x4434d86810d52 0xa0c50b80148023 0x1ee40e885130436 0x105408482230232)))) (q (q (q (w 0x4409386850c72 0x94611c81f302be 0x11fc02581bb01e9 0x841418193025e) (w 0x158c40a859b0b8a 0x15fc2be8393072e 0xcac38e82cf0b0a 0x9a4054404b856a)) (q (w 0x119423985a702fe 0x744116812703fe 0x190c09d84788153 0xcac05482e70096) (w 0x12e0e8822d0802 0x1a4c3238a1707d5 0x86c00a827d0096 0x46c0e8801b001e))) (q (q (w 0x105408482230232 0x44144812704a2 0x4611c81f302be 0x7cc00881eb002d) (w 0x37400740118472 0x440af8289063a 0x13ac01940118472 0xb9c1ec81ec8067)) (q (w 0x46008834e8097 0x192c387817d0da5 0x540fa87b30732 0x37609380568153) (w 0x37412d825703a9 0x99c0ca81f681bb 0x37400881cd04be 0x1bac03f824a8023))))) (q (q (q (q (w 0x3643c8407f8022 0xb410340d9936e 0x1802016c1e302a2 0xe441d988850186) (w 0x674016800e81eb 0x13407e40d981b2 0x42407a80d90012 0x44344883b082a)) (q (w 0x39c4d6400980fe 0x1bb437486c5009b 0x1c8c3f087850b36 0x2400a81130a3e) (w 0x502004c0110d12 0x2437540d983b2 0x209a004c0110c7a 0x2403f80110066))) (q (q (w 0xb2004c0110dca 0x67401c800f04f6 0x3a405e80cb0426 0x1c8c3c080d9008a) (w 0x6f42ac8561002a 0x1b9c34f82350042 0x1a2436286f10cb2 0x4400482290c7a)) (q (w 0x24008816f0dca 0x1cc3c880268043 0x8400b81570422 0x2600481270452) (w 0x1a0434d80f90d49 0x4437540218d5a 0x26dc0cd40098012 0x1f6406284ef044a)))) (q (q (q (w 0x49c0e589d502be 0x14c00484850022 0xdea013c0090022 0x1a7c0a1828300be) (w 0x168c2b187630c7a 0x424134897b130a 0x49c11387d9018a 0x6d40e58041090a)) (q (w 0x9c00886eb02de 0x4600886e50012 0x5c10287910125 0x12140e58011042a) (w 0x89c02b40098012 0x15ec1404011839a 0x374027824a804f 0x7c44e68202805b))) (q (q (w 0xce004815f06c2 0x37401982230dd5 0x4601681950022 0x1f842ac848107d5) (w 0xd3a016c51f0e46 0x440b7800900fa 0x70c3b381108013 0xdda008c1db0382)) (q (w 0x1714026403382c2 0x8f2022c7870f02 0x206c246810b05f6 0xe7c11d81e4809b) (w 0x7b430a40538192 0x26141f182e707b2 0x17e2d1858512a2 0x1ce0e981d70105)))))) (q (q (q (q (q (w 0x14c4042407d8b36 0x75c46588c10416 0x1e8c05a407f807e 0xad400340858782) (w 0x5240964007813a 0x2761cd885a8127 0x2d64fa826b0bf9 0x232064c2b50065)) (q (w 0x14600f81f100a2 0x1a94061817900dd 0x36631a86810d36 0x37645789f511e1) (w 0x2d206cc0d90bf1 0x1cd43cb807700da 0x2d63b681db0ab2 0x50c05e81090319))) (q (q (w 0x1b402080090782 0x2aa073c0410012 0x1a8434d85f9027a 0x26429d81b68157) (w 0x19542fe806301e2 0x1b440187230a16 0x15642ae806100ce 0x4c40ed876d0e6a)) (q (w 0x1cd4391807c80c7 0x1c0c330869307ea 0x134437c86cf0c12 0x18e098801500c6) (w 0x6c43f081f90245 0x1dfc28f8165033e 0x1b41e08a210b0e 0x19e00481db082e)))) (q (q (q (w 0x2662fe82330d09 0x18c04c80671121 0x544d080090156 0x5bc10a80510262) (w 0x22428e40638962 0x1a6c356804300cf 0x17f2055c9a10d02 0x143c36486550332)) (q (w 0x18403685630ec6 0xcd41b980ef0b2e 0x8242eb80ab04aa 0x2684004821500c6) (w 0x1860288131002a 0x76c38c80890d25 0x1b41e087350a3a 0x2843b640638012))) (q (q (w 0x18c36786850da6 0x18e4d080090156 0x27f43f2805f1275 0x1db42b1806d0f1e) (w 0x17f406e86848113 0x1db42ac87230112 0x43c31e4089816a 0x1e0404486390c7e)) (q (w 0x18406c876d0ac2 0x22600582150012 0x130434f81190001 0x1a6c2fc881b07b2) (w 0x2431a86a10d02 0x166c08740018016 0x288439187e51276 0x245a050c0090782))))) (q (q (q (q (w 0xcdc0b4808b01ee 0x1b40ed80a1017a 0x2ae04c800b0012 0x2d62f982330c65) (w 0x18404480010156 0x6bc0414001842a 0x1c8c3dd852f0b36 0x14e411b80c302f2)) (q (w 0x17e44aa86a501b2 0x1a8c35086810d36 0x20e10a86350ca2 0x5e430286ff00e5) (w 0x1b439a806f1276 0x2261e087230b36 0x1a3434580730bed 0x14fc2cd803f0112))) (q (q (w 0x1cd41e0851f0e46 0x14ec2f8407380da 0x22c18883910232 0x2f406186030c02) (w 0x22402a83368113 0x159a044c00900e6 0x13542d585bd0fe2 0x17842ac82810eb6)) (q (w 0x28c3cb81d70b6a 0x1b2c061821d103a 0x1b1c2fe868513ea 0x2404486c90caa) (w 0x1e5c03e408988ea 0x56a055c79b043a 0x5a40f482410802 0x1f43cb863d0432)))) (q (q (q (w 0x240bc86410c5e 0x1d4032821281b3 0x15843a38781038a 0x31c06c82850ab2) (w 0x190c0bc80ab0182 0x17cc31c863f0c66 0x24044862f0c82 0x15602a868880eb)) (q (w 0x403a816f015d 0x240308083042a 0x168c26d88368003 0x27d436580a3004e) (w 0x1cc36385fd0d0a 0x5e405540278012 0x18e431f86330c86 0x9c31786410be6))) (q (q (w 0x32430240278012 0x1e843c580090466 0x47c3474073902a 0x1474039868b0bee) (w 0x26405a80090782 0x400a8131004e 0x18400482150106 0xc5c10784828003)) (q (w 0x572013c1f10592 0x12240078061869a 0x38c34f836502d2 0x24020814b0d3a) (w 0x1a842fc89550d4a 0x401380090c6a 0x188c03e4073842a 0x23fc03586210be2))))))) (q (q (q (q (q (q (w 0x214c140828504d2 0x14fc01f87230ab2 0x10403680e70a3e 0xf94004403f8012) (w 0x1ac117803e80d7 0x8342b0403f804e 0x1d6004876d0c7a 0x5a40f080e500c1)) (q (w 0x57c274863d0c96 0x9c02080750c8e 0x5bc32540618c7e 0xe6c01b80ed0c8e) (w 0x18ea01bc0090082 0x18fc2f9803700c2 0xdc11783e4806f 0x2410a8073007e))) (q (q (w 0x1a9c000c001004e 0x181c0f4825c806f 0x1b34036869100ae 0xde01b80010012) (w 0x49401b80010c89 0x40c25f40018002 0x1e9c2aa85d9043a 0x201415784930b2e)) (q (w 0x3da01bc39b03e2 0x1b2c37a803f80da 0x1bf2020c0090c86 0x1863698719091a) (w 0x17f4301848d0c11 0xdc401872880e7 0x24402823b055e 0x1a2a01bc1f11342)))) (q (q (q (w 0xdc3428693091a 0x4c42eb806100e6 0x26840a38051002a 0x4242800903e6) (w 0x180c01f85fc806f 0x1860f9800080a3 0x13403d80811461 0x24195806d0142)) (q (w 0x10dc39686d30186 0x28c2da84210822 0x14400481790186 0x5a402082a50802) (w 0x2c0048037090a 0x1060308001028e 0x1b14378823b00dd 0x180400480c30fca))) (q (q (w 0x121401b80610082 0x138431f40418002 0x17cc31c86430c96 0x51c00580370082) (w 0x121402a80610002 0x61424940418002 0xf5428e87a10736 0x13406486f4809b)) (q (w 0x14743c587a1102a 0xf2a026c00907aa 0x28c2d18837010e 0x2402686cb0d8e) (w 0x1460008485002a 0x1b421383d903f5 0x17f430486050c06 0x121400a800900a2))))) (q (q (q (q (w 0x13436240518002 0x121400a80510c02 0x219404e404d8002 0x1462f9854b0c7e) (w 0x17dc347814b0d15 0x13402ac0770d0a 0x54004816f00a2 0x424280410262)) (q (w 0x134c3f8404d806e 0x1c3c39c859b078e 0x103428e87230dea 0x168c1e3405187aa) (w 0x1b1c02980a309a6 0x1444fa86cb0da6 0x21430140518012 0x1442fe860d0c0a))) (q (q (w 0x14600084850012 0x192c31f814d0925 0x1442f9854b0c86 0x15431940518012) (w 0x4c402685d700a2 0x12140048041002a 0xde1a780370002 0x12020c0870001)) (q (w 0x69402082c30556 0x1601b802f03e2 0x18f4300811f0d89 0x1419980b3010e) (w 0x2fc24281390012 0x401b80950126 0x1bdc0a986068003 0x601b80010c8a)))) (q (q (q (w 0x200c37c81db0fa9 0x1631f86a11276 0xde34d84c1084d 0x1dac39a806d13e9) (w 0xfd439988008083 0x191c268812b0e16 0x76c2c0861a809b 0x120201bc037091a)) (q (w 0x10c195851f0fc2 0x16cc39080448087 0x10140d78096808b 0xfd40b9852f1442) (w 0xc4c381804d01aa 0x191c26886610d9e 0xf9c0fe404d8012 0x1a1400c805e80a3))) (q (q (w 0x1a04345869300ee 0x3a00cc64f0d1a 0xd2c0b481450392 0x1e2c01940538002) (w 0x28c28e85970b6a 0x1a6c352877907ea 0x15606a800912aa 0x7240008a110115)) (q (w 0x214352405f82d2 0x102030c69b0d5a 0x1c3c11a82c7011e 0x1ce4036807b03ba) (w 0x1ce06a83c10a3a 0xadc037824306e9 0xc940398179056a 0x205405483350136)))))) (q (q (q (q (q (w 0x1b41e0851d0f42 0x1ce00a80d50012 0x1dbc1fd88b501f5 0x15f4003814280eb) (w 0x1e2d1859b0ec6 0x13f446581a10fe9 0x92411584db0426 0x8fc0038899078e)) (q (w 0x21406680d300ea 0x1ecc342868f00ee 0x1a34340868b0d2e 0x6c422140078c9e) (w 0x1dfc2c3842b00fb 0xcac0ee804300f6 0x10e0ed80d500da 0x1e5c01ec03d1161))) (q (q (w 0x20606a80090e46 0x136c3ad811707f5 0x15641808a270107 0x1f5405185a30102) (w 0x27d436586c90caa 0x76c02082310086 0x3540268055000a 0x1600a84b10012)) (q (w 0xac02980090032 0xfb403c872e8033 0x19411585370eb6 0x10e421d85a90b56) (w 0x76c15b84050856 0x21940bc80450b86 0x18fc32186470c72 0x18bc32086350c66)))) (q (q (q (w 0x14c00a802b0032 0x660af84ef0012 0x106077833504a9 0x1a844aa86ad0732) (w 0x10e00a89a10012 0xddc15682af0025 0x147419a82010f42 0x2403683c10136)) (q (w 0x1d2009c1f111c2 0xe4c1fd404d8732 0x20c1db822b042e 0xc940b987230b36) (w 0x1b4c03683c103ba 0x14e06a87070cca 0x60c157859706e9 0x35411a8399123a))) (q (q (w 0x1b4c029801280ab 0x7c4274800900aa 0x19c1fa401381aa 0x4c29086fd1006) (w 0x268400480d50086 0x6427481b3002a 0x1044d0401382be 0x1fc1234041802a)) (q (w 0x4cc43185a30a0a 0x80407082ac8087 0x3ac00782550062 0x33406980430646) (w 0x1a1403b87b30082 0x1a34340868b0d2e 0x238400a80130c9e 0x7c40d9807105e2))))) (q (q (q (q (w 0x400484171342 0x4e0af801909d2 0xd5c4aa85811005 0x1c7c228848f03a2) (w 0x4640cf81290036 0x1641c887450212 0x5b40f38311022a 0x5a406d800f01be)) (q (w 0x57c14484e90002 0x13436940438012 0x9f403080730316 0x1c00a800901aa) (w 0x2423a8043002a 0x57c00c84e90026 0x14ec08c860e800f 0x3c06f81810622))) (q (q (w 0x13400a816901b6 0x18d4086863f0c96 0x40098289000e 0x1e0af801909d2) (w 0xd9400782450589 0x40af8007063a 0x261426d87c4800f 0x1b419580690fca)) (q (w 0xecc00486c503b6 0x1b94005869f0002 0x1434440138c7a 0x7c1ac800e800b) (w 0x1c009401983e2 0x1c00240138056 0xf2002c0130056 0x14f42a0878b0a06)))) (q (q (q (w 0x18f2009c0d50012 0x1a7a002c007000a 0xb9c230403d800e 0x6244cf82af0d8a) (w 0x23400f8019017a 0x1bc2021c1f10012 0x5406a8063046a 0x144d0803d0086)) (q (w 0xf60038689000e 0x1f9437481df0ab9 0x2437882350eda 0xf437686890d3e) (w 0x882002c007000a 0x72c0008009049a 0x16002824b004e 0x13a400083b30371))) (q (q (w 0xd44001403d800a 0xa2c1ba842305f2 0x16142cb85b51286 0x1b415a806f061a) (w 0x1f9437486c50146 0x11d401e801501aa 0x1c002802b0012 0x1c31e80070d12)) (q (w 0x6241c182548007 0x7c4004808d003e 0xe640368040803f 0x2437286f10d8a) (w 0x35400a8003000e 0x1c344801f002a 0x10942cf80e8803f 0x3c01c800d0426)))))))) (q (q (q (q (q (q (w 0xab40a881e7055e 0x3600083690e8a 0x11b424785070cd9 0x1b9c00640398012) (w 0x61c0e680390cb2 0x32c068836910b2 0x1b14036806f017a 0x36c37287e50dd2)) (q (w 0x2437882350002 0x1ba404286c4801b 0x5406a86e50de2 0x1a7c344800d0073) (w 0x7c00280070012 0xe003863d0006 0x9c000824500d5 0xa407f40038006))) (q (q (w 0xab400788db006a 0x144075816b034a 0x5c0a480010232 0xc017807103e2) (w 0x1e015869f000b 0x363d088150065 0x18c42c2857f0aaa 0x240ac89550ef2)) (q (w 0x68c3508139005e 0x8c003813901aa 0x5bc056401f8006 0x7e001801f004f) (w 0x71c502844f0b85 0x164c28287850eba 0x56401089550b2e 0xc01181790272)))) (q (q (q (w 0x1c0d1801f0012 0x1b92003c0030d42 0x1c0aa802b000a 0x1e2c00640058006) (w 0x200c15a81c50a7a 0x76c004813902b2 0x24ec011813901aa 0x140d1800702aa)) (q (w 0xc01380090006 0x11c1ca80a4801b 0x26a40e3837506ee 0x56440182b5140a) (w 0x14fc3c28503112e 0x148450385510aa6 0x68c49d800d016e 0x3540038155000a))) (q (q (w 0x8c00b81210012 0x42002c0030272 0x4d40cf81a90322 0xd4083826104ce) (w 0x46400480bb055a 0x152c000805111ea 0x14d40b340079342 0x4042a883350f0a)) (q (w 0x94c003400d843e 0x5e4000800d03d2 0x152c08c80090c86 0x2f401240079342) (w 0x4e40a480ad000e 0x14447a80230c6a 0x1e0008003002e 0x56400384e90371))))) (q (q (q (q (w 0x5c000805111ea 0x18f4002863f0006 0x74c27b4007800a 0x360048179038a) (w 0x129419a840103dd 0x205425e81f50b86 0x4600487390f42 0x3200fc20b1225)) (q (w 0x4429e801f00ca 0x8740f4809f01ae 0x1d64067843f0eee 0x190431781590a96) (w 0x268432181790c6a 0xe6408680090046 0xc09c8007016e 0x2002c0050c7e))) (q (q (w 0x3140d5838b02ee 0xc00b80050002 0x52002c6a70007 0x1e05e80d50622) (w 0x2c366803f0011 0x1f4016400d82d2 0x1ec4a7877f0b0e 0xe5c036832b0782)) (q (w 0x7a406a80370d9a 0x12c438881db00ae 0x3400a8009082e 0x42a006c16f0dee) (w 0x1b3403684270096 0x1c37b80090e22 0x1e0b7800d0232 0x1400384090551)))) (q (q (q (w 0x1600186910006 0x191400280030dd5 0xc32240058006 0xabc07981ce800f) (w 0x87c0b88431085e 0x147428f878b0f0a 0x47416b81e90782 0x2f406f800f0d9a)) (q (w 0x15c00080090162 0x29c4a7400d832e 0x7a400680150fe6 0x14001800900ae) (w 0xc37580030d22 0x1bdc3f9804c801b 0x5434886a70e2a 0x340018409054a))) (q (q (w 0x1c00186eb000a 0x140018124800b 0x1400187ec800b 0x4dc16e80908007) (w 0x40b18105051a 0x240a381ad02be 0xb3449a8003090a 0xbc4002c00f00e2)) (q (w 0x7c40ba81b303e6 0xa003c003028e 0x474024400d83e6 0x69c02740118006) (w 0x4600180090022 0x4a2003c007069d 0xdb401887450076 0x36c0e4800f00be)))))) (q (q (q (w 0xc0b1800702d2 0x12400140178002 0x1b2c0098766803f 0x7441ab806d00ee) (w 0x9c40278291033e 0x40b18009049e 0x121400a8003090a 0x5c00f81090006)) (q (w 0x1142114013800e 0x191c2a58179086e 0x18fc31c86430c96 0x121400380090c66) (w 0x5400680130006 0x4e0018485002e 0x4009824f0565 0xe6425940138006))) (q (w 0x21941f186430c96 0x57c00d827d029e 0x3400f8119031e 0x4c00b8015000e) (w 0xc0a38003090a 0x78022 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,152),(1,192),(2,74962071826277425420058762),(3,219),(4,46),(5,16107888752),(6,249),(12,129208120172682),(14,65588690335122859691311184),(28,5030607100018038735211581531226143),(46,14832845015),(52,874050957662197947152369704974),(109,126458266853523),(156,704545),(163,1974465),(186,131957167808651),(189,129205234016395),(210,1851539),(223,31435871731116696058249230),(243,118210990121095),(248,15772475619),(249,2040001),(436,118211795427478),(578,1581239),(1010,1035947773276839975),(1213,14631010397),(1218,12987016787981905813536)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570493 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0x7cc0d280190009 0xc0a381f102ea 0x261400e8068800b 0x1b9437486c50656) (w 0x25ec362806d0de2 0x46003800d0012 0xab402d80b9027d 0x3c06f81e706d2)) (q (w 0x174008827302f6 0x40b180db0016 0xc00380050c7a 0x2431e86890072) (w 0x12140028007001a 0x10dc0df40018006 0x2437487e50de2 0x1b941958003090a))) (q (w 0x4e4004806d0dda 0x3400086c50c7a 0xc0a38005000e 0x70dd6) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h55 h59 h61 h62 h72 h79 h90 h93 h95 h97 h103 h112 h119 h123 h126
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u57 := (R u63 (R u62 (R u61 Z3125 61) 62) 63)
  have u53 := (R u63 (R u62 (R u61 Z3126 61) 62) 63)
  have u45 := (R u63 (R u62 (R u61 Z3127 61) 62) 63)
  have good : Claims4 f s2570493 := ⟨⟨⟨⟨⟨(R u1 Z13 1),(R u90 (R u82 Z1319 82) 90),Z2488,(R Z3930 u45 45)⟩,⟨(R u72 Z395 72),(R (R Z1629 u31 31) u64 64),(R (R Z2884 u55 55) u64 64),Z4035⟩,⟨Z614,(R u34 Z1922 34),Z3335,(R Z4143 u53 53)⟩,⟨Z960,Z2209,Z3684,Z960⟩⟩,⟨⟨(R u65 Z118 65),Z1370,(R (R Z2616 u55 55) u59 59),(R Z3952 u112 112)⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1669 1) 34),(R Z2963 u125 125),(R Z4070 u112 112)⟩,⟨Z671,(R (R Z1984 u47 47) u55 55),Z3465,Z671⟩,⟨Z1026,Z2235,Z3763,Z1026⟩⟩,⟨⟨(R u1 Z207 1),Z1413,Z2670,(R Z3973 u79 79)⟩,⟨Z515,(R (R Z1793 u97 97) u103 103),Z3110,Z4099⟩,⟨(R (R Z747 u31 31) u47 47),Z2102,Z3542,(R (R Z747 u31 31) u47 47)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2306,Z3816,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z314,(R (R (R u93 Z1496 93) u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z4009⟩,⟨Z548,(R u98 Z1840 98),(R u62 Z3197 62),(R Z4121 u57 57)⟩,⟨(R u72 Z817 72),(R u98 Z2151 98),Z3618,(R u72 Z817 72)⟩,⟨Z1217,Z2344,Z3864,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u90 (R u82 Z1328 82) 90),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3936⟩,⟨(R u72 Z400 72),Z1647,Z2900,(R Z4040 u45 45)⟩,⟨Z618,(R u98 Z1938 98),Z3388,(R Z4153 u53 53)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z2219 u123 123),Z3703,(R (R Z964 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1390 u95 95) u123 123),Z2624,Z3957⟩,⟨(R u65 Z441 65),(R u98 Z1736 98),(R (R Z2989 u26 26) u57 57),Z4075⟩,⟨Z694,Z2016,Z3491,Z694⟩,⟨Z1065,Z2242,Z3773,Z1065⟩⟩,⟨⟨(R u65 Z221 65),Z1426,Z2679,(R (R Z3978 u57 57) u79 79)⟩,⟨Z522,(R u34 Z1800 34),(R Z3119 u123 123),(R Z4106 u103 103)⟩,⟨Z777,(R Z2112 u97 97),Z3560,Z777⟩,⟨(R (R Z1177 u95 95) u119 119),Z2315,Z3828,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z318,Z1500,(R u62 Z2768 62),Z4019⟩,⟨(R Z560 u79 79),(R (R Z1877 u45 45) u53 53),(R u127 Z3295 127),(R Z4127 u45 45)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2163 98),Z3633,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1235,(R (R Z2376 u112 112) u126 126),Z3874,Z1235⟩⟩⟩,⟨⟨⟨Z88,(R u90 (R u82 Z1334 82) 90),(R u34 (R u18 Z2557 18) 34),Z3941⟩,⟨(R u72 Z404 72),(R Z1653 u95 95),(R Z2909 u119 119),(R Z4045 u53 53)⟩,⟨(R u93 Z650 93),(R u98 Z1948 98),Z3445,(R Z4158 u53 53)⟩,⟨(R u18 Z971 18),Z2223,Z3719,(R u18 Z971 18)⟩⟩,⟨⟨(R u72 Z172 72),Z1399,(R (R Z2645 u119 119) u123 123),(R Z3963 u79 79)⟩,⟨(R u65 Z449 65),Z1751,Z3071,Z4081⟩,⟨Z713,(R u72 Z2053 72),Z3498,Z713⟩,⟨(R u18 Z1081 18),Z2258,Z3789,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u90 Z1433 90),(R (R Z2697 u84 84) u114 114),Z3987⟩,⟨Z529,(R u34 Z1813 34),(R u62 (R u61 Z3182 61) 62),(R (R Z4111 u57 57) u103 103)⟩,⟨Z783,(R u34 Z2119 34),Z3577,Z783⟩,⟨Z1182,(R Z2325 u125 125),Z3832,Z1182⟩⟩,⟨⟨(R u72 Z329 72),(R u93 (R u90 Z1527 90) 93),(R (R (R Z2804 u86 86) u114 114) u126 126),(R Z4024 u45 45)⟩,⟨Z565,(R (R Z1900 u97 97) u103 103),Z3317,(R Z4131 u45 45)⟩,⟨Z917,(R (R Z2191 u47 47) u59 59),Z3641,Z917⟩,⟨(R u93 (R u90 Z1267 90) 93),(R u127 Z2420 127),Z3918,(R u93 (R u90 Z1267 90) 93)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1363 u31 31) u59 59),Z2597,Z3947⟩,⟨(R u1 Z411 1),(R Z1657 u95 95),Z2958,Z4065⟩,⟨(R u93 Z654 93),Z1965,Z3460,Z4163⟩,⟨(R u18 Z982 18),Z2229,Z3756,(R u18 Z982 18)⟩⟩,⟨⟨Z194,Z1403,Z2653,(R (R Z3969 u79 79) u103 103)⟩,⟨(R u90 Z497 90),Z1780,(R (R Z3092 u59 59) u64 64),Z4091⟩,⟨Z719,(R (R Z2089 u45 45) u57 57),Z3536,Z719⟩,⟨(R u18 Z1089 18),(R Z2270 u112 112),Z3794,(R u18 Z1089 18)⟩⟩,⟨⟨(R u72 Z275 72),(R u93 Z1481 93),Z2736,(R Z3997 u45 45)⟩,⟨Z541,(R u98 Z1829 98),(R u62 (R u61 Z3186 61) 62),Z4116⟩,⟨Z793,(R u34 Z2134 34),Z3614,Z793⟩,⟨Z1189,Z2329,Z3858,Z1189⟩⟩,⟨⟨(R u72 Z382 72),Z1606,Z2875,(R Z4029 u53 53)⟩,⟨Z600,(R u34 Z1906 34),Z3325,(R Z4137 u112 112)⟩,⟨Z935,Z2197,Z3665,Z935⟩,⟨(R u93 Z1274 93),(R (R Z2456 u47 47) u64 64),Z3925,(R u93 Z1274 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u90 (R u82 Z1322 82) 90),(R Z2511 u53 53),(R Z3931 u112 112)⟩,⟨(R u72 Z396 72),(R (R Z1630 u31 31) u64 64),(R Z2885 u64 64),Z4036⟩,⟨Z615,(R u98 Z1932 98),Z3337,Z4145⟩,⟨Z961,Z2211,Z3686,Z961⟩⟩,⟨⟨(R u65 Z125 65),Z1375,(R (R Z2619 u55 55) u59 59),Z3953⟩,⟨(R u1 Z423 1),(R u34 Z1723 34),(R (R Z2964 u123 123) u125 125),Z4071⟩,⟨Z678,Z2011,Z3467,Z678⟩,⟨(R (R Z1048 u29 29) u53 53),Z2236,Z3764,(R (R Z1048 u29 29) u53 53)⟩⟩,⟨⟨(R u1 Z211 1),(R u90 Z1421 90),Z2671,(R Z3975 u79 79)⟩,⟨Z518,(R (R Z1794 u97 97) u103 103),Z3115,(R Z4103 u103 103)⟩,⟨(R (R Z748 u31 31) u47 47),Z2103,Z3543,(R (R Z748 u31 31) u47 47)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2307,Z3823,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z315,(R (R (R u93 Z1497 93) u95 95) u125 125),(R (R Z2752 u119 119) u125 125),(R Z4011 u57 57)⟩,⟨Z554,(R u98 Z1841 98),(R (R u62 Z3203 62) u64 64),Z4122⟩,⟨(R u72 Z820 72),(R u98 Z2154 98),Z3619,(R u72 Z820 72)⟩,⟨(R u72 Z1218 72),(R u62 Z2345 62),Z3866,(R u72 Z1218 72)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u90 (R u82 Z1329 82) 90),(R (R (R Z2538 u81 81) u97 97) u114 114),(R Z3937 u57 57)⟩,⟨(R u72 Z401 72),Z1649,(R Z2906 u119 119),(R Z4041 u112 112)⟩,⟨Z619,(R u98 Z1942 98),Z3434,Z4154⟩,⟨(R (R Z965 u81 81) u84 84),(R Z2220 u123 123),Z3704,(R (R Z965 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1392 u95 95) u123 123),Z2630,(R Z3958 u57 57)⟩,⟨(R u65 Z443 65),(R u98 Z1739 98),Z2994,(R Z4076 u57 57)⟩,⟨Z695,Z2019,Z3493,Z695⟩,⟨(R u93 Z1069 93),Z2252,Z3774,(R u93 Z1069 93)⟩⟩,⟨⟨(R u65 Z226 65),Z1427,Z2681,(R Z3979 u79 79)⟩,⟨Z524,(R u34 Z1801 34),(R Z3120 u123 123),(R Z4108 u103 103)⟩,⟨Z778,(R Z2114 u97 97),Z3561,Z778⟩,⟨(R (R Z1179 u95 95) u119 119),Z2317,Z3829,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z319,Z1514,(R Z2776 u53 53),Z4020⟩,⟨(R Z561 u79 79),Z1886,(R u127 Z3297 127),(R (R Z4128 u45 45) u53 53)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2166,Z3635,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R (R Z1260 u26 26) u29 29) u57 57),(R (R Z2378 u112 112) u126 126),Z3875,(R (R (R Z1260 u26 26) u29 29) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1341,(R u34 (R u18 Z2560 18) 34),Z3943⟩,⟨(R u72 Z405 72),(R Z1654 u95 95),(R Z2910 u119 119),Z4046⟩,⟨Z651,(R u98 Z1949 98),Z3449,(R (R Z4159 u53 53) u57 57)⟩,⟨(R u18 Z972 18),Z2224,Z3721,(R u18 Z972 18)⟩⟩,⟨⟨(R u72 Z174 72),Z1400,(R (R Z2646 u119 119) u123 123),(R Z3964 u79 79)⟩,⟨(R u65 Z450 65),Z1752,Z3086,(R Z4083 u45 45)⟩,⟨Z714,(R u72 Z2056 72),Z3505,Z714⟩,⟨(R u18 Z1083 18),Z2259,Z3791,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u90 Z1436 90),(R (R Z2699 u84 84) u114 114),Z3989⟩,⟨Z530,(R u98 Z1826 98),(R u62 (R u61 Z3183 61) 62),(R Z4112 u103 103)⟩,⟨Z784,(R u34 Z2125 34),Z3578,Z784⟩,⟨Z1184,(R Z2326 u125 125),Z3848,Z1184⟩⟩,⟨⟨(R u72 Z332 72),(R u93 Z1529 93),(R (R (R Z2805 u86 86) u114 114) u126 126),(R Z4025 u112 112)⟩,⟨Z588,(R (R Z1901 u97 97) u103 103),Z3318,(R Z4133 u112 112)⟩,⟨Z922,(R (R Z2193 u47 47) u59 59),Z3644,Z922⟩,⟨(R u93 (R u90 Z1268 90) 93),(R (R (R Z2430 u79 79) u103 103) u112 112),(R Z3919 u79 79),(R u93 (R u90 Z1268 90) 93)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1364 u31 31) u59 59),Z2598,(R Z3949 u103 103)⟩,⟨(R u1 Z414 1),(R u34 (R u1 Z1663 1) 34),(R (R Z2959 u123 123) u125 125),(R Z4067 u103 103)⟩,⟨(R u93 Z663 93),(R (R Z1979 u47 47) u55 55),Z3462,(R Z4165 u57 57)⟩,⟨(R u18 Z983 18),Z2230,Z3758,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z195 1),Z1404,Z2654,(R Z3970 u79 79)⟩,⟨Z498,Z1781,(R (R Z3093 u59 59) u64 64),(R Z4093 u53 53)⟩,⟨Z720,Z2091,Z3538,Z720⟩,⟨(R u18 Z1094 18),(R Z2271 u112 112),Z3799,(R u18 Z1094 18)⟩⟩,⟨⟨(R u72 Z288 72),(R u93 Z1490 93),Z2745,(R Z3999 u112 112)⟩,⟨Z542,(R u98 Z1836 98),(R u62 (R u61 Z3187 61) 62),Z4118⟩,⟨Z796,(R u34 Z2137 34),Z3615,Z796⟩,⟨Z1191,(R u62 Z2341 62),Z3860,Z1191⟩⟩,⟨⟨(R u72 Z384 72),Z1617,(R (R Z2880 u55 55) u64 64),Z4030⟩,⟨Z609,(R u34 Z1910 34),Z3327,(R (R Z4138 u57 57) u112 112)⟩,⟨Z938,Z2198,Z3670,Z938⟩,⟨Z1277,(R (R Z2458 u47 47) u64 64),Z3926,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u90 (R u82 Z1323 82) 90),(R (R Z2513 u53 53) u57 57),Z3934⟩,⟨(R u72 Z398 72),(R (R Z1631 u31 31) u64 64),Z2896,(R Z4038 u103 103)⟩,⟨Z616,(R u98 Z1936 98),Z3339,(R Z4147 u57 57)⟩,⟨Z962,(R Z2217 u123 123),Z3688,Z962⟩⟩,⟨⟨(R u65 Z126 65),Z1381,(R (R Z2620 u55 55) u59 59),Z3955⟩,⟨(R u1 Z424 1),(R u34 (R Z1729 u2 2) 34),Z2965,Z4073⟩,⟨Z681,Z2013,Z3488,Z681⟩,⟨(R u93 Z1063 93),Z2240,Z3765,(R u93 Z1063 93)⟩⟩,⟨⟨(R u1 Z212 1),(R u90 Z1423 90),Z2673,(R (R Z3976 u53 53) u79 79)⟩,⟨Z519,(R (R Z1795 u97 97) u103 103),Z3116,(R (R Z4104 u45 45) u103 103)⟩,⟨(R (R Z749 u31 31) u47 47),Z2106,Z3553,(R (R Z749 u31 31) u47 47)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2311,Z3826,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z316,(R (R u93 Z1498 93) u125 125),Z2753,Z4013⟩,⟨Z558,Z1850,(R u127 Z3251 127),(R (R Z4124 u45 45) u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2157 98),Z3620,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u72 Z1228 72),Z2362,Z3868,(R u72 Z1228 72)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u90 (R u82 Z1331 82) 90),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3938⟩,⟨(R u72 Z402 72),Z1650,(R Z2907 u119 119),Z4042⟩,⟨Z620,(R u98 Z1943 98),Z3437,(R Z4155 u57 57)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z2221 u123 123),Z3706,(R (R Z966 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1393 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z3959⟩,⟨(R u65 Z446 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u90 Z2995 90),Z4077⟩,⟨Z701,Z2025,Z3495,Z701⟩,⟨(R (R Z1072 u81 81) u86 86),Z2253,Z3784,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z231 65),Z1430,Z2690,Z3981⟩,⟨Z525,(R u34 Z1802 34),(R Z3121 u123 123),(R (R Z4109 u53 53) u103 103)⟩,⟨Z780,(R Z2115 u97 97),Z3572,Z780⟩,⟨(R (R Z1180 u95 95) u119 119),Z2320,Z3830,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z320,(R u62 Z1515 62),Z2782,(R Z4022 u103 103)⟩,⟨(R Z563 u79 79),Z1887,(R u127 Z3299 127),(R Z4129 u45 45)⟩,⟨(R u18 Z896 18),Z2170,Z3637,(R u18 Z896 18)⟩,⟨(R u93 (R u90 Z1262 90) 93),(R (R Z2379 u112 112) u126 126),Z3878,(R u93 (R u90 Z1262 90) 93)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1344,(R u34 (R u18 Z2561 18) 34),Z3944⟩,⟨Z406,(R Z1655 u95 95),Z2946,(R Z4047 u57 57)⟩,⟨(R u93 Z652 93),(R u98 Z1950 98),Z3452,(R Z4160 u53 53)⟩,⟨(R u18 Z974 18),Z2226,Z3722,(R u18 Z974 18)⟩⟩,⟨⟨(R u72 Z185 72),Z1401,Z2647,(R Z3966 u79 79)⟩,⟨(R u65 Z452 65),Z1763,Z3087,(R Z4085 u112 112)⟩,⟨Z716,Z2064,Z3517,Z716⟩,⟨(R u18 Z1087 18),Z2265,Z3792,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1439,Z2732,(R Z3993 u103 103)⟩,⟨Z531,(R u98 Z1827 98),(R u62 (R u61 Z3184 61) 62),(R Z4114 u45 45)⟩,⟨Z787,(R u34 Z2126 34),Z3579,Z787⟩,⟨Z1186,(R Z2327 u125 125),Z3849,Z1186⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u93 (R u90 Z1532 90) 93),Z2859,Z4026⟩,⟨Z590,(R (R Z1904 u97 97) u103 103),Z3321,(R Z4135 u112 112)⟩,⟨Z924,(R (R Z2195 u47 47) u59 59),Z3651,Z924⟩,⟨(R u90 Z1271 90),Z2446,Z3922,(R u90 Z1271 90)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1366 u31 31) u59 59),Z2604,Z3950⟩,⟨(R u1 Z417 1),(R u34 (R u1 Z1666 1) 34),(R (R Z2960 u123 123) u125 125),Z4068⟩,⟨(R u93 Z664 93),(R (R Z1982 u47 47) u55 55),Z3463,(R u93 Z664 93)⟩,⟨(R u18 Z985 18),Z2231,Z3760,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1411,Z2655,(R (R Z3971 u45 45) u79 79)⟩,⟨Z512,Z1782,(R (R Z3094 u59 59) u64 64),Z4095⟩,⟨Z722,Z2093,Z3539,Z722⟩,⟨Z1129,(R Z2275 u112 112),Z3800,Z1129⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R u93 Z1494 93) u95 95),(R (R Z2747 u119 119) u125 125),Z4005⟩,⟨Z546,(R u98 Z1837 98),(R u62 Z3194 62),(R Z4119 u53 53)⟩,⟨(R u72 Z814 72),(R u98 Z2145 98),Z3616,(R u72 Z814 72)⟩,⟨Z1197,Z2342,Z3861,Z1197⟩⟩,⟨⟨(R u72 Z387 72),Z1623,(R (R Z2881 u55 55) u64 64),(R Z4031 u57 57)⟩,⟨Z612,(R u34 Z1917 34),Z3328,(R Z4139 u112 112)⟩,⟨Z940,Z2200,Z3680,Z940⟩,⟨(R u93 Z1280 93),(R (R Z2459 u47 47) u64 64),(R Z3928 u103 103),(R u93 Z1280 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u90 (R u82 Z1325 82) 90),Z2525,(R Z3935 u53 53)⟩,⟨(R u72 Z399 72),Z1645,Z2898,Z4039⟩,⟨Z617,(R u98 Z1937 98),Z3341,Z4149⟩,⟨Z963,Z2218,Z3697,Z963⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1389 u95 95) u123 123),Z2623,(R Z3956 u53 53)⟩,⟨(R u1 Z426 1),(R u98 Z1735 98),(R u62 Z2977 62),(R Z4074 u53 53)⟩,⟨Z690,Z2014,Z3489,Z690⟩,⟨(R u93 Z1064 93),Z2241,Z3771,(R u93 Z1064 93)⟩⟩,⟨⟨(R u1 Z213 1),(R u90 Z1424 90),Z2678,(R Z3977 u79 79)⟩,⟨Z520,Z1799,(R Z3118 u123 123),(R (R Z4105 u103 103) u112 112)⟩,⟨(R (R Z750 u31 31) u47 47),Z2109,Z3559,(R (R Z750 u31 31) u47 47)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2313,Z3827,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z317,(R (R (R u93 Z1499 93) u95 95) u125 125),(R u62 Z2767 62),Z4017⟩,⟨(R Z559 u79 79),Z1852,(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127),(R Z4125 u45 45)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2160 98),Z3632,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1230 u84 84) u86 86),Z2364,Z3873,(R (R Z1230 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u90 (R u82 Z1332 82) 90),(R u34 (R u18 Z2551 18) 34),(R Z3940 u79 79)⟩,⟨(R u72 Z403 72),Z1652,(R Z2908 u119 119),Z4044⟩,⟨(R (R Z643 u29 29) u45 45),(R u98 Z1944 98),Z3439,Z4156⟩,⟨(R (R Z967 u81 81) u84 84),(R Z2222 u123 123),Z3716,(R (R Z967 u81 81) u84 84)⟩⟩,⟨⟨Z139,Z1394,(R (R Z2642 u119 119) u123 123),(R Z3961 u79 79)⟩,⟨(R u65 Z447 65),Z1746,(R u90 Z3001 90),(R Z4079 u103 103)⟩,⟨Z705,Z2028,Z3496,Z705⟩,⟨(R u18 Z1077 18),Z2257,Z3787,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u90 Z1432 90),(R (R Z2696 u84 84) u114 114),Z3983⟩,⟨Z528,(R u34 Z1811 34),(R Z3122 u123 123),(R Z4110 u103 103)⟩,⟨Z781,Z2117,Z3575,Z781⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2323 u125 125),Z3831,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R Z321 u8 8),(R u62 Z1516 62),(R (R (R Z2801 u86 86) u114 114) u126 126),Z4023⟩,⟨(R Z564 u79 79),Z1898,(R (R Z3316 u112 112) u126 126),(R (R Z4130 u45 45) u57 57)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2174,Z3639,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨(R u90 Z1265 90),(R (R Z2381 u112 112) u126 126),Z3881,(R u90 Z1265 90)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1349,Z2594,Z3946⟩,⟨(R u1 Z408 1),(R Z1656 u95 95),Z2947,Z4048⟩,⟨Z653,Z1955,Z3458,(R Z4162 u57 57)⟩,⟨(R u18 Z981 18),Z2228,Z3724,(R u18 Z981 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1402,Z2652,(R Z3967 u79 79)⟩,⟨(R u90 Z488 90),Z1770,Z3091,Z4087⟩,⟨Z718,Z2068,Z3525,Z718⟩,⟨(R u18 Z1088 18),Z2269,Z3793,(R u18 Z1088 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u93 Z1478 93),Z2733,Z3995⟩,⟨Z532,(R u98 Z1828 98),(R u62 (R u61 Z3185 61) 62),(R Z4115 u112 112)⟩,⟨Z790,(R u34 Z2128 34),Z3613,Z790⟩,⟨Z1187,(R Z2328 u125 125),Z3854,Z1187⟩⟩,⟨⟨(R u72 Z381 72),(R u90 Z1538 90),Z2872,Z4028⟩,⟨Z598,Z1905,Z3324,(R (R Z4136 u53 53) u112 112)⟩,⟨Z934,(R (R Z2196 u47 47) u59 59),Z3661,Z934⟩,⟨(R u93 Z1273 93),Z2453,Z3923,(R u93 Z1273 93)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1367 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),(R Z3951 u45 45)⟩,⟨(R u1 Z420 1),(R u34 (R u1 Z1668 1) 34),(R (R Z2961 u123 123) u125 125),(R Z4069 u45 45)⟩,⟨(R Z666 u79 79),(R (R Z1983 u47 47) u55 55),Z3464,(R Z666 u79 79)⟩,⟨Z1023,Z2233,Z3762,Z1023⟩⟩,⟨⟨(R u1 Z206 1),Z1412,Z2656,(R (R Z3972 u79 79) u112 112)⟩,⟨Z513,Z1792,(R (R Z3096 u59 59) u64 64),(R Z4097 u57 57)⟩,⟨Z723,Z2096,Z3540,Z723⟩,⟨Z1135,Z2303,Z3813,Z1135⟩⟩,⟨⟨Z300,(R (R (R u93 Z1495 93) u95 95) u125 125),(R (R Z2748 u119 119) u125 125),(R Z4007 u53 53)⟩,⟨Z547,(R u98 Z1839 98),(R u62 Z3196 62),Z4120⟩,⟨Z815,(R u98 Z2148 98),Z3617,Z815⟩,⟨(R u72 Z1216 72),(R u62 Z2343 62),Z3863,(R u72 Z1216 72)⟩⟩,⟨⟨(R u72 Z391 72),(R (R Z1628 u31 31) u64 64),(R (R Z2883 u55 55) u64 64),Z4032⟩,⟨Z613,(R u34 Z1918 34),Z3333,Z4141⟩,⟨Z941,Z2207,Z3683,Z941⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z2460 u47 47) u64 64),Z3929,(R u90 (R u82 Z1316 82) 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
