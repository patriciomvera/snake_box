import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2456618 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 786510) (lf 155655) (lf 155655)) (lf 53330676293649) (lf 132505178579089) (lf 16376496348)) (node (lf 87420906365067) (lf 16174817457) (lf 53332287348809) (lf 3277117)) (node (lf 47832446984211) (lf 16711622809) (lf 1859683) (lf 3424633)) (node (lf 120409073868947) (lf 5436416071) (lf 13577312604388730732592) (lf 126454441230366))) (node (node (node (lf 11208302727) (lf 14630559834) (lf 11208302727) (lf 11208302727)) (lf 417827) (lf 118211795902611) (lf 3514795)) (node (lf 97316510998665) (lf 133603213631667) (lf 136903761928345) (lf 3342663)) (node (lf 118209782145171) (lf 102816283967642) (lf 128108608643239) (lf 117657408552976)) (node (lf 86322065875085) (lf 1663051) (lf 135806129692883) (lf 16643981347))) (node (node (node (lf 1006739467) (lf 16643981413) (lf 1006739467) (lf 1006739467)) (lf 3288670217) (lf 5973385237) (lf 3391773)) (node (lf 5570453523) (lf 11437233557518980268054) (lf 121510733373595) (lf 3490139)) (node (lf 7969822190145161576596) (lf 1581121) (lf 131957033582792) (lf 119856968712216)) (node (lf 122606352326811) (lf 5167996941) (lf 2007283) (lf 12482887738))) (node (node (lf 11476885643) (lf 4094009357) (lf 1540278906820018198) (lf 3309863)) (node (lf 1243039678521843730) (lf 1107986125593821334) (lf 14832853197) (lf 3211631)) (node (lf 50031738707979) (lf 11953940565911115726914) (lf 16175177963) (lf 10469769244)) (node (lf 53328528793629) (lf 5436465167) (lf 2039929) (lf 126456722931776)))) (node (node (node (node (lf 1204363) (lf 16107044942) (lf 1204363) (lf 1204363)) (lf 88521357598865) (lf 1728595) (lf 134156258083004)) (node (lf 10671497359) (lf 1466419) (lf 66526963769429) (lf 3440961)) (node (lf 47832446984199) (lf 33539064487963) (lf 15705358563) (lf 3187075)) (node (lf 8043618172539944263826) (lf 5973286921) (lf 132506789224625) (lf 136350046027806))) (node (node (node (lf 13355835527) (lf 133055537627226) (lf 13355835527) (lf 13355835527)) (lf 1368103) (lf 133605361377491) (lf 3211535)) (node (lf 7674638256168252850316) (lf 1515699) (lf 1117012018962432152) (lf 3162451)) (node (lf 118209782145159) (lf 33539064438813) (lf 1108013067185963206) (lf 128652524994576)) (node (lf 6936696433977169445004) (lf 50033081278475) (lf 1108019665061036242) (lf 12214452278))) (node (node (node (lf 2885804043) (lf 136354877866086) (lf 2885804043) (lf 2885804043)) (lf 7046766601) (lf 14832804051) (lf 3408159)) (node (lf 14161191059) (lf 1396146124410372118) (lf 999920078253867162) (lf 3408225)) (node (lf 1269787) (lf 106115288670369) (lf 7181459531) (lf 131951596797976)) (node (lf 122606218076303) (lf 14027432139) (lf 2007253) (lf 12483076154))) (node (node (lf 42333143965709) (lf 11476983951) (lf 135804250415303) (lf 3309875)) (node (lf 10537345173) (lf 66524816023607) (lf 14832738461) (lf 3457393)) (node (lf 102815008792731) (lf 14228750536) (lf 131957302051020) (lf 131951865233436)) (node (lf 35736342749201) (lf 1712209) (lf 1693419988130267192) (lf 136352327729216)))) (node (node (node (node (lf 2617319431) (lf 14362083414) (lf 2617319431) (lf 2617319431)) (lf 106113677893785) (lf 63228026216531) (lf 3187075)) (node (lf 1187857) (lf 11289920815357025861650) (lf 66526963769369) (lf 3547567)) (node (lf 87421443301511) (lf 1414162721943142426) (lf 860261) (lf 83572547584016)) (node (lf 1286173) (lf 15638012103) (lf 132506722107568) (lf 639011))) (node (node (node (lf 7305658333200028598407) (lf 15704342624) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15503515783) (lf 1089990970954121427) (lf 3178773)) (node (lf 1543675923) (lf 1548473) (lf 1558296054712647754) (lf 3408215)) (node (lf 48932092846103) (lf 12953559227) (lf 1108012517094375590) (lf 85772107743256)) (node (lf 8117414157133615890572) (lf 129207314768011) (lf 1108019114164240562) (lf 12214640694))) (node (node (node (lf 5033517067) (lf 133057014022256) (lf 5033517067) (lf 5033517067)) (lf 15772115115) (lf 16443449557) (lf 3522847)) (node (lf 12013756563) (lf 135802102669463) (lf 1810525) (lf 3514795)) (node (lf 32437539397643) (lf 106115489988768) (lf 130307900334251) (lf 10469269532)) (node (lf 999887088878043286) (lf 15906513101) (lf 16712130743) (lf 133053390143546))) (node (node (lf 112160656171146) (lf 11409866894) (lf 9076798002144061571270) (lf 3506487)) (node (lf 17044108140563) (lf 66524279021593) (lf 14967038111) (lf 3424627)) (node (lf 102814874558603) (lf 47834057990151) (lf 876647) (lf 102265185058846)) (node (lf 35736342732825) (lf 44535523123217) (lf 1121531563521933528) (lf 786499)))) (node (node (node (node (lf 2617434119) (lf 131955757547606) (lf 2617434119) (lf 2617434119)) (lf 864779649745649808) (lf 102158438002440724053245970) (lf 3326211)) (node (lf 82209907429036952849072136) (lf 12550824083) (lf 136903762043081) (lf 3293509)) (node (lf 118207768879239) (lf 102816351084699) (lf 7047274535) (lf 102264245534736)) (node (lf 85835946946058649289785356) (lf 14027399305) (lf 1666395641519816754) (lf 15435874339))) (node (node (node (lf 110511187435657) (lf 15435874405) (lf 110511187435657) (lf 110511187435657)) (lf 3825541159) (lf 5973385299) (lf 3490073)) (node (lf 1812127763) (lf 2007229) (lf 122610379350227) (lf 3293529)) (node (lf 101715094462601) (lf 12953559197) (lf 136905372803303) (lf 105563317338136)) (node (lf 1288047087694594062) (lf 1679437) (lf 1675405039932047444) (lf 133053121708086))) (node (node (lf 13624254603) (lf 4094009387) (lf 1761367) (lf 3309861)) (node (lf 1220629) (lf 828762948696850582) (lf 53332555767837) (lf 3342691)) (node (lf 32437673615371) (lf 614467) (lf 129758144512170) (lf 10469531676)) (node (lf 1318945) (lf 8707854109071898132620) (lf 16577781975) (lf 117660629778496))) (node (node (lf 43432789811215) (lf 35737416572945) (lf 9076798002144061472918) (lf 3391803)) (node (lf 47830836387863) (lf 16711622839) (lf 1585320401323098144) (lf 3309941)) (node (lf 120407194820755) (lf 127008023044231) (lf 1974385) (lf 117658348077086)) (node (lf 53330676293661) (lf 53331750395921) (lf 1121530463204868280) (lf 16241279043))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 827470) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88521357631641) (lf 132505178546321) (lf 16376496316)) (node (lf 9731956875) (lf 16174686353) (lf 66526963769431) (lf 3350935)) (node (lf 30238650327047) (lf 136902151184537) (lf 63229100089443) (lf 3449251)) (node (lf 120409073868939) (lf 5973352521) (lf 132507057856721) (lf 128653464518686))) (node (node (node (lf 13355786375) (lf 126458467762266) (lf 13355786375) (lf 13355786375)) (lf 811043) (lf 133605361361107) (lf 3547567)) (node (lf 114909770817673) (lf 133602945163411) (lf 1117012018962530504) (lf 3162443)) (node (lf 100615985488007) (lf 1548349) (lf 135805324288167) (lf 119856431841296)) (node (lf 103914386186381) (lf 50033081294923) (lf 135806129692851) (lf 102266795671606))) (node (node (node (lf 2885787659) (lf 128658296356966) (lf 2885787659) (lf 2885787659)) (lf 7046832169) (lf 6241820693) (lf 3490077)) (node (lf 10134659219) (lf 1396146674501828646) (lf 122610245066907) (lf 3539291)) (node (lf 7969822186296669536392) (lf 1441187618913452064) (lf 136355080093896) (lf 10201333784)) (node (lf 122606352326807) (lf 6241787981) (lf 16712114389) (lf 117660227125306))) (node (node (lf 13624369291) (lf 11879669927) (lf 122610110882003) (lf 3309867)) (node (lf 86321931657363) (lf 1515577) (lf 121510733389981) (lf 3285391)) (node (lf 85232590957988797898440714) (lf 1679561) (lf 132507057873101) (lf 10469810204)) (node (lf 18144022437905) (lf 5302214727) (lf 66528306077753) (lf 128655746220096)))) (node (node (node (node (lf 9799024774) (lf 16241279054) (lf 9799024774) (lf 9799024774)) (lf 106113677910169) (lf 50033618231379) (lf 2023647)) (node (lf 10671480971) (lf 32439284424723) (lf 53332287332377) (lf 3473729)) (node (lf 87421443301523) (lf 1414163272303001642) (lf 16242229475) (lf 3219847)) (node (lf 8043618172539944263818) (lf 7047028745) (lf 132506990739664) (lf 12214255651))) (node (node (node (lf 11208417415) (lf 136354072559706) (lf 11208417415) (lf 11208417415)) (lf 10847144904496058220550) (lf 120410953375891) (lf 3244303)) (node (lf 7674638256168252850312) (lf 1548467) (lf 1117012018828214424) (lf 3277139)) (node (lf 7895918115861830975622) (lf 1423171021246398492) (lf 1108013067185963174) (lf 131951059927056)) (node (lf 8117288054694580748428) (lf 58829979607051) (lf 1108019665061036210) (lf 117659958689846))) (node (node (node (lf 5033287691) (lf 131957099724906) (lf 5033287691) (lf 5033287691)) (lf 1400875) (lf 16443416787) (lf 3440927)) (node (lf 10403111059) (lf 101717107957911) (lf 999920078253801626) (lf 3440993)) (node (lf 32437673631771) (lf 869298094524989600) (lf 7181459499) (lf 133051108442136)) (node (lf 122606218043535) (lf 14832738507) (lf 16712130803) (lf 126456320278586))) (node (node (lf 86321394720907) (lf 11812552870) (lf 119311441649815) (lf 3359031)) (node (lf 117108525703317) (lf 66524279136281) (lf 995415378645057692) (lf 3482023)) (node (lf 120407194837147) (lf 1630279) (lf 925803) (lf 133051376877596)) (node (lf 53328528793617) (lf 53331750412365) (lf 1693419988130136120) (lf 639043)))) (node (node (node (node (lf 1543626759) (lf 14362124374) (lf 1543626759) (lf 1543626759)) (lf 106113677893777) (lf 63227757748243) (lf 3195139)) (node (lf 44533509398543) (lf 12550856883) (lf 103972048106303450790821912) (lf 3178821)) (node (lf 100615985504407) (lf 103916399648939) (lf 958565) (lf 85771570872336)) (node (lf 51129237069845) (lf 13490512009) (lf 1990771) (lf 14362001443))) (node (node (node (lf 9740205152083657170950) (lf 16107044960) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 127005875298439) (lf 981902380739747986) (lf 3277077)) (node (lf 1812111379) (lf 1515669) (lf 1558296054712647706) (lf 3424599)) (node (lf 48932092846101) (lf 12685107357) (lf 1908841) (lf 86871619387416)) (node (lf 1302559) (lf 119860459298954) (lf 2007157) (lf 126456051843126))) (node (node (node (lf 9597722763) (lf 136355548954736) (lf 9597722763) (lf 9597722763)) (lf 15771984011) (lf 16443482325) (lf 3178789)) (node (lf 14161240211) (lf 100617327796375) (lf 53332555817045) (lf 3539297)) (node (lf 50029725442059) (lf 106115221553312) (lf 130307900137643) (lf 100066027552796)) (node (lf 999887088878043278) (lf 14027432077) (lf 16577880295) (lf 136351925076026))) (node (node (lf 1171471) (lf 1450033) (lf 8191327264458147414166) (lf 3522871)) (node (lf 30238247673875) (lf 11511308769138242289688) (lf 122610177982622) (lf 3506547)) (node (lf 120407060603019) (lf 98531217785703672605851654) (lf 876623) (lf 105563719991326)) (node (lf 53328528777241) (lf 62128917192783) (lf 1121531563521933496) (lf 15435874371)))) (node (node (node (node (lf 4764917767) (lf 133055269191766) (lf 4764917767) (lf 4764917767)) (lf 864779649611399312) (lf 102158438020455122562727954) (lf 3350935)) (node (lf 82209907429036952849055752) (lf 16308986035) (lf 119311441666201) (lf 3342661)) (node (lf 118209782161559) (lf 103366643826858) (lf 57731273252903) (lf 105562780467216)) (node (lf 85837127663781805736280084) (lf 15638143177) (lf 1666395641519685682) (lf 15704342563))) (node (node (node (lf 109960827576454) (lf 15704342629) (lf 109960827576454) (lf 109960827576454)) (lf 2751782921) (lf 6241820755) (lf 3522841)) (node (lf 3422740499) (lf 2007189) (lf 122610379350171) (lf 3359067)) (node (lf 119307280490633) (lf 1581245) (lf 132506789404873) (lf 10201096216)) (node (lf 1288047087694561294) (lf 5436448843) (lf 16712114419) (lf 136351656640566))) (node (node (lf 10403045515) (lf 3020251149) (lf 1540279456911474758) (lf 3326245)) (node (lf 15944596496403) (lf 1107986675685277862) (lf 53332555702301) (lf 3178857)) (node (lf 50029859659787) (lf 680003) (lf 129758144315562) (lf 10469621788)) (node (lf 18144022470681) (lf 5436465227) (lf 16577781943) (lf 119859653066816))) (node (node (lf 43432789794827) (lf 62126769446953) (lf 9076798001593970114710) (lf 3440955)) (node (lf 47832447000599) (lf 136901614297241) (lf 1585320401323032608) (lf 3342709)) (node (lf 102815008776331) (lf 117661167575174) (lf 7584161873) (lf 119857371365406)) (node (lf 35736342700049) (lf 53331750363153) (lf 16443613405) (lf 16643981379))))) (node (node (node (node (node (lf 1138823) (lf 15435874382) (lf 1138823) (lf 1138823)) (lf 88521357631633) (lf 131955422757064) (lf 16376365244)) (node (lf 87420906365063) (lf 132504104607889) (lf 53332287348761) (lf 3375425)) (node (lf 47830836371463) (lf 1116998273120780440) (lf 106993846205060452603936802) (lf 3506553)) (node (lf 6862900449933387776138) (lf 7047094345) (lf 132507057856689) (lf 131951999451166))) (node (node (node (lf 10134610055) (lf 128657491050586) (lf 10134610055) (lf 10134610055)) (lf 368681) (lf 120410819158163) (lf 3383707)) (node (lf 6493974569610265067656) (lf 133603213598867) (lf 977398781112287384) (lf 3342667)) (node (lf 118208171532423) (lf 35738222026797) (lf 128108608413863) (lf 9664462864)) (node (lf 121506572230797) (lf 58829979623499) (lf 135805995344051) (lf 105565330604086))) (node (node (node (lf 5033271307) (lf 131956831289446) (lf 5033271307) (lf 5033271307)) (lf 3825541129) (lf 7852433429) (lf 3522845)) (node (lf 10403094675) (lf 1396146674501828630) (lf 122610245001371) (lf 3318163)) (node (lf 7969822190145161576584) (lf 1441187618913386528) (lf 136355549880520) (lf 126454038577176)) (node (lf 122606352326799) (lf 5436448781) (lf 2040053) (lf 119859250413626))) (node (node (lf 13624500363) (lf 11879669903) (lf 119311441748119) (lf 3326251)) (node (lf 10268876947) (lf 35737953558569) (lf 14832853149) (lf 3309935)) (node (lf 87421711769747) (lf 1745097) (lf 15906726093) (lf 126454307012636)) (node (lf 35736342749209) (lf 5302214671) (lf 66528305946681) (lf 131954281152576)))) (node (node (node (node (lf 1105927) (lf 16643981390) (lf 1105927) (lf 1105927)) (lf 106113677910161) (lf 63227757764691) (lf 2015454)) (node (lf 10671480967) (lf 63225878470707) (lf 66526963769417) (lf 3506497)) (node (lf 100615582834835) (lf 1414163272303001626) (lf 16242262243) (lf 3416479)) (node (lf 8043618171440365453450) (lf 14027399367) (lf 132506990739632) (lf 12482723875))) (node (node (node (lf 13355901063) (lf 827488) (lf 13355901063) (lf 13355901063)) (lf 12282290311) (lf 133605092909203) (lf 3457297)) (node (lf 7674638256168252833928) (lf 1466517) (lf 1794139) (lf 3342675)) (node (lf 7896026202252887867526) (lf 12953559227) (lf 1044962122311188646) (lf 133050571571216)) (node (lf 8117414157133615939732) (lf 99740291179273090748661770) (lf 1108019665060905138) (lf 119858981978166))) (node (node (node (lf 2885902347) (lf 133056611369066) (lf 2885902347) (lf 2885902347)) (lf 10994736873683535806474) (lf 14295916693) (lf 3473695)) (node (lf 12013723795) (lf 135802102669491) (lf 990912328639266970) (lf 3473761)) (node (lf 50029859676187) (lf 106115490054320) (lf 7181262891) (lf 136349643374616)) (node (lf 720663361889681550) (lf 15906480331) (lf 16712130791) (lf 128655343566906))) (node (node (lf 112710479126669) (lf 11812552846) (lf 122609976631447) (lf 3408183)) (node (lf 14295441557) (lf 66524816023593) (lf 14967070935) (lf 3359091)) (node (lf 102814874558611) (lf 47834058006599) (lf 925799) (lf 136349911810076)) (node (lf 53330676293663) (lf 44535523155985) (lf 1693419987324829752) (lf 14362001475)))) (node (node (node (node (lf 2617368583) (lf 126458199326806) (lf 2617368583) (lf 2617368583)) (lf 106113677861009) (lf 63228026183699) (lf 3227907)) (node (lf 44533509398541) (lf 12282388627) (lf 136903762043093) (lf 3195205)) (node (lf 118208171548823) (lf 103916399648923) (lf 1892455) (lf 86871082516496)) (node (lf 33537051025421) (lf 14564335817) (lf 64329148424243) (lf 14630469667))) (node (node (node (lf 84122371432583) (lf 16241279072) (lf 84122371432583) (lf 84122371432583)) (lf 126456052375686) (lf 1089988771796639890) (lf 3293461)) (node (lf 3422724115) (lf 2007225) (lf 1558296054712582170) (lf 3490135)) (node (lf 84628054252200188107210772) (lf 1548475) (lf 108807456308923179341512744) (lf 100065759117336)) (node (lf 17044242358287) (lf 128656552321162) (lf 66528306159701) (lf 128655075131446))) (node (node (node (lf 10403029131) (lf 136355683172466) (lf 10403029131) (lf 10403029131)) (lf 129205167022219) (lf 14832803989) (lf 3195173)) (node (lf 14161436819) (lf 135801968418983) (lf 53332555817037) (lf 3162467)) (node (lf 50031738724379) (lf 869298094524989600) (lf 129207851638955) (lf 102265050841116)) (node (lf 999887088878010510) (lf 15906611405) (lf 16577880279) (lf 12885450816))) (node (node (lf 17043571204107) (lf 35737416605713) (lf 9076798002144061571222) (lf 3211577)) (node (lf 47830433718291) (lf 12953526455) (lf 53332555800609) (lf 3539315)) (node (lf 120409073885339) (lf 127008023060679) (lf 843855) (lf 10603749406)) (node (lf 35736342732817) (lf 53331750412305) (lf 1121531563521802424) (lf 15704342595)))) (node (node (node (node (lf 4765048839) (lf 136353804124246) (lf 4765048839) (lf 4765048839)) (lf 319523) (lf 120410953392339) (lf 3449251)) (node (lf 114908697059469) (lf 16308920467) (lf 136903762043033) (lf 3162439)) (node (lf 100615985488019) (lf 103366643826842) (lf 6912794663) (lf 9664225296)) (node (lf 85837127663781805736280076) (lf 14564270217) (lf 1666395090623021106) (lf 16107044899))) (node (node (node (lf 109961364447366) (lf 16107044965) (lf 109961364447366) (lf 109961364447366)) (lf 7046766631) (lf 7852433491) (lf 3244315)) (node (lf 3422773267) (lf 1098981675520901268) (lf 121510733439179) (lf 3391835)) (node (lf 6789122479188201341064) (lf 12953559197) (lf 136904835915977) (lf 10201186328)) (node (lf 1288046537603203086) (lf 6241755211) (lf 16712114419) (lf 105565599039546))) (node (node (lf 11476787339) (lf 4094042157) (lf 1540279456911474710) (lf 3162407)) (node (lf 46731190542357) (lf 1107986675685277846) (lf 14832853205) (lf 3211625)) (node (lf 50031738740763) (lf 811075) (lf 129207784521898) (lf 117658213859356)) (node (lf 18144022470673) (lf 5436465223) (lf 16577650871) (lf 12885688384))) (node (node (lf 43432789794823) (lf 62126769446929) (lf 1777753) (lf 3506491)) (node (lf 30238650327059) (lf 12953526425) (lf 1585320401054597152) (lf 3252619)) (node (lf 120407194820747) (lf 126457260597382) (lf 7584161841) (lf 10603986974)) (node (lf 53328528744465) (lf 62128917192721) (lf 16443482301) (lf 14362001486))))) (node (node (node (node (node (lf 1204359) (lf 15704342606) (lf 1204359) (lf 1204359)) (lf 106113677910173) (lf 114912656949392) (lf 15839494332)) (node (lf 9731956871) (lf 131954281685136) (lf 66526426882073) (lf 3408193)) (node (lf 47832447049751) (lf 1531963) (lf 133606435250403) (lf 3539321)) (node (lf 8043492070650799079562) (lf 5436416009) (lf 132507057660081) (lf 133051511095326))) (node (node (node (lf 11208351879) (lf 131956025983066) (lf 11208351879) (lf 11208351879)) (lf 1315106069726691362) (lf 133604958691475) (lf 3178761)) (node (lf 7674566190327676371080) (lf 1089973376620322962) (lf 1117012018962530456) (lf 3211601)) (node (lf 118209782210711) (lf 35738222026781) (lf 135805190037671) (lf 126453501706256)) (node (lf 121508719763613) (lf 58829979639883) (lf 133605898215603) (lf 12214362166))) (node (node (node (lf 1812062219) (lf 133056342933606) (lf 1812062219) (lf 1812062219)) (lf 7046897705) (lf 14564368595) (lf 3359007)) (node (lf 12013707411) (lf 1396146674501730326) (lf 999920078253867210) (lf 3375457)) (node (lf 7969822190145161560200) (lf 1441187618644951072) (lf 1925227) (lf 128653061865496)) (node (lf 122606218076311) (lf 6241755149) (lf 16712114389) (lf 12483035194))) (node (node (lf 7453250302387237781643) (lf 11879637135) (lf 122610110881991) (lf 3162419)) (node (lf 117108257235091) (lf 35737953558553) (lf 14832803997) (lf 3342703)) (node (lf 87421711769739) (lf 1745101) (lf 16175177933) (lf 128653330300956)) (node (lf 53328528793625) (lf 5302181903) (lf 1693419988130267224) (lf 133053792796736)))) (node (node (node (node (lf 1006706695) (lf 119861129461846) (lf 1006706695) (lf 1006706695)) (lf 88521223381137) (lf 63228026200147) (lf 3162371)) (node (lf 711647915559436422) (lf 63225610002451) (lf 53332287234073) (lf 3522881)) (node (lf 118207768879251) (lf 1414163272302936090) (lf 827491) (lf 3383707)) (node (lf 8043618172539877081226) (lf 14564270279) (lf 132506990543024) (lf 12885426211))) (node (node (node (lf 13356032135) (lf 15435874400) (lf 13356032135) (lf 13356032135)) (lf 15503646887) (lf 133605361344659) (lf 3522833)) (node (lf 1204243) (lf 2007219) (lf 51133398212635) (lf 3359063)) (node (lf 1253401) (lf 106115557187741) (lf 1108013067185733798) (lf 136349106503696)) (node (lf 8117414157133615939724) (lf 129207314784459) (lf 1099011914909499570) (lf 12214599734))) (node (node (node (lf 5033385995) (lf 136355146301546) (lf 5033385995) (lf 5033385995)) (lf 12550758539) (lf 14832836821) (lf 3490079)) (node (lf 14161207443) (lf 101717107859607) (lf 999919527894007962) (lf 3490145)) (node (lf 50029725442067) (lf 106115490054304) (lf 130307900334283) (lf 86871887822876)) (node (lf 8191075032088930599054) (lf 14832771277) (lf 16712130775) (lf 131953878499386))) (node (node (lf 112159850864778) (lf 11812520078) (lf 122609976533143) (lf 3424567)) (node (lf 1237015) (lf 66524816023577) (lf 14967070879) (lf 3391859)) (node (lf 120407060603027) (lf 56630687948871) (lf 925775) (lf 100066161770526)) (node (lf 18143888220177) (lf 53331750412361) (lf 136905641238745) (lf 14630469699)))) (node (node (node (node (lf 4764852231) (lf 128657222615126) (lf 4764852231) (lf 4764852231)) (lf 725166411895472272) (lf 102157552558725185994768402) (lf 3293443)) (node (lf 82209907429036952849072140) (lf 16308953267) (lf 119311441764505) (lf 3260741)) (node (lf 100615582834823) (lf 103916399583387) (lf 7047274567) (lf 100065222246416)) (node (lf 51131384569883) (lf 15638077641) (lf 1666395641519816786) (lf 786467))) (node (node (node (lf 110510650499207) (lf 16643981408) (lf 110510650499207) (lf 110510650499207)) (lf 3288670247) (lf 1089990970819895442) (lf 3375385)) (node (lf 5570207763) (lf 1548437) (lf 1558295504352788506) (lf 3539287)) (node (lf 84628054252200188107210760) (lf 12685107357) (lf 108807751456828358694338600) (lf 102264782405656)) (node (lf 1288047087694594070) (lf 128657491845258) (lf 1675403390463279188) (lf 131953610063926))) (node (node (lf 11476770955) (lf 128655344099466) (lf 9003002018649834406036) (lf 3260709)) (node (lf 7748434236364146507923) (lf 135801968320663) (lf 53332555816989) (lf 3309923)) (node (lf 32437673615379) (lf 581699) (lf 129758144512202) (lf 105563585773596)) (node (lf 999886538786652302) (lf 14832738445) (lf 16577880247) (lf 12885540928))) (node (node (lf 17043571204103) (lf 62126769446957) (lf 9076770979996205891734) (lf 3359035)) (node (lf 30238650343447) (lf 12416639129) (lf 1585320401323098192) (lf 3277173)) (node (lf 102815008776339) (lf 127007083520135) (lf 1648379043383132238) (lf 10603839518)) (node (lf 53328528777233) (lf 62127843434513) (lf 1121531562716496056) (lf 16107044931)))) (node (node (node (node (lf 9597689991) (lf 14630518874) (lf 9597689991) (lf 9597689991)) (lf 352291) (lf 133605092925651) (lf 3482023)) (node (lf 88520417992841) (lf 102816619585683) (lf 136903762026649) (lf 3211591)) (node (lf 118208171532435) (lf 103366643761306) (lf 128108608643271) (lf 9664315408)) (node (lf 121506840682651) (lf 15638012041) (lf 135806129692899) (lf 16241279011))) (node (node (node (lf 1138699) (lf 16241279077) (lf 1138699) (lf 1138699)) (lf 3825606697) (lf 7852466261) (lf 3375389)) (node (lf 5570256915) (lf 1499191) (lf 121510733439131) (lf 3440987)) (node (lf 7969714099905612644488) (lf 1548445) (lf 136905372803273) (lf 117657945423896)) (node (lf 88521357615247) (lf 7315497035) (lf 16443662549) (lf 12482797626))) (node (node (lf 13624270987) (lf 3288702989) (lf 1540279456911376406) (lf 3211559)) (node (lf 1243039678253408274) (lf 1107986675685179542) (lf 121510733455517) (lf 3309929)) (node (lf 50031738707987) (lf 630857) (lf 1941613) (lf 119857237147676)) (node (lf 35736342749213) (lf 44535523106831) (lf 9150697582724241866934) (lf 12885729344))) (node (node (lf 9961593089371192508422) (lf 12953460881) (lf 53332287348821) (lf 3522875)) (node (lf 47830836371475) (lf 16711688377) (lf 12986944727638820388896) (lf 3375481)) (node (lf 120409073901723) (lf 1646665) (lf 7583965233) (lf 10604027934)) (node (lf 53330676293657) (lf 101553901283135817486237712) (lf 15906611389) (lf 14630469710))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x215e2b6856f1009 0x191a42cc39506d1 0x216e34286478e1e 0x1c3c342485d836e) (w 0x20cc248874890bf 0x5740db486190a6 0x2196065831c90c7 0xd1c347c6230d1d)) (q (w 0xd1c310868c90cf 0x52418e48698c9e 0x21b6381870090d7 0x141c294486f8d12) (w 0x21ce24d836890e3 0x1c0443ac7030d95 0x21de2f584fd0e03 0x1b1a43cc1ed09f9))) (q (q (w 0x21f60dd887b8c8e 0x1b1a43fc70f0dfd 0x1c3c33b48818e1e 0x1962441c6c70cef) (w 0xd8411386990d8a 0x21fe43f866a910b 0x131a443c2e305b9 0x188c32848898852)) (q (w 0x222e12882708ca3 0x223608b822d05bd 0x1da2447c2a10635 0x218a448c82709ae) (w 0xc9c3b44893820e 0x225e07782dc912b 0x22661fe81fd09f9 0x226e2b585711089)))) (q (q (q (w 0x1c9244ec15d0371 0x1d7244fc1ed03d2 0x203c39f84d70406 0x13f427d84830922) (w 0xa9400548a183b2 0x199e38486669147 0x150a452c2e90585 0xf2453c3910a4a)) (q (w 0x17c2ad48a98042 0xc8c43548ab84da 0x79c07b81ba90d7 0x22be33b8684915b) (w 0x15842c548b18616 0x22d619e81ae9167 0x14e445bc22f0a55 0x22ee2dd85ac9173))) (q (q (w 0x6ea45ec5610aad 0x17c245fc34510b6 0x176430648c18a7e 0x2316045800a9187) (w 0x1a34463c6d10d9d 0x19ba465c4fb1193 0x21ec27d461d8c3a 0x1aee38786ba8cdf)) (q (w 0x188433e48cd8d8e 0x19e63868678919f 0x233c36048d18c92 0x234e4658344919f) (w 0x89c31986e30cad 0x125c43948d581be 0x235e117826a90e7 0x236621485d508e1))))) (q (q (q (q (w 0x62246dc8c90689 0x19aa0c4c18b0012 0x21bc2f5418b8e1e 0x237e347834491bb) (w 0xb1c470c18b0d09 0x2396310867091c7 0x1aca473c64f058e 0x23ae32588e98e06)) (q (w 0x1c3c35748ed88be 0x192a478c6ff11df 0x239416448f38c3a 0xba440e48f58c9e) (w 0xb8247bc7d90f56 0x13841b448f9845e 0x1eac24187ba91f7 0x23bc36348fd8f5e))) (q (q (w 0x193e310864e91ff 0x1aba480c49d0be9 0xba441b46af90be 0x195242fc7af0fba) (w 0x19d611386750e16 0x188631086cf09f5 0x1dda367c69306c1 0x1f5a481c7850ade)) (q (w 0x196a482c7e50ade 0x183230dc2270c36 0x22c0e9465b8bae 0x242608581d0920f) (w 0x16ec2fa490b82ee 0xc74030831a921b 0x1e8c485800a921f 0x244e0bf81d69223)))) (q (q (q (w 0x75a48ac24f0015 0x9442ad49178116 0x246e140834c9233 0xc3448ec6790cd9) (w 0x16ec2d5491f8592 0x248e28385589243 0x1af2492c17903a1 0x24a635889278e1a)) (q (w 0x141c2d8492b8966 0x24be20884b2925b 0x24c62e585bb0be1 0x24ce40c85391029) (w 0x1e0a49ac8ed0375 0x14ba49bc7850ad6 0x8bc1384939845e 0x1e042ba87769277))) (q (q (w 0x1ddc2b98782927b 0x1f2c1938764927f 0x1dac19387d09283 0x251643481ba9287) (w 0x251e49e85391205 0x25263fe85751029 0x140e3c385030f05 0x252e3b0814d103d)) (q (w 0x11d24a6c24f04d9 0x150a4a7c4970842 0x25462c7858d072e 0x254e2b8856d1095) (w 0x1f2c3c0814b0ec9 0xe541cd859092ab 0x187e30f86e892af 0x292374c7030de1)))))) (q (q (q (q (q (w 0x1bb2378c05700ba 0x80c0e847038e1e 0xed24acc1150e1f 0x256e26484cf0796) (w 0x1bbc4aec70d0cd9 0x13fe38084fe92bf 0x25862ec85d5108d 0x258440a85d31035)) (q (w 0xaa4158831c92c3 0x2596342834292c7 0xd0c4b3c8af0619 0x25ae384860e92d3) (w 0x25b611380030ca6 0x17aa2dac5b50bd5 0x1c34377496f8922 0x25c6139858e8ddf))) (q (q (w 0x189631286ed0b31 0x2072376c39d0075 0x20524b9c8490bb2 0x25ce4b985cd0b9e) (w 0x25d642782e90fc5 0x25de2e585cf1035 0x25dc42a85d51039 0x1eac2eb881a92ef)) (q (w 0x17742ea87b892f3 0x183c001497992f2 0x5e4005460f8c22 0xb1c43f85ec8c23) (w 0x25ee12b827090ff 0x25f617382e90e99 0x19fa4bfc8af061d 0xbac4b746238c46)))) (q (q (q (w 0x13fe24884ff0cff 0x25be03080630ab9 0x16342c78397080d 0x17402f855c9303) (w 0x261617483469307 0x9c24c3c5610ab1 0x9b24c4c2290496 0xc8c302498b84a2)) (q (w 0x18024c7c5b3131b 0xba43b949918ac2 0x17442e787aa9327 0x265e146859c932b) (w 0x26662eb85db0a15 0x74247dc4dd11f5 0x2384162499b819e 0x267e1578604933b))) (q (q (w 0x13224d0c5b30c09 0xae430049a38302 0xac11a49a58c0e 0x18413849a784e2) (w 0xa3418649a992f6 0x26b629d858a9357 0x1a4c354c7090d51 0x26c62d985ea935f)) (q (w 0x2a351c7090d45 0x1ffc0bc89b3811a 0x182c0ea81d100b6 0x26de29985ec936b) (w 0xb1a4dcc3310c09 0xbac3f449bb8452 0x26fe21484ce937b 0x2706015802f08f5))))) (q (q (q (q (w 0x162a4e1c44f06d1 0x257435e49c58a86 0x271e24385ea92bb 0x9c24e4c5410be1) (w 0xac41a849cb84a6 0x25ac34949cd86a6 0x74a349c3610006 0xa84170496b8102)) (q (w 0x27461508320939f 0x18024e9c3230c0d 0x188c18649d588a2 0x203c0aa875c93af) (w 0x276e1c7837a93b3 0x13f246dc8db09f1 0xebc26549dd87fa 0x114c2d449df89c2))) (q (q (w 0x278e2e5890c93c3 0x13e24f2c8e1068d 0x27a60db89e790f6 0x27ae26783cb0991) (w 0x16c24f6c0f9036d 0xa5416e49ef8542 0x27ce386864893e3 0x27d62ea85d90a15)) (q (w 0xa34259895d0589 0xea4349495d8822 0xe3429749f78746 0x234418749f9872e) (w 0x131c03183b493f7 0x23cc0dd49fd8992 0x23741a149ff858a 0x1eb420887aa91bb)))) (q (q (q (w 0xc82500c4ef09e2 0x14e42c84a038aaa 0x117c47f84fc940b 0x2826108834e940f) (w 0x218c35ec9f30d79 0x17ca4f9c15d096a 0x14cc2c84a0b8b9a 0xd1c2f68273141b)) (q (w 0xae418d4a0f85de 0x21ec27e4a11855e 0xfd450ac1b91427 0x52c0db4a1780f2) (w 0x3e424288ec9433 0x10741d94a1b93da 0x233427c4a1d86d2 0x1b443794a1f8966))) (q (q (w 0x1a92510c6c10b2e 0xc1d686190d06 0x28962b285569447 0x16aa513c20903a9) (w 0x5ac0e94a298542 0x28b610481cc9457 0x239435a4a2f8102 0xc7a518c2c511cb)) (q (w 0x23cc1624a338646 0xd3a51ac1b711e7 0x21d427c4a37867a 0x23ac0dd46b38d66) (w 0x284c0db487588ba 0x23b647681b69427 0x1ac0334a39820e 0x274612a89d09477))))))) (q (q (q (q (q (q (w 0x13f251ec5bf0b51 0x1a6c1b04a3f87de 0x290619e8a088d37 0x19aa521c5d50c19) (w 0x172c306466b9102 0x1ad636886b49103 0x11d2339c6910ce5 0x2a2522c471005a)) (q (w 0x19cc1644a4780e2 0x13ec43d81b89493 0x293646684fa9497 0x1be2527c107036d) (w 0xd842db86990d8a 0x1b2c474845c94a3 0x295606782dc94a7 0x295e298802d05c1))) (q (q (w 0x29662de82970b55 0xdea52dc6c709ed 0x14a452ec52b005e 0x29862a2852894bf) (w 0x1802531c5390be1 0xa5c2d64a658b76 0x57425a4a678b7a 0x117c47f84f694d3)) (q (w 0x1a6634c836094d7 0xd82536c4010b1d 0x1b4436049af935e 0x29be08382c48d83) (w 0x1802538c0eb08ad 0x1941d94a7389ba 0xd0a53ac5590aae 0xc8c1a64a7790de)))) (q (q (q (w 0x29ee29c858a94f3 0x29f60e8805b03a9 0x24e253fc0790371 0x13b44df49398bb6) (w 0x27be2eb89ee937f 0x273a531c5cd14c5 0x87c12649cf8bae 0x9362888534843f)) (q (w 0xeb229ac5130b6d 0x144429b43ad86b2 0x16de28985b88a6f 0x106a148c2210521) (w 0xd6c20b441b86b6 0x10661ad8418882f 0xdca115c21d0455 0x88c282437386ae))) (q (q (w 0x1416087894e8447 0x288a2dcc08b1395 0xd644fb494f86b2 0x185e30b800293ef) (w 0xa30cc6190005 0x185400146138c26 0x185632982268007 0x89a329c655044d)) (q (w 0x196411346558cae 0x195e34a8360844f 0x15da1b0c69706c1 0x1b942bb46598dc2) (w 0x15de37385768d2b 0x18b2320c70d0c81 0x1b4431c462d8dd6 0x190e36886428c73))))) (q (q (q (q (w 0x18ea317c6910c5d 0x1a44322463b8d22 0x1a4638486d48c8b 0x197234bc7090d39) (w 0x1c2c309465d8e12 0x194e38586528c27 0xa32bc70b0cad 0x1b8c32a40038dfa)) (q (w 0xd8637183608cab 0x1ae231ac6c50c69 0x1b1430b469d8d8a 0x1a6636286988c2f) (w 0x1862332c6830cc9 0xd7411146198d06 0x7ac50b42238a1e 0x1ae60f38a1a8d07))) (q (q (w 0xd0a362c6790619 0xf542c746d1864e 0x1b861c188848dab 0x19a2371c6bd0371) (w 0x23c422e46698c2e 0x1b1432446e58bd6 0x1b9e0a68a4e8d8b 0x2782375c5671389)) (q (w 0x112c2d846fd8892 0x5a418e47098b56 0x48c08e800a8e17 0x278606784328e1b) (w 0x1b6250bc0d50865 0x21bc2f64a1b8c32 0x9cc299886f868e 0x16b2511c58f0b16)))) (q (q (q (w 0x2a0e1448a818812 0xb6a542c0070319 0x221a543c5f30a42 0xb8c53c48878512) (w 0x2a261bc847a94f3 0x1172545c11f0015 0x121c07c84b31252 0x3ec3724a8d8822)) (q (w 0x2a3e35e84b28dcb 0x28d2548c44b0c09 0x3ec22e4a93851a 0x2a5e013800a952b) (w 0x1b9244bc289112d 0x158453a46e585d6 0xd0c4c785ea9533 0x1adc477868f0dfe))) (q (q (w 0x2a6e2ed860c931f 0x1b7632986dd0499 0x75250dca1b0445 0x1a145074a9d810a) (w 0x2a7e325864710da 0x181a2e1c5c30c01 0x28842584aa18572 0x2a8e014847a9443)) (q (w 0x236a552c3cb0aad 0x26bc20c4aa783f2 0x26be1ee84f68833 0x932554c4f10c19) (w 0x13a41b44247848e 0x2ab63038aab89ce 0x2752557c33f0c05 0x7fc1a149d5889e)))))) (q (q (q (q (q (w 0x2ace19e83509563 0x11e423880cf086d 0x2ade29d8528956b 0x271255cc3750bb2) (w 0xa141a84abb8bb2 0x2ae255fc33d157b 0xe342c54ac18a0e 0xe5c2c64ac38722)) (q (w 0x141c2ab4ac58b1e 0x16fc20f85a8958f 0x14d42f34ac98baa 0xd5619e83549597) (w 0x16aa566c3750a5d 0x2b4614b8acf8b82 0x17aa569c3cd0769 0x105a123c5e7048e))) (q (q (w 0x3062cc85970182 0x105e2b183af0aad 0x13e2544c1291511 0x132a56ac3431192) (w 0x19841154ad78762 0x2b6e2e9860c95b3 0x2b7629883910a55 0x13e256fc5fd0639)) (q (w 0xc9c5534a5394a6 0x2b862fd85a8954f 0x141c56383cb14e9 0x17641bc847895c7) (w 0xc84155831e95cb 0x2ba6561847095cf 0x22ca575c66f036d 0x2ba4576c3950736)))) (q (q (q (w 0xa6c2d54ae98ac2 0x5c418f4aef8b82 0x2bce342834695e3 0x116a57ac0d105b9) (w 0x174c4384af786de 0x17641ba8ab490e3 0xed42654ab586ca 0x29d429d850a95f3)) (q (w 0xb6a57dc5611166 0x183257ec5d70542 0x137c1b44aff8b9a 0xa141a94b0189c6) (w 0x2c162b386009607 0x2c1e17082a905bd 0x13f2584c1230466 0xb8c2f94b0b88fa))) (q (q (w 0x126424a8368961b 0x14a41c78a5e892b 0x128424f8368961f 0x2c4e18183529623) (w 0x216622783cf10b1 0x2c562e282f90be5 0x1812512c3af1449 0x2c662e28b17866a)) (q (w 0x281a58dc4ed0c19 0x17d258ec1e701f2 0xa4c18e4b1f85f2 0x2bde2088af69643) (w 0x2c7e2e585bd163d 0x2992591c42f0b61 0x3dc0db4b2591f6 0xf541e684c6964f))))) (q (q (q (q (w 0x2cae46384fc9653 0x17d2596c3cf06d1 0xa8418e4b2f85f6 0x16f414d85ac9663) (w 0x180c19b84ea9667 0x16aa532c5bb14ca 0xdca50bc5a9142e 0x18644a786a106be)) (q (w 0x12cc00d804f0172 0x6e22e845b0962 0xda2027c2371109 0x121454a40b98896) (w 0x2a562fd85f08d43 0x170e47d85c306d1 0x6a59acb010995 0x2754251401b8822))) (q (q (w 0xd1a59bc56115da 0x35a59cc5ed0afa 0x1c0427c4b3b81ce 0x2cf61b284ea8e03) (w 0x2cfe13b827b0c35 0xb125a0c3310635 0x41c0dd4b438b2a 0x2d1e1f488b2968b)) (q (w 0x14ba5a4c213069d 0x60c4e84b4b8a66 0x2bb44ea836893a3 0x219c36949d58ac2) (w 0xd8c1b384a2969b 0x2d461038350969f 0x6a5a9c2a50641 0x13e436388ef0d76)))) (q (q (q (w 0x2d56144859c8037 0x13f25abc6990df1 0x10942644b598906 0x2d7635a86f296b7) (w 0x11725afc5671349 0x104422d4b618822 0x2d96451831c96c7 0x6a25b3c11d03a1)) (q (w 0x17142fa4b698672 0x2db62e2860496d7 0x17ca5b7c0f713e5 0x3dc4ff4b718b8a) (w 0x2dd62e0860496e7 0x162a5bbc5c10c05 0x10d25bcc36907aa 0x17bc2c54b7b81aa))) (q (q (w 0x18325bec5670c02 0x44c0ea4b7f8ba2 0x2e0e1cd85449703 0x2a5c2c1550965) (w 0x1c5a5c3c02b019e 0x1ea25c4c753040a 0x13f25c5c7b50ae6 0xc7a5c6c2ef169a)) (q (w 0x2dc46a4b8f849e 0x8fc12f81330882 0xd140ce819b0966 0x1a3c32286bb0686) (w 0x4ce19386d30d8e 0x1eba11fc1650015 0xbbc3dd48d583f2 0x2e4e12883209723)))))))) (q (q (q (q (q (q (q (w 0x15725cac0610015 0x9fc1374b978a0e 0x2e6e125826c9733 0xc825cec167047d) (w 0x8143a9425584aa 0x1c5a5cfc71709ae 0x56430c4ba18506 0x135c5534ba382ae)) (q (w 0x244e3058912974b 0xc825d3c1df0689 0x22cc3db4ba98556 0xe6c2b9856f0f6a) (w 0x287a5d5c7a9072a 0x111c2664bad89ae 0x1a0c1b48149089e 0x14a438b85630a9e))) (q (q (w 0x281429c82830b16 0x182c5c58bab08fa 0x1ecc277876f0f5e 0x13b459b87a90aea) (w 0x1a0c5d04baf9716 0x1ea43b7814d1743 0x1ebc59b875309e2 0x275423e8b5f09d2)) (q (w 0x142c55289909763 0x2ec45d9c5390bde 0x27542c78baf0f5a 0x2ebe5c588b30ac2) (w 0x22cc2b08bb313a9 0x15845c54bb19716 0x2cdc55d860c9767 0x2e2c5d58bb11766)))) (q (q (q (w 0x15d43d44abb975e 0x114422385a8975f 0x2ece132855a9763 0x248a5dacbaf0f65) (w 0xda42b1858f04c6 0x174c28385311762 0x2e2c5d58abb176a 0x1edc2b787a89577)) (q (w 0x9ba55dcabb176f 0x94c0334bb9810e 0x1edc42c8b5e80cf 0x1eda5ddcabb0ade) (w 0xda4228856f1322 0x2aec42c8bab1776 0x2eee128831e9577 0x9ba55dcabb0f51))) (q (q (w 0x2e2a5dec5210b12 0x111c2194abb9576 0x94c11a8270977f 0x2f0e22889909783) (w 0x24aa5e2c51f0b15 0x21e2495cb630822 0xbbc2f54bc791fe 0x2f2e19f86049793)) (q (w 0xd1249ac0f91269 0x13f4369868f13a6 0xa0438b87a50402 0xfa442c840104e6) (w 0x11f42b18a7b0b1a 0x15d43d985390f5e 0x15cc3da856f0f6e 0xa0c13749d38f52))))) (q (q (q (q (w 0x9c25e7c407179b 0xbc5e78a7b0aa2 0x12541bd8a5f0052 0x2eac2e6853913a6) (w 0x1ecc2b987b51576 0x1ea42b787b70aea 0xda42278bc293a7 0x1edc2b987b51756)) (q (w 0x18325d5c7a90ade 0x2aec5a7846908ce 0x2782234c9d31756 0x16bc2ef49d3888e) (w 0x23342584abb8a12 0x24a422d4b4f89f2 0xa6c18d4bab896e 0x2f3e0bb800a9787))) (q (q (w 0xf341d94bd182f6 0x12a25e9c55d0ab2 0x2b2a253c4a706ca 0x79c3d744a996ae) (w 0xbf41a74acb8ede 0xc725eac33916af 0x176447e4bd7854a 0x26543dd4bd98b9a)) (q (w 0x6c24cac491090a 0x2c8a5edc1af018a 0xc6a5eec00b1146 0x6e25efc31f01a2) (w 0x7dc3a74be1829a 0x2f9647d84c897c7 0x14c4299822910fd 0x113c2644be78a52)))) (q (q (q (w 0x2fae1e4840697d3 0x2f925f4cbe906d1 0x2fb623d8475071e 0xd1a5f7c97f0689) (w 0x33400548e391c6 0x16c415785a897e3 0x249608f892497e7 0x11ec23a838f06f9)) (q (w 0x2fca5fbc42b17eb 0x93c5734bf98852 0x2fa64f58be897f7 0x86a5fec22f05bd) (w 0xb9c4714bff8502 0x30060ff874091c7 0x300e19381f50689 0x742602c17d0c21))) (q (q (w 0xc843e04c07823e 0x14ba604c289051a 0x13943ae4c0b8736 0x303e0be81d2981b) (w 0x181430183d509d5 0x304e146859a9823 0x11e260ac28d0585 0x267a1c8c39b0722)) (q (w 0xa42984c178556 0xdd45f44029804e 0x132a5f4c47b08ea 0x306e0b58c1989ca) (w 0x307600280090259 0x2fc25e4c4871791 0x307e16f82db0246 0x2a610c4490869)))))) (q (q (q (q (q (w 0x2a445f24c238222 0x2832548c36509ba 0x36c0cd4c2587d2 0xaac30140db829e) (w 0xaa42f9414f8aca 0x16ac0a783690736 0x53e2e58bb10b76 0x16ac0a782a90be9)) (q (w 0x11720a7c5cb0b76 0x7ac38d4c27820e 0x1d6a614c7dd0ee6 0x30ae3e087770296) (w 0x1f3c3c2814b0ed1 0x30be08389fe985b 0x30c6396827f0fcd 0x444619c08d03a9))) (q (q (w 0x24260bc8908986b 0x2a5a61bc8c70de5 0x2a5e136826b00b6 0x181a61cc411143d) (w 0x2f7c54b4c3b89a2 0x45c1704c3d863e 0x22c4d94c3f845a 0x310e1fa84fa9883)) (q (w 0x133a380c7010bd5 0x2b741bd4c4581aa 0x3126283852a988f 0x2a72625c2b10635) (w 0xdac2984c4d8412 0x31462248432989f 0x2022625c2a91895 0x1f1a629c3f507fa)))) (q (q (q (w 0x12443a04c5597a2 0x135c3aa4c579056 0x15842c64c598f8e 0x31760b28c0698b7) (w 0x301a5fac42d17e9 0x75a603c4f102ee 0x31860928c5f811a 0x318e2ee822d05c1)) (q (w 0x1cba632c3f509f9 0x2d82633c80d07ea 0xf4c03846b38d66 0x15a2634c0a50156) (w 0x180c1288c6b87aa 0xad46258c6d8c0a 0x31c6156831a98df 0x1f72639c25117a5))) (q (q (w 0x9442ae4c75890a 0x31e6015888a98ef 0x256a55dc5d31575 0x266e00484ef1336) (w 0x16b412885d30a11 0x2f5c0698bdf0b5e 0x180c635860497af 0xd3a63dc2b518d7)) (q (w 0x3142637c32d18de 0x16bc2ea8c7d897e 0x8c41374c7f8b56 0x20c0054c818052) (w 0x160c2024c83810e 0x9ba2c1c3d1072e 0x2fc4642c0250056 0x182c16f82db190f))))) (q (q (q (q (w 0x2cb62298b2c9913 0x322e2b8822f0f01 0x32361d881730995 0xce1c480110065) (w 0x13ea1c4c367080d 0x17412b4c8f87e6 0xe409f4c9184de 0x3256198834c9927)) (q (w 0x2a862b08aa11321 0x2cb63018b2d0c0d 0x180a64bc5390b19 0x1e0264cc5c5066a) (w 0x32765318c9b8ae2 0x1e0c25684eb089e 0x14fc47d8aab0ef6 0x2c641ea85c50b22))) (q (q (w 0x327264fcc990ac2 0x173464d4c9d90b2 0x7fc5a684f89943 0xb8c17f87330ee6) (w 0x17c42f9847d1622 0x2d3626885c51942 0x327c13985850efa 0xf542b08783193a)) (q (w 0x32762e28b191932 0x327e4c885710f05 0x180c2b08ca10f05 0x17142f885f90562) (w 0xe0c24284189943 0x13e414683c501ba 0x36c0ce819b09f6 0x1904463830d170a)))) (q (q (q (w 0x1a1c34686770d76 0xc9c0aa83430d0a 0x23ec555877b0e9e 0x1df40ff860509a2) (w 0xbe43b987330ede 0xb8c15882ff0602 0x14fc2e2877f0eea 0x1dfe2b0860281b7)) (q (w 0xc342ce83230a06 0x1b0c35f86230dd2 0x1d3c2088155170a 0x134447d8aab0ef6) (w 0x1e1c1468c9f0f0e 0x173c2e5876f0ef2 0x14fc06d85f50ba2 0x171453187811942))) (q (q (w 0x327a06dcc9d0ee2 0x140e29c87810bde 0xcec3b989711749 0x1d3c1b485670c06) (w 0x2aac42c844f0ef6 0x17bc3be850311f6 0x11f464e87710a7e 0x17fc2c5450381b6)) (q (w 0x16441398b4c8bdf 0x22cc3c185670efa 0x17142f7860310b2 0x36e28180db10b2) (w 0x18022f7ca0b1935 0xac42f749718b8a 0x17144c887830c0a 0xda206dc50301b6))))))) (q (q (q (q (q (q (w 0x9cc43345038806 0x219e0ba84c88bdf 0x2d361cd838f10e1 0x285a5d2c4ed17d1) (w 0xde41d983670b82 0x174c032829d0016 0x108c51e4be98a0e 0xddc5f483af06d2)) (q (w 0x141c2e9829d0016 0x1c2194a3d80ca 0x10b40054be986f6 0xebc5f44c9b86f2) (w 0x10bc0054be986d2 0x2fa41b1837714ea 0x28f42d887091936 0x141c2e9855300ca))) (q (q (w 0x2fa62b08902947b 0x141c51e8c9b8ab2 0x28f45f48ac6947b 0x1b9624386e4947b) (w 0xda2563c507029d 0x2a64ec5630a76 0x16ac06a8c9f8462 0x14c42e085d30b52)) (q (w 0x94c51e85070ba6 0x151251ec5071936 0x121c3a14c9b872e 0x121441b4ca18906) (w 0x1cfa3a6cca10e9a 0x1f62650c8110922 0x328440e4c7598ea 0x12143fe4ca18e9a)))) (q (q (q (w 0xabc16d4ca38e7a 0x20c42428746994b 0x1d2c2428834994f 0x17602e826a9953) (w 0x9ba455c2531155 0x28f43c3405d80ba 0x2d845ae859c9957 0x76c5934cad8822)) (q (w 0x32be2ba8842964f 0x5dc658c2990639 0xc7c1278bf09967 0x19943524cb5863a) (w 0x1c54100877c8d4b 0x3a40a3489f913e 0x32e62e48368996f 0x234e19381f911a5))) (q (q (w 0x129265dc10b1845 0x274a65ec36306ce 0x13b446c446588ca 0x274e2e88b1491b3) (w 0x306a44fc89f1851 0x8445ea4b1589de 0x2f662ed8bd89837 0xca490c5cb1241)) (q (w 0x174453340338476 0x299e2ed8a888477 0x28aa539c5bf14e5 0x17545fc4a2b89de) (w 0x249627889249513 0x24225fcc1111899 0x4a4631490989de 0x10661ad84189853))))) (q (q (q (q (w 0x266a58ec4851639 0xa945eb499b82f2 0x2c262ed8b08854b 0x4ca57dc36315f5) (w 0x18ac03f413382aa 0x16942854bd78006 0x945514c4d8a4e 0x318e1168b069547)) (q (w 0x32fe00280070309 0x1322660c33b069d 0x141c52e4cc389a2 0x230a52ec8710ba6) (w 0x55461c4cc589e2 0x145424c3989ae 0xbc2928234950b 0xbd419d834c805f))) (q (q (w 0x1c4c1fa875a8a4b 0x154c0328256998f 0x3246648826a9993 0x1832665c11d13e1) (w 0x13f43be4ccd89de 0x33461178950999f 0x2d9a669c5bb0be5 0xa8c1704cd582ca)) (q (w 0x7cc3ab4cd7823a 0x336e0308a9699b3 0x33762958add0a89 0x2bd608e8af516cd) (w 0x73266fc16703a5 0x3386045826d00c2 0x742671c6fd142d 0x3744424ce58226)))) (q (q (q (w 0x28de1038a3681bb 0x339e60f822d0015 0x339a674c70d03a9 0xae42f94ceb9996) (w 0x1c941fb880099db 0x17cc15782dc87ef 0x176c5fe4cef8ba2 0x9941298ce897fb)) (q (w 0x311c2984ce98c16 0x207c5b08810988f 0x30f2679c83519e3 0x10942664cf584a2) (w 0x33e62a8858c99ef 0x61a32ac6550d01 0x1a065ef831f00c6 0x31160c08c450639))) (q (q (w 0x9b267dc5d70b59 0x21c1384cfd8506 0x2bf401582dc99ff 0xe3c4e14afd8542) (w 0x2d82680c47508f6 0x16143014d03890e 0x14241bc852e9a0b 0x342611782da9a0f)) (q (w 0x10246614d0b8bb6 0x176c14982dc9987 0x343e2b687809a1b 0x2c6a688c181152d) (w 0x3ec43f4b1b8baa 0xb1243fc2eb090e 0xcd418e4d13851a 0x18403289be9a2b)))))) (q (q (q (q (q (w 0x34662b7873c9a2f 0x221268dc60b1901 0x13b43ff4d1d88fe 0x348614a82da9a3f) (w 0x2274691c14b0ebd 0xcec48d4d258372 0x334e2e58cd29a4f 0x207a694cb110bf1)) (q (w 0xda2695c801074e 0x15cc4024d2d8802 0x348e0ae8d229a5f 0x349a698c5710f95) (w 0xcc43014d2785fe 0x8a4125826a9a67 0x41c07b873e9a6b 0x7dc0f987109a6f))) (q (q (w 0x34ee12b826c9a73 0x1d3a69ec005004e 0x8d269fc15502ba 0x3e43e14d419a7a) (w 0x1eaa6a1c7370ee2 0x34de69b873501f2 0x35160f181e70e49 0x2fb26a3c49109ed)) (q (w 0x23625f6c4ed0852 0x2c9a1cac38d072a 0x8341a848d98296 0x352e01281d09a93) (w 0x353617381e50685 0xc2c186804d043d 0x43c08c800a9a9f 0x34263058d089aa3)))) (q (q (q (w 0xf5e0d483d70359 0x304a6a9c4d11541 0x13943024c138822 0xd426aac80f0eba) (w 0xa8467d4d5784fe 0x35660448cfc99f7 0x13ca6adc07304dd 0x34dc5494d5d8366)) (q (w 0x32845c64d5f8f56 0x2e3639f8811103a 0x2a6b0c2ef1561 0x35960e98d6382ce) (w 0x28fa6b3c3b10ab9 0x45c16f4a3f891a 0x8dc1154d698466 0x35ae0b68cb0846f))) (q (q (w 0x2e4a6b6c0190455 0x2240e94d6f8196 0x35ce32e822a9ae3 0x9b200cc0190c2a) (w 0x35de4c18d7584a6 0xec4041806b00cd 0x20c4a6406782e6 0xa60148c46929b)) (q (w 0x183a6bcc16712d5 0x14e45054d7b82b2 0x35fe3398c149afb 0x7326c0c1ed1021) (w 0x10ca6c1c10b02ca 0x10626c2c5b10e12 0x1cc5cd43838706 0x361e0dc830f1737))))) (q (q (q (q (w 0x1cfa6c4c56f0ff9 0x7840f3875d1836 0x36362b988169b17 0x2062499c5711265) (w 0x26746a64d8f8ade 0x1eac39f8d3705ce 0x364e081860e9b23 0x365615582a91235)) (q (w 0x361e32386771b0d 0x365e40b85730ff9 0x366e3018d998ac2 0xff46cec8cb068d) (w 0x367e6c4881887fb 0x36861cf83990b21 0x20544b08507159d 0x366440c85690ada))) (q (q (w 0x1704302860309d2 0x1fa567c593067e 0x368e04882831b1e 0x50409e80210dd9) (w 0x1ff26d2c2b1056e 0x18a46d1872114fe 0x3f408180490c26 0x19dc50c81b9061e)) (q (w 0x1fb41a286850c8e 0x9cc0a583270f26 0x2b3c3ae87d90f56 0x23ea314c7c30ef2) (w 0x9c11a4da3958a 0x26441e7858e804f 0x17d42848b110ac2 0x16ec49085cb0a72)))) (q (q (q (w 0x369e17188f719a6 0x369c1a18d870d09 0x1f0c3ae814b064e 0x248447b4da78fb2) (w 0x205c40a83430a0e 0x361c2b5856d0d0a 0x12e42d649218fb2 0x369c49088189b53)) (q (w 0x1d740a587d9064e 0x18a43bc8acf0f86 0x24862dd8a808c53 0x16cc2dd867f1039) (w 0x203c272833f0c0a 0x1a24323886d10c6 0xb9c40883470d0a 0x122c20c4a8184e6))) (q (q (w 0x12cc16284f90516 0xeec493861d0d8e 0x2bac324864b0c8e 0xdfc0ae886313e6) (w 0x13442728aab101e 0x1f0c40985c10c0a 0x34dc408833f0b26 0x1eac3ec873f05ce)) (q (w 0x3532567c6290ef2 0x52c59386470d0a 0x1cfc567875d064e 0x1f643d587c30c52) (w 0x15c440b46298ef2 0x369e01c80aa959f 0x1de26d5c33f16e9 0x2e12540c7ab1502))))))))) (q (q (q (q (q (q (q (q (w 0x152c2cc4dad89ae 0x181455085b3102e 0xc2c6c48819067e 0xd1434286770e06) (w 0x1eac40d828d0fb2 0x10f42db454b84e6 0x146411e80188b6f 0x23dc2f488a51a26)) (q (w 0xa343c98813103a 0x1f6419287ab1036 0x263400cc5b30b8a 0x1a14344818b10da) (w 0x36be2b68972931b 0x26341a38b6d11ed 0x26363ec832304e6 0x15cc40c8aa1102d))) (q (q (w 0x26342a54db18ade 0x23dc2e28d548a97 0x9ac1148c15067e 0x361c185815d0496) (w 0x206c146818b0cee 0x20526aac1910f56 0x17145e54d878ae2 0x3554342834311ee)) (q (w 0xaf26aac7d90f86 0x643024db381d2 0x1a14344818b10da 0x189200cc3230f86) (w 0x17a436c86ff0446 0x23dc1a3857d167e 0x1f643c98813103a 0x20642e2856d0ad6)))) (q (q (q (w 0x1eac40d828d1b32 0x181430385b30f86 0x666aa83230032 0x622becb110bed) (w 0x18a43bc87c30a96 0x18342e689488033 0x159c2bf88188c4b 0x204423e8b1110f2)) (q (w 0x18943058db58bea 0x1802312c5c50c02 0x189447b4db59b6a 0x231c1a1834505c6) (w 0xc3433e86770d0a 0x52c3d5881b051a 0x1f0c3ec875d064e 0x18a43bc80190c4b))) (q (q (w 0x1d746d5854a8033 0x1a1433b830d0296 0x1de43ec8273068a 0x36de69a830a8a97) (w 0x1a140c58677114a 0x1f0c40e88f70686 0x36e614487d90f56 0x35546dc85bb1795)) (q (w 0x16ec2e58db49797 0xd0c1a282e311ee 0x19f433b88c70d0a 0x1d74312814b061a) (w 0x1f643e1854b1796 0x152e00c82890ef2 0x642a58323133d 0xa34314881a8033))))) (q (q (q (q (w 0x152e3d587c30512 0x2632312cd910ef1 0x1cfc3bc8d371502 0x1f6431283270eba) (w 0xc9c6d5875c8c53 0x152c00c87d90c4a 0x154c2b4498d8f86 0x13341e68d9904da)) (q (w 0x27fc6af80730292 0x19c43278863101e 0x1bbc2d9859b0812 0x1eac69b8d130cda) (w 0x206c30286070f86 0x18941918629131a 0x1f0c00c873f05ce 0x152c3bc87d90f56))) (q (q (w 0x10e41dd86928033 0x3f4081804b0c4b 0x29a425984f909f6 0x1b044638863113a) (w 0x574186867d0c9e 0x2aac407837f1022 0x1e4c40987ed09ca 0x259a314c4d10ef2)) (q (w 0x275c36949678296 0x40c020860e931b 0x52c50c81b901fa 0x193c0ce825f0c2a) (w 0xb94186867d0c86 0x204c3f683450686 0x13443ec87ab0f26 0x18a43ae89670296)))) (q (q (q (w 0x1892314c7790f56 0x13ec07e81030092 0xc4453484b309f2 0x1aec46381b70372) (w 0x1a1434686470cee 0x233c534462582ba 0x183c024804b0622 0x6dc0dc80fd0206)) (q (w 0x103c249496782ba 0x249c36384b309f2 0x206c4b386490c8e 0x1854113869d13c6) (w 0x23dc17482e50942 0x1e4c40987ed05c6 0x5741bf812f0f56 0x100c6d344938fb2))) (q (q (w 0x9ec3908819041e 0x259c039861504f2 0x1e4c40987ed0372 0xffa34ec27302ba) (w 0x1a9c10f8279074e 0x195c3318227167e 0x10e41dd86990d36 0x12cc27c84fb00a2)) (q (w 0x249c363831114d2 0x1a7432486470cf2 0x5743128493068e 0x2aac407837f1022) (w 0xc94193875d09ca 0x1e4c40987ed0c52 0x13443bc87d90f56 0xc9421c804e8927)))))) (q (q (q (q (q (w 0xeec25982c109f2 0x18743638d4d068e 0x191c3128aeb124e 0x218c4f986490c96) (w 0x203c1bf881102ba 0x204c3f684e51556 0x13e17384d10f26 0xc9c0a586c511b1)) (q (w 0x1cfc69b804f0eba 0x1f0c2a580190926 0x36043bc87d90f56 0x1ff200cc7d90ef2) (w 0x42c462404f9b62 0x2042160c1d103a6 0x30d46b244938402 0x22c11f454b9b06))) (q (q (w 0x80c61a854b0582 0x152e2d989908583 0x1062312c4d711a5 0x7e440844198746) (w 0x19dc6db8c148c53 0x181234ec28d0316 0x10e420c46c58b76 0x12d427c8a3f0516)) (q (w 0x1a74463830d1b5a 0x1a1434686770d76 0x204c40e88f70686 0x7e426b83270f56) (w 0xba44bb428b8fb2 0x1a3c31183431356 0x27640fc84fb0da6 0x2b141f488fb1022)))) (q (q (q (w 0x1d74268858f0c1a 0x10e664787fc8833 0x23dc1a1868d118e 0x36bc306469d8fb2) (w 0x298c6c349678bc2 0x14fc45985c5102e 0x267c21c8818933f 0x13ec23e8ca107d2)) (q (w 0xd1c34688c709f2 0x7fc55584d104e6 0x10e6160873f1022 0x15c43698d7f12c1) (w 0x298c6a0499f89f2 0x3244114899f1942 0x17ec2b0860d102e 0x2aac2688957158a))) (q (q (w 0xb9c21c881103fe 0x13c3d582c10e7e 0x367c3e187d90032 0x1c841fa87fc8873) (w 0x13c26888d30506 0x1f0c21c875d1022 0x1ff24cfc2730fb2 0x234c4cf881907e6)) (q (w 0x1d7402784d11022 0x9cc3ec87c30872 0x34f42918234933f 0xfa42b08c910b22) (w 0x231c27d84190c1a 0x1a741a188190d1a 0x13443d5881103f2 0x10e43ae8327009e))))) (q (q (q (q (w 0x23dc4cf87d90f86 0x10642b08ace8d3b 0x259c306881912e6 0x1f0c193804f0f56) (w 0x1f6434e85e1133e 0x26aa20cc4390eba 0x367221cc6850cee 0x363a249c49307ea)) (q (w 0x9cc24987210506 0x15846c6469d9022 0x2aac34e8d8f158a 0x124c390469d89a2) (w 0x206414582730506 0x1a743ae89d90ade 0x13c26887d911ee 0x13bc40788110ffa))) (q (q (w 0xa2e3e180190832 0x1c842e28b0d0925 0x363c139853f0506 0x1c82249c4d11556) (w 0x15bc1fa88190506 0x9cc249875d11a6 0x2a54562449389a2 0x2aac6c7853f12ae)) (q (w 0x206c14489208d3b 0x1aec4d5830d1b5a 0x97c37048f78cee 0x13e41728441078a) (w 0xd140cd819d09f6 0x1a1431f86c70686 0x276419381f911ee 0xa2c249869d0eba)))) (q (q (q (w 0x13bc3fe880f1022 0x13c26884190c16 0x204c3f687d90032 0x663d587c30f26) (w 0x1812027c2811b3d 0xcec1a6825f856a 0x188c4d5428b8032 0x203a20cc6d3078b)) (q (w 0x194443188d9181a 0x34dc65084f90da6 0x204426887ab0e7e 0x64027828a8927) (w 0xcec17e834c8517 0xa2c0278d8b0926 0x124e40887c30032 0x206440b85b30efd))) (q (q (w 0xfd42b7857309fe 0x76410587210e7e 0x1ff419d83511a92 0x1eac40884930ef2) (w 0xa2c02784d1103a 0x349c6cf404f8032 0xda200cc019009e 0x13e2c7895707aa)) (q (w 0x364a145c1571af5 0x123427b449381fa 0x18fe17f834e89ff 0x16de2cc85b70b39) (w 0x1a4434ec6fb0446 0x26b2370c6150c36 0x23ec30246fb93f2 0x1a7636c869c8f27))))))) (q (q (q (q (q (q (w 0x1de23d5c5610b1d 0x113c02748139a6e 0x16bc0698c7e809f 0x23de2838c4691b3) (w 0x140a490c5d114b1 0x59c67345038802 0x2b145f5855a92cf 0x174643499f8b1e)) (q (w 0x27661178bfd05b6 0x2246c189670399 0x368c30049678226 0x21dc5c685b304e6) (w 0x32846ae8a2307d2 0x2044306856105ee 0x365c171881d0032 0x225c18649f38ef2))) (q (q (w 0x1a14323867710c6 0x2dda44bc15d068a 0x322252cc5610646 0x203a540ccd11156) (w 0x225c14b85c11b52 0x6430687c314b2 0x310c3fe48979542 0x20441a2868d118e)) (q (w 0x142c131898694b3 0x180c1578d0905b6 0x134444b8a590646 0x9cc14187211542) (w 0x6430685611502 0x143468288b6912f 0xb6c14b82af0556 0x15c440a822f13b2)))) (q (q (q (w 0x644f98897102e 0x176c4a448978ef2 0x180a44bc019112e 0x158445bc2b50562) (w 0x12e422489e093e7 0xa5c2e085ad05ba 0x225e44b881893c3 0x261a52cc9f31b2d)) (q (w 0x16e4129822f0a16 0x332c5508ce713c2 0x296400c8d970c1a 0x67c260818c93c3) (w 0x2a8416c81d7052a 0x182c674826304ca 0x254400c82530e1a 0x176c2b089870aae))) (q (q (w 0x205456780191332 0x225c52c89e10bb6 0x225e40c87d90032 0x1d724f0c2f90031) (w 0x1344555847d154e 0x1714550853f0bea 0x17443e1827313a6 0x105c2e14a598032)) (q (w 0x278c407850b0b87 0x284c575847d09ae 0xa540a582dd01de 0x8b419f800b0eba) (w 0x2b141f48c89165a 0x29644ec87ab1156 0x17443e1860d0ac2 0x274a540c9e10032))))) (q (q (q (q (w 0x24ce40b80191266 0x33aa4e9c8191502 0x20442b08a591156 0x1de449980190ba2) (w 0x206444b89e113a6 0x2a44bc7d91022 0x362444b4933821a 0x1b141cd8aaa912f)) (q (w 0x50a4e9c9e319a6 0x141c56849e18072 0x100c4d64a598bb6 0x17b421f85349503) (w 0x100c2c8443f8bd2 0x171463545358a76 0x182c17b8966952b 0x2a0455649678582))) (q (q (w 0x1cfc4b38720955b 0x7fc10087790eba 0x225c0ec81ed03f2 0x225e3ec88110032) (w 0x259e15582b105b5 0x225a567c2a31645 0x225c660801905ea 0x226c4a9884295a3)) (q (w 0x21342b9880a9137 0x2bae174875292a7 0x166a334c6690521 0x93c578459b8822) (w 0x2236305888c95e3 0x58e001863d02c5 0x18f61ab835b08c1 0x2f611080bd0cd1)))) (q (q (q (w 0xb94110c279068d 0x1e1451e8d0e85cb 0x23cc5274669926e 0x19541954937820e) (w 0x24fc51e893c8657 0x2c361288cfe8cab 0x1d7a2d3c5a7029d 0x222a591c74f09de)) (q (w 0xfbc5034b3f8452 0x20225c6c36d0902 0xea5e5c5730ad6 0xfcc3954c0d873e) (w 0x27a263fcc530e3e 0x67c18e49e9829a 0xe6c25241a7834e 0x321e2fa85f3089e))) (q (q (w 0x2e464be8b910e69 0x26f64be89bd0e71 0x116469b80fb0e65 0x332e1fa87229913) (w 0x182c2e283010be9 0x1b9c26b89e699d3 0xda42b386068dcf 0x158442749e79556)) (q (w 0x15843944ceb90a6 0x1a9c1ff4cff8e56 0x1a9e1b58b4a87ff 0x2d2e30582f705b9) (w 0x2d124f4c4d713d1 0xfa43d54d0591d6 0x1cbc17487169a13 0x34f661284fc9a1f)))))) (q (q (q (q (q (w 0x154e032855315a5 0x61a569c3b10ab5 0x136434d4d4180b6 0x352630c84db89b6) (w 0x288a6aac2931695 0xba456a4d5d87d2 0x5543ad4ad58906 0x14442f34d5f8ffe)) (q (w 0xa5c2854d658a26 0x267e2b0899e9af7 0x1eb26bfc5390bed 0x1ada6c0c80f020e) (w 0x182c45d4a499492 0x362e0ae87a29b0f 0x6aa6c6c06d0355 0x4f226fc4df01d6))) (q (q (w 0xcfc0d64d8f81d2 0x5bc0054d9181d2 0x5b40054d9382e6 0x313a6cec1711b33) (w 0x13bc3ff4da78a02 0x182c0144da98eee 0x1dbc27787ac8053 0x7e410087129b5f)) (q (w 0x18142a88ce29b63 0x13fa671c60b0c06 0xc0448643ef87de 0x24362b18a6c89ff) (w 0x29b617484830bd9 0x1eac2b083971659 0xccc3ad439798b6 0x2bae575876c9b6b)))) (q (q (q (w 0x36de3d482e91019 0x502517c167145d 0x1d6a6dcc49f01d6 0x10442ce4dbb83f2) (w 0x1fdc4424dbd851a 0x1bd2442c79d107a 0xaa42d548df91be 0x185a6e0c60b1b7f)) (q (w 0x15d4417416182c2 0x57c0b04dc39002 0x58623e814082bf 0x1332179c67505e5) (w 0x8a462746758812 0x371632881bc989f 0x7843ab4dc78dea 0x372e2b787e49b93))) (q (q (w 0x213a4f4c1e113d1 0x373e4258dcd9a4e 0x2f8626b866f17c1 0x37460f081eb0e25) (w 0x4fa6e9c33b18d5 0xae42d54dd58056 0x2d5a6ebc60b0556 0xcec5ab4dd9865a)) (q (w 0x2c0e10a8b0296af 0x2f8e6e88be30e29 0x1d826e8c1e11431 0x78437341dd83ba) (w 0x376e2e08c6a8dcf 0x1f926eecc870c09 0x1ce26efc74903fe 0x1cca6f0c1ed03ce))))) (q (q (q (q (w 0x258a6f1c1ed03fe 0x7843984de582d2 0x7cc3a74de783ce 0x85a6f3cde70e66) (w 0x37a61a7834d050a 0x37ae39e84911019 0x37b6415815d0fa5 0x1c426f7c4910fa5)) (q (w 0x37ac1fa872f0922 0x2daa6f8c4f909f6 0x7f43904df385f2 0x7f43894df58e7e) (w 0x1cda69ccd390e62 0x347c3fe4def9bde 0x32842768c569a3f 0x1cf461589ec98af))) (q (q (w 0x37ac1f988609bef 0x1cca6fcc4f909f6 0x1c426fdc1eb03fa 0x37ee6fd871503ce) (w 0x1da26fec4850e89 0x2af26ffc74903e6 0xcf45a44e018426 0x2d8447588629693)) (q (w 0xc745488b7a9c07 0x219e0ba84e510ce 0x2a4609081290015 0x2dee40583f50e59) (w 0x276a62ccc590f89 0x27c2235c02d08d6 0x218c3af49f1821a 0x121440c4e059432)))) (q (q (q (w 0x329c40b4e078e92 0x1cc4242875c994f 0x303e0408c0e9c13 0x2d9a705c1231539) (w 0xe6401e4e0d82f2 0x35aa1ccc0a50152 0xafc6444d6b8666 0x31ee1588c7a9913)) (q (w 0x35e26c1c2031b05 0x13bc6074d79840a 0x33be17c8cee981f 0x341a432c0cd10c9) (w 0x17545f64d0793ea 0x2e962ec8ba497db 0x12a2433c33710cd 0x174c2d444a99aca))) (q (q (w 0x81c5154e0f8a0e 0x2bf62eb8afc9c23 0x2cca514c5d71451 0x176c4ec4b338b96) (w 0x2f860f08be093b3 0x2be21c4c3650711 0x256c21a844906ce 0x2be60aa8bac886b)) (q (w 0x32e63028b5f1971 0x7f439b4e1391f6 0xbd46604e158e32 0x386607c8a189c2f) (w 0xc6a70dcd790015 0x76c3b442cd859a 0x18f43f64e1d8f0a 0x38862b788009c3f)))))))) (q (q (q (q (q (q (q (w 0xa7c0054e239066 0x176c1178cdc9c4b 0x1f0c24187c69c4f 0x21142ba88088f87) (w 0x322c3c14e2990ae 0x21342b888469917 0x36866d0803a909b 0x38ae03c85750e4d)) (q (w 0x2f8c39281dd0ef9 0x1d9470c878083bb 0x386640a87cb0e8a 0x1d9a698cd310f99) (w 0x333a716c7650ae2 0x1c1432888c70376 0x76c3b04ccf8e0e 0xc44194821e9c5f))) (q (q (w 0xc345418b849c63 0xc32541c6770d76 0x15b44174e338296 0x9fc1a64e359066) (w 0x136c03a86189c6f 0x37de6fb877689b7 0x214c40c84831065 0x38ee3e187d29c73)) (q (w 0x38a471ec2810a49 0x7ac4ee4e3f9536 0x4ac0658cb49c83 0x30140e94e43990a) (w 0x391e2b688489c8b 0x35d2032c06504d9 0x378c3b94e498106 0x7f438d4e4b9bc2)))) (q (q (q (w 0x393e1028b669c9b 0x1aca513c089144d 0x22410d4e5189ae 0x93c19a888e8437) (w 0x3896712831c9ca7 0x132c20484d114a5 0x393439c4a53899e 0x764672896b1cab)) (q (w 0x44c0f987389caf 0x7640b381d50eae 0x37243b94e5980b6 0x225c2ee84749b93) (w 0x1cc272dc47d0906 0x1f8272ec1670226 0x94c6b34e5f8ada 0x398620f85ac9acf))) (q (q (w 0x2ce2731c20f0351 0x1b4c365868f10da 0x15fc2bd886e9673 0x2b3a2bfcb3909fa) (w 0x7b43a7486f8bae 0x1dda567cdc903f2 0x132259cc7d703da 0x7b43c04dc989ca)) (q (w 0x1bb409e4e658fc2 0x366456746ed8282 0x39a601c80a69ccf 0x1db230dc3250c35) (w 0x15c43f14e6b89ca 0x39be1018ce49cdb 0x201a736ce6d0fc1 0x39ce2b88e718aea))))) (q (q (q (q (w 0x34be7398d2f1085 0x1ffa67ec08319f9 0xd0a739c8230aea 0xbb41104e7584ba) (w 0x34bc12989868443 0xbb632d8e290a16 0x1f2e3e585750f81 0x15842ab8b5f0765)) (q (w 0x39e61e583b29cef 0x158473bc5571cee 0x142c71482ed1a5e 0x2e3c71242ed8cb6) (w 0x368e2ff8da2971f 0xc8c26888db04e6 0x2e3e19a8b8e9c4b 0x34ba52ac0d514a9))) (q (q (w 0x39f67148e7b9542 0x245c00580c912b5 0x3640cd814b1916 0x324416a82d7057a) (w 0xb8c47d8ac50bf6 0xc9c553834304e6 0x39b46988e2d1c4a 0x191434784e50c1a)) (q (w 0x32626884f90da6 0x75c13280891301 0xc9c18742d58e1a 0x2a9e3eb8c2b0eb6) (w 0x1f844a08955061d 0x1f2c16a8aa70aea 0x15844c38d670496 0x13e436986230192)))) (q (q (q (w 0x39f426884e509c2 0x18342ee88970906 0x38a471f850b171e 0x2a064c65b05da) (w 0x1f5a16ac1810306 0x39da176c7e10aea 0x324697856112de 0x2a82553ce290a16)) (q (w 0x34bc2b085570982 0x324714850b154e 0x34c2d840c98cb6 0x7fc3884aa781a2) (w 0x44c4b58b8f8402 0xbb2645c1d91cae 0x2a698c93d03da 0x7645b381d11916))) (q (q (w 0x7e40ff8e5c9917 0x76402d8e5903aa 0x2b3c0b88e669c4b 0x3246458d309c5b) (w 0x7dc38d4c8b9c7e 0x22472bcdb10eae 0x2c065816503aa 0x322c69881d91c4a)) (q (w 0x34b2064c0c91c7e 0x1bc426f80a90072 0xa0c67e806b0106 0x20342ba884889bf) (w 0x34b60908bec9917 0x19f41a188870619 0x25fc60148878d1a 0xc86127832092ff)))))) (q (q (q (q (q (w 0x16c22dfc5bf1cc1 0x38962eb82a3085a 0x2fda5adc17916b5 0x204a5fbc5dd0242) (w 0x49454e48139912 0x322608a8a26953b 0x396639581fb0e91 0x2c3a56bc17d15ad)) (q (w 0x2aec2d64e5d8a72 0x39864c181d29577 0x399e689891d1355 0x212a4dec9bd0f49) (w 0x12ca736cbcb0ade 0x218c35e8e7782ba 0x34ac5b7877c9cfb 0x2dbe3d788310e86))) (q (q (w 0x1df2695c5731049 0x37ee6fd87431a8a 0x1f8a59ccb391001 0x1f6a73fc83103da) (w 0x80438f4e8183da 0x1f6a741c8010fae 0x1ca2742c7230402 0x3a043bd4e878402)) (q (w 0x3a2673f87829d03 0x1dca31fc3390c7d 0x76e3ab873903b6 0x1f6a745c1e50e61) (w 0x7fc3a34c019802 0xbfc51b4e8d8fc6 0x3a461758be69d1f 0x21766a680f710b9)))) (q (q (q (w 0x1c926a6ce871061 0x7ee5c7874303f6 0x2e3e3eb85730fc5 0x3a1e41285730ffd) (w 0x29fa740ce81103d 0x1b52749c3f50cde 0xf544e246d5879e 0xa144e64e95879e)) (q (w 0x2f2c73688069d2f 0x3a6673b893e9cdb 0x3a6e2ea82ff0be9 0x38a2745c1df1d15) (w 0xfcc4134e9d938a 0x3a344184e9f8ffe 0x3a8656d8d2e9d1b 0x1f743b081df0ef9))) (q (q (w 0x15cc4184ea3959e 0x11041c14ea59002 0x381427d84f90162 0x190c32788c70336) (w 0x15341d2830f0cfa 0x2c669f8e99096a 0x349418782731735 0x1a3c3288623068a)) (q (w 0x201c19380b10d86 0x2c669f88030eb6 0xb8c17489d90f69 0x114c54186850686) (w 0xa0c29a86d506d2 0x1d9c4278729064e 0x3a9405885731d26 0x164c2688b8f0caa))))) (q (q (q (q (w 0x13c42ea84591a7e 0x6da058cd2f1cda 0x24c03f438391ce 0xd1c44e84fb0c56) (w 0x1a3c32886c70006 0x2c36186bb007e 0x11dc204842d1cee 0xe0c07780fd0206)) (q (w 0x17546db87a90462 0x1ddc0ae87910fd6 0x175429789390452 0xc29d8e6c8007) (w 0x34bc40084f106ea 0x2c426887d71556 0xa0c29a40039d42 0x3a4c3948aab00ff))) (q (q (w 0x39b432a857302ba 0x13c475280030162 0xe69784d11d42 0x13c444f807f1cd9) (w 0x10b61418ac4874b 0x1106071810f027d 0x3a8c55583a51a5d 0x3a1c75084f10006)) (q (w 0xe962b08ac48007 0x141c1ea8ac909d5 0x18ae6e1854d95c6 0x2b04473c56f1065) (w 0x18ac5558dc31002 0xd8c59e462b8006 0xf3c1ea8e9c9593 0xfcc3c24b3d89d6)))) (q (q (q (w 0xa244c64b9b8eee 0x2cb42df84fb0646 0x3a544e284eb07d2 0x2b242ea84d10ac2) (w 0x39cc2a68d3f1c52 0x209a4c6c54d09e2 0x38163ff8d258ade 0x37e436386bb1cee)) (q (w 0x102423682ad0286 0x383c2d582a9073e 0x2b041ba85fb10e2 0x13445718507147a) (w 0x139c1b484f10baa 0x18ac521898d09d2 0x170455743758006 0x290c4c68e290ac2))) (q (q (w 0xdd61ba80030c56 0x10b21cfc54d1c51 0x370465b442d8ac2 0x38a457185070bf6) (w 0x18ac7258039085a 0x3a8c27484e706d2 0x76452184f1113e 0x1f72001c00306ea)) (q (w 0x361a1bac1fb1caa 0x3042236c46d0552 0x147c23b84490562 0x16ec2f885d51b82) (w 0x11b64f1846d0baa 0x278c23685091b7d 0x3702236c5d50b76 0x11b4555853d0a12))))))) (q (q (q (q (q (q (w 0x17542dd85f113c6 0x2722236ca430006 0x278c564854d13e6 0x38a228fc5d50b76) (w 0x147c555853f0a7a 0xc2dd85f108da 0x234418840038baa 0x13ac6ca85be88db)) (q (w 0x147e2ea82810daa 0x18ae27582810da9 0x2cb228fc51f0005 0xe7c73649c98676) (w 0x1aec74c439f8a3e 0x37c42d686c70812 0x8442e08d9516de 0xa041a881d90426))) (q (q (w 0x290c27885d509a2 0x3a1c001839f067a 0x7646ab8dfa8a3f 0x39b2557cdf9147b) (w 0x15845bb451f8a3e 0x141c2048ae096df 0x19547148e7715c6 0x388c55786c70d76)) (q (w 0x13c460d85d509a2 0x2dbc702833d16de 0xc1cf833d0a3e 0xc71e839f9486) (w 0x2abe19e8b6e8a3f 0x355a570c51f1cd9 0x141c71342138426 0x147c1cf8ae11c52)))) (q (q (q (w 0xe7c2dd8e9a873f 0x36ec3eb40038006 0x2b242a68e94873f 0x225644a87e48a3f) (w 0x12ac570cb4d1c51 0x153428f8e288957 0x3a8c22784eb0162 0x2c652184f10006)) (q (w 0x1ffc40f898d1a55 0x290c2788ea30162 0x2bb45a68e348163 0x2e441a3498d9d4a) (w 0x16b414b8b8f15c7 0x13c2c582730bf6 0x1a3c1cd8e6d10b2 0x11f472584f90da6))) (q (q (w 0x2aac2748873131a 0x13c42ea84630162 0x263626880031486 0x113c4c68aed0955) (w 0x2c427488731556 0x113c31540b18006 0x1da2255c0b10006 0x12ac736462b8ade)) (q (w 0x2aac14089568957 0x39b400184ab0162 0x15345648b3c8163 0x12ae0588003089e) (w 0x13a44ea8ae11555 0x2c600180b10956 0x1832255c1551505 0x175415585ad08c6))))) (q (q (q (q (w 0x16ec2278c110b76 0x126455580030162 0x1d3a001c0030162 0x76c745873303e2) (w 0x76e5788b648163 0xc724c6c4f11911 0x8c45dc4a838536 0x2cc40308d9895c3)) (q (w 0x13c44ac4b3d911e 0x14c25a6c16912b3 0x76a5b2c3790462 0x30f20edcaf11b32) (w 0x2dbe1a182730646 0xf2e1ea83cb1231 0x2ee6224845319f5 0x1f32644c4491665))) (q (q (w 0xc695c7c10ae6 0x36562b787ce9b0f 0x366600187c10a3e 0xaac30185611b29) (w 0x366427584530b7e 0xc6c387c10baa 0xfd421687189b33 0xd1c34688c709f6)) (q (w 0x10b63e383a504e6 0xd0c13b827b0655 0x323c369868f068e 0x1dc40f6842d0f9e) (w 0x6445558a4309e2 0x13443de82e91b32 0x361c3e487c10f1a 0xc3e387d30f46)))) (q (q (q (w 0x361c2a687ca8657 0x2abc6ca442d8006 0xc3e0832b085a 0x2b1c3e5432b9b0e) (w 0xcae0018d870656 0x10fa557c4f115b5 0xd8434486f710da 0x14cc244848d068e)) (q (w 0x1b542c58a2304e6 0x10fe1dc83cf07aa 0x16fa2c5c7eb1006 0x162c37bc4eb0536) (w 0x20043eb880d1b6e 0x2abc75185d50b26 0x93c67e458b8656 0x1b5427585bf1146))) (q (q (w 0x3a4c394828315c2 0x3a942b98767029a 0x2abc2ea84d10caa 0x162c1958aaf1d46) (w 0x20843f7843e8b17 0x1f6c40f82e90dee 0x2abc751858b1056 0x39b419585d50b26)) (q (w 0x1eda21fcd2f1716 0xa0c724458b8ade 0x24641c483b30b7f 0x147c2758561138a) (w 0x2dbc1a3451f9592 0xcac28f8e28955f 0x200221fc43f0a9a 0x7e4419439f873e)))))) (q (q (q (q (q (w 0x230c697451f8ed2 0x20dc0f687888a9b 0x1ebc0f6876e96df 0x341c29d8dda9b33) (w 0x17540ed823116ca 0x76e5558d2f066e 0x2f0a683c43f0656 0xcac683833704a2)) (q (w 0x1b5437b443f887e 0xcc46f485d50692 0x1bdc14083508def 0x10fc73684f10662) (w 0x246a37bca430656 0x2f0e1988a4385fa 0x10fc19886f71bb6 0x76e19581db0656))) (q (q (w 0x94437bc29b1681 0x2bbc2a888b69a0f 0xcac68381da9b77 0x86c0eb41db887e) (w 0xcd4608421b83a2 0x76c19585bb1912 0x17c429f8568887f 0x16ee2dd85d5092a)) (q (w 0x16ec0a785511895 0xcdc55584e913a6 0x10fc27484e714ca 0x223a0edc32b03b6) (w 0x76a195cb3100c2 0x2a444e7443f8cb6 0x61a2ddc22f1ca6 0x28a42fe8b310656)))) (q (q (q (w 0x13c42dd85091c4a 0x61e0ed8d87087e 0x61c19b8c291679 0x61e0ed8d870542) (w 0xc3e08ac11b29 0xc2168aab0f96 0xf2c2754003830e 0x2bf2195c1db1772)) (q (w 0xcdc59e888f1b76 0x17540c380030656 0x15cc427400383b6 0xf6c5254187901a) (w 0xf8427d41db87ca 0x1aec32886c70372 0x76e0ed84b50d86 0xb8461481210015))) (q (q (w 0xa244b4432b8bba 0x8bc5fe82e105c6 0x2c0128270885b 0x1dba21fc29f05a6) (w 0x11822ddcd371026 0x30bc3bb481391d6 0x9b23fec7fd0f52 0x1832013c26b004e)) (q (w 0xbfc64a488f8b9e 0x274e03c81ba92d3 0x28a646384fb1069 0x1a6a525c06b0355) (w 0x325a245c48b091e 0x216c0dc448f8ace 0x2e2532c14b1806 0x2e62fb85f50a7e))))) (q (q (q (q (w 0xfae1f584d509f5 0x1862560c14b0371 0x13b45fb4afd81e2 0xbe46528d7c967b) (w 0x14004812a9773 0x10ec05f86928257 0x110c0598692817f 0x4d405981b68887)) (q (w 0x8fc0e840b381e2 0x8fe5178bf901e3 0x214349c0810015 0x80411f872c945f) (w 0x7fc3a581f90ed6 0x8fe0ec81ed0f0e 0x139c55585031cd1 0x42c0888e1a97ef))) (q (q (w 0x1d2c3b5872d047e 0x7fc0fc82010f0e 0x22c66f423f83da 0x202a64ac1d91913) (w 0x34de4288d078ade 0x1f9c0ec8339157a 0x1d2c0fe872d047e 0x1d2a55ecc951976)) (q (w 0x2af43b581f316ae 0x2af611f87e703b2 0x32563b582fd1691 0x1cb25b4c0e916d1) (w 0x7843a58c95992a 0x2af43c381e703d6 0xd5255ec23f0fce 0x2da4074813d0142)))) (q (q (q (w 0x784396876b05fa 0x7640e8878703d6 0xd5655e823f0fce 0x1f9c0f581e11929) (w 0x5944d94b69847e 0x21424d9c1d500b6 0xbf45818c958ade 0x1dac0fb872d1016)) (q (w 0xd545b487871366 0x2af411f87e703b2 0x59451781d4847f 0x1e1c396876b03a2) (w 0x1d2c0f381fd03e6 0x8fe0ec8abd047e 0x9520d2c1a5014d 0xf442ad425582f6))) (q (q (w 0x8fe11f883486ab 0x336a1e8c2e90f71 0x59c0d549b38012 0x15941ec4a2f80d6) (w 0x2da610581d0957b 0x32a42418ce910a9 0x1f9a66dc83508fa 0x7840f6876b1566)) (q (w 0x2d843ed4d8783b2 0x36fe2ed85309b77 0x37a60c080cf12b5 0x12c245dc5cb1175) (w 0x36fa6fcc6b1124e 0x4945454e25845e 0x5dc0c084f29ca7 0x182c1198a569cab)))))))))) (q (q (q (q (q (q (w 0x6f640981bc8467 0x23a41648c4f08c1 0x20ba52bc60b0c3a 0x182c1b5836f0a5e) (w 0xa340a58936989f 0x39ce472845e9cd3 0x1812745c6b516c5 0x17142fa8e998562)) (q (w 0x22dc2fa4e9b8c16 0x118274ec60b0b8a 0x36c3c44b5d96ba 0x1af635e84b69d43) (w 0x1f3a597c5d1165d 0xe6c2f94ea7851a 0x39762e68e5c9d53 0x16bc2d689991575))) (q (q (w 0x1ce407d87a49333 0x26f65c889bc9577 0x52422e88eb036d 0xf3459484cb0812) (w 0x173429c8a5e879b 0x170e2b085c29d57 0x22760ae86bd1139 0x2d6a756c5c514c5)) (q (w 0x115a5adc36911f6 0x3abe15b800b084a 0x1f743e386d10ec1 0x3ace2b08b2c9d63) (w 0x278a6f9c5d11be5 0x34bc2b0850b116e 0x14fc2fc4eb59d5a 0x264473c85c3116e)))) (q (q (q (w 0x94c2e285610aae 0x3ab46978eb5130e 0x3dc0f288e28b87 0x3ad662585f48bf3) (w 0x2aba42ec1e510b9 0xe342944aaf84a2 0x36dc3eb4eb794be 0x121c07c845c9d73)) (q (w 0x3af63058cdc9d77 0x1a961d686a5043d 0x12dc12c8051077a 0x1b04188830d1cee) (w 0x167437a86f30c46 0x141c714405182ba 0x7944f643bd9cda 0x19441a1886b1d7f))) (q (q (w 0x16b2435c1e50d1e 0x3b0630582b90556 0x3b0e39880f913a5 0x30f2762c14d164d) (w 0x3b1e1288281065a 0x3b262c4852104d5 0x3b2e04380350155 0x1f62568c1d915a1)) (q (w 0x37943bc46298c52 0x20440f981e70eba 0xcb41a782fd0e7e 0x18a4568cad103b2) (w 0x4441998cb48c53 0x37960b48089039a 0x7fc0f6873f0ef2 0x1f64314875d1022))))) (q (q (q (q (w 0x18a60ec8ad1112e 0x37d43ec8c1b0eb9 0x1c84408820103ee 0x38c0d546298c52) (w 0x2b461588cec8e43 0x33b62f882b50bed 0x1c2406984c30865 0xa6c6eb831d0b62)) (q (w 0x15941d789189beb 0x3b3e26b84b49d9b 0x180a73cc4c11cf1 0x261a768c3351422) (w 0x90c36e4ed384a2 0x20647698d968487 0x9a36ec0191b12 0x15847684ed584a2))) (q (q (w 0x1b742868ed784a2 0x1b766c488190032 0xa6c5418c7d1331 0x17046cd42a5854a) (w 0xcd46c488190dba 0x34c21940198032 0x23a25fc449097e 0x9b44d98a9702ee)) (q (w 0x344c2f28c128dbb 0x1b0c3398107184e 0x104435f86e911d2 0x362665d81d098fb) (w 0x11fe23f84810d35 0x1a6e34286ff141d 0x1c5c3d2820111b5 0x1ebc03f82730502)))) (q (q (q (w 0x134447d83231b46 0x1ed42b089910c06 0x15d42b987b70f66 0x17343dd4a0f8ade) (w 0xac5f84d9b8f66 0x90a76cc88b1726 0x15d43d94edb84ba 0x3b7e00c85d91dbb)) (q (w 0x2d82770c48509f9 0x1214771c4fd11fe 0x14b42c48c9a9dcb 0x1eca2c4c60b15fe) (w 0x25fa64dc7b70ada 0x554767497f864e 0x340c1b78d9a9d9f 0x2aba1b7c41108c2))) (q (q (w 0x35643d289bd03f6 0x1ed43db82511d8e 0x1ecc2b9856f0b9a 0x2d42681c7a90aea) (w 0x3b9e1408d9b867a 0x17b41a38b8d1db5 0x1e944de81ff1ac2 0x36b43dd87531dce)) (q (w 0x15bc3d185cd0f6e 0x1ec42ba8d030f66 0x10443d789950f16 0x1ac449386b70d1e) (w 0x1cd41b788ef0dfe 0xfd45c4436f8f52 0x23fc0ec84fd1ca2 0xf8c5a74b8996c2)))))) (q (q (w 0x81c681c75309ae 0x2ac276dc41103b2 0x12c426886050646 0x16d44e389f70b66) (w 0x1ec439a89bd01ea 0x1e943dd84110f16 0x3d41018d0281eb 0xdb41b885cd1db6)) (w 0x21b457b8b630f66 0x1b2c34788ef0d76 0x10440ec86d30d8e 0xf59712))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,133605495619799),(12,14362787926),(13,1282437145588709876344517400990511179273355296),(19,126456052449450),(20,8523413698179507732623),(23,128106460790951),(25,1188999232510689289),(39,1085489020795486384),(40,2332739577330310856690096788619295),(46,11812520075),(50,111612242542731),(51,1058466319492587659),(63,132506654941329),(88,864778000343957537),(89,708186330525489717430808944659),(92,75264709154581202838585528),(94,34456821090471478885957638),(95,16617236416925606785221221818539524102),(96,916177787583101432530488442964),(100,8486502173637977514081),(109,136905372188702),(110,16616891588724640494861850376637980693),(120,67101286662874168734859398),(122,3936417756762375637435672805877518778422124598),(149,963857191877664907),(153,58654213782778251633642296189116481565),(167,136905507037410),(175,122407096840672632358789126),(176,6789122479188201341017),(177,1825580289944514897476308764278790),(195,16644915320),(196,981886983952629915),(197,3383607),(210,547232367410423296172934414472),(211,995398333932773533),(222,26297162157915291007500302),(237,29319845736435318991872026),(238,86871888756769),(253,83572547919905),(265,106115489833105),(269,67102467254494336658899094),(271,1342130966025822218),(272,11806461178465904492561),(273,194620672491619),(275,1819509227992186914),(277,1324114368224616454),(281,8523413698177427456135),(283,1324114368828596230),(285,136905506832567),(287,133055806062625),(289,277330306866276256178432737314),(291,931039717331005828323848421448),(294,13282160193960348811304),(298,1058448728715944075),(303,14765490361),(325,117570471193471488694116358),(328,1378164162030886930),(338,614092012926716692375667179707),(352,122056462278809),(358,9113538351959217987754),(362,120409073868934),(370,11806208971389213605905),(374,15436611648),(377,297135834935421602510680637464),(400,102816283836555),(405,968374537145335946),(426,1058460825156141226),(432,14794739153262386675778),(439,5010205830336672130978942512709654),(441,12027736546106405347334),(442,105563317993505),(449,16926990787607296603275286),(452,14295900304),(456,9076847545038497456278),(458,1094495120404390089),(459,132506923270320),(460,53198639705774138227523718),(463,105563585888289),(466,132506923376816),(470,12175328513094859710474),(478,16309420259),(482,15975398314778928013338),(485,129207449002171),(486,39382882614819956943362057172548837398),(488,8929043853335708835897),(491,7564011834922329391252),(501,12986944727088460570656),(503,12987052816778924777545),(507,79172421288017),(510,279803768724115271212572344337),(511,118478862757740625932124176),(523,1085496717980950733),(524,13023919262985399754778),(525,12470512453668838203410),(534,4990044746110351333336389907644442),(538,599233709365912283561411625098),(540,11843327642267988451354),(543,6899906540716881535114),(544,65289927079803932852248712),(545,16617236399593237087901235419493253126),(562,119861331779735),(564,14564114486),(565,14564253847),(566,1292565532004139034),(575,123314123386405015691821122),(581,123314123386405014953541657),(583,1121528813870227632),(585,117570471175457090184601610),(586,136903762043084),(595,136354006220952),(596,7626485626920758319577906935300162),(597,8377244306560908820678865173569565),(607,121510397894811),(621,1115169304938632429110081844723050369817632774),(623,596753293527842446849910907019),(639,1121531563454693529),(641,132505379938449),(642,9076798001594171072659),(655,1080949679992610849),(658,12953510064),(666,1085494517279621265),(667,13282196222757367775272),(677,132506923532405),(678,15705293015),(681,15906463915),(699,1837530227732693070),(702,9187586561772730384537),(703,36574175444400737622622240),(705,15906709713),(708,74659692774893833390792870),(709,131953609793590),(717,13651113095329869389874),(723,1121529913650340019),(730,13872496542212319518776),(731,13726043988680449474610),(732,129203757637771),(733,963870386419859479),(735,132506922918027),(737,16712081624),(759,1950155949793017888),(764,2398324453952576544793),(775,14351864145614343323654),(776,986375739971551366),(777,14499438098204019736582),(778,1747451633954258978),(779,14942159955973048975366),(780,15089733908562725388294),(781,123616354697178089867509794),(782,3449143),(783,3481969),(784,1932097572630560800),(785,3547451),(786,29319808793399880902377501),(788,14362001441),(789,131951864963100),(790,3481873),(791,3547409),(794,3318037),(796,3514649),(797,3547417),(798,188022327369750),(799,136902150979741),(800,3416349),(801,3514653),(802,3547421),(803,3383583),(807,3514655),(808,3547423),(809,1769969632091111458),(810,16308748318),(811,14499591248083033849922),(812,1765472633694765134),(813,16309272759),(814,3186983),(818,3350827),(819,3186995),(820,133606770196510),(821,2892087),(823,1292586425543950368),(825,3547447),(826,990912328102002771),(827,3383611),(828,3416379),(831,13872496542762679066649),(832,65893947393870761792094364),(833,3579064710499651502097),(839,3547457),(840,3187043),(841,716152614832693382),(842,1819515829223211086),(843,3187015),(844,14942313105852063088706),(845,1020135437826175646525613670425),(846,123324084731801905205657650),(848,12618009843415447429145),(849,3187019),(850,32039412254177978139107338),(851,1108012513067081799),(852,3187027),(855,2810177),(857,284755528881373903497283764246),(858,3514711),(860,3579060201952221806617),(861,3383643),(862,1292583126337929242),(864,3514715),(866,136905506914492),(871,14315123807345938333762),(872,11806208973589243494429),(874,132505983885488),(878,6899875010570680926342),(880,61479228978963046655695379598277935138),(881,1562766664964194318),(882,4464634531228745654297),(883,29319808829440772280672285),(884,3449203),(885,9150670554527931408584),(886,55616491349509745386061958),(887,3416435),(888,6494024117452704669832),(891,133603616317610),(893,9076883581533171556518),(894,1108019114164330709),(896,36574286124867380446691360),(897,3383667),(900,1108019114164265138),(901,846779546229530781),(902,100615985488010),(903,8191070527389791625366),(912,66496823744058005826723980),(934,136349643120727),(959,134156593750204),(969,134155117068476),(981,132506923434160),(993,963872582959571002),(997,15436562490),(1022,529893348768457662137108791310),(1033,1292580927314640918),(1062,133056612319346),(1067,1884273),(1068,14832836817),(1069,2629919),(1070,2398346975798534291481),(1071,1116998272918749241),(1072,1117024659184681049),(1073,10551947470165694996502),(1074,103366643605651),(1075,8929224051203585302685),(1076,1292568830941724704),(1077,1072112597870639041122626953241),(1078,3449209),(1079,1094498968963309715),(1080,1094503917638443206),(1081,119311441690777),(1082,26599578134303431016497166),(1083,36574286124865180886564896),(1084,12986944725439260139551),(1085,2892063),(1086,1589788262728384526),(1087,4464580488031405129753),(1088,16712098014),(1089,2892091),(1090,72539681625894416395108392),(1091,8681480432176133911903036615426074),(1092,8966117539901095993546),(1093,129205166981262),(1094,1004403884255551623),(1095,16711925975),(1096,8855419025868775497821),(1097,86441553801713007995387935),(1098,8855301932278463569979),(1099,117660630597718),(1100,12987016787981636935697),(1101,16108044518),(1102,27506087995559712257204238),(1103,105563720646689),(1104,871575682010008341325995057232),(1105,1094477525801844870),(1106,11437526296992653131814),(1107,136355079839911),(1108,109962371203209),(1109,129758144102539),(1110,10551974489564368805902),(1111,2629947),(1112,1445688469694595114),(1113,132506923630800),(1114,8117436675131752792204),(1115,1933497),(1116,9187586566722344992951),(1117,136905506832562),(1118,132506923581642),(1119,19647258394216945615552526),(1120,9187586568372283441353),(1121,15503966423),(1122,87420973473926),(1123,3514721),(1124,2892097),(1125,1445708812874547232),(1126,2892123),(1127,2842939),(1128,2580767),(1129,29319845686888028321480733),(1130,819690869933482013),(1131,127005875372202),(1132,9003105606939358675099),(1133,29319845722916825407553568),(1134,36574286084320138514333728),(1135,1670871199909281824),(1136,2629943),(1137,19647073926779507122053142),(1138,2810167),(1139,16106913871),(1140,3449175),(1141,2810143),(1142,26599578080260235488083990),(1143,3383639),(1144,3088727),(1145,1292563883072307222),(1146,1292563332980850710),(1147,74357904082392437474246790),(1148,1108012514208530582),(1149,14832853192),(1150,1117010367546597430),(1151,2892119),(1152,9187586568370538348697),(1153,16107421726),(1154,16107700288),(1155,999887088878043275),(1156,986376289995923603),(1157,8191196629828960985235),(1158,1085496716571312273),(1159,103366643826827),(1160,4503145590547870250863577975439414),(1161,9113677963545921372302),(1162,102815814008966),(1163,999886538786652299),(1164,129758144315579),(1165,132504104698040),(1166,2580791),(1167,18136064257745605194104854),(1168,136905506963639),(1169,1094504467595583658),(1170,986406526632845459),(1171,3416411),(1172,2842967),(1173,34760011924706101771681818),(1174,9076892588182670557362),(1175,12765664863547799822362),(1176,136905507012824),(1177,824242854582894726),(1178,26599578080260235488075790),(1179,26296202859679909463449626),(1180,127558852591799),(1181,127005875323022),(1182,15436333086),(1183,15704768542),(1184,8486340029205837258813),(1185,8929061886975671803965),(1186,19647110820264355939139598),(1187,136904835317790),(1188,15436791894),(1189,981870487116439579),(1190,102816149545099),(1191,262466865186225991416331452422),(1192,1117025214578606256),(1193,16242262130),(1194,8486340030308973068315),(1195,132505715417264),(1196,968361341596418201),(1197,8634076146023963771018),(1198,2332704912893443004169322554933270),(1199,3039543),(1200,135797337276502),(1201,12550873242),(1202,1855518784631537696),(1203,135252615291046),(1204,136902151200944),(1205,8191075032088930558091),(1206,247607956756593337525648572422),(1207,129207784136843),(1208,16712040668),(1209,135797739929686),(1210,9150639008432972570679),(1211,135797740027990),(1212,135797337145398),(1213,1053944578527314058),(1214,1116976274834137143),(1215,19647221500734295620403217),(1216,1085497266260017296),(1217,129207784038539),(1218,11806461178466844147744),(1219,132506923581610),(1220,9529810983),(1221,129205167063182),(1222,118208171548817),(1223,103673506144330821719752736),(1224,134156593750236),(1225,7084261359569871495198),(1226,9113511280876987007001),(1227,13651108582383788974135),(1228,74962403921718345767469234),(1229,1053962720066658451),(1230,1445686270402904086),(1231,1085496714625106064),(1232,14765490293),(1233,8191345281055680061587),(1234,1933532),(1235,1035927981263085710),(1236,1053944578527420558),(1237,11585073225236054728730),(1238,1085497268072218825),(1239,12986944727638820380743),(1240,1693488158186602552),(1241,11812429963),(1242,9113412235774139252814),(1243,1693481561116835896),(1244,134155184119995),(1245,1396207697464320022),(1246,1116998272919207993),(1247,1094495120404332698),(1248,9076798001593969860743),(1249,121510599164104),(1250,9150670557827942711496),(1251,13872496542762007986201),(1252,129756399468737),(1253,129203757498507),(1254,12953452704),(1255,1094477526070509718),(1256,8966176086144348250251),(1257,10551893412126692392977),(1258,132506923507916),(1259,1950091627960090650),(1260,127005942538416),(1261,119311374540934),(1262,12987016787981636993041),(1263,1058467972921270426),(1264,65289410679054060817121425),(1265,136905506881720),(1266,1400655221998616608),(1267,1085484071852146845),(1268,3579078226246335963158),(1269,999919527894032538),(1270,10551929440923711389721),(1271,1094498968359362743),(1272,1107986675685073043),(1273,16175161529),(1274,16577749207),(1275,2028466290842674116885172300431366),(1276,1108012515953549478),(1277,1292566082363932698),(1278,8634076146574324023500),(1279,16926990841650492131688462),(1280,8228067599425534058550),(1281,8670992143371883397274),(1282,1121528813870252208),(1283,29319698144468883111936022),(1284,869298094524833945),(1285,1121530463204991160),(1286,132505111232617),(1287,9002997496350119682102),(1288,16443203754),(1289,29319698112917294823981078),(1290,29319698112917294823981070),(1291,74357941011906633402073300),(1292,10551803340134145040406),(1293,262474119589653374185372729350),(1294,7933050323380293140618),(1295,29319845736440270149648410),(1296,35063091961364546388115530),(1297,596758433233301074223644999712),(1298,129207784661197),(1299,999886538719543441),(1300,15828396349030956400672),(1301,986376289995956366),(1302,5866758253904959512718),(1303,66496823753066854013345931),(1304,1544765462205054998),(1305,102815746965565),(1306,16926990841650492131721238),(1307,106115221414045),(1308,26599578080272879938953242),(1309,61057026490673648194666635),(1310,869298092779962401),(1311,12987052816778052313120),(1312,106115221397657),(1313,132504104698009),(1314,9076798002144061571207),(1315,515044718053493116103726055562),(1316,1544764912113598486),(1317,66496823744058005491163275),(1318,1562802403186180128),(1319,10551929453568162258970),(1320,35365286531782856464203842),(1321,4503237210804313755287719671758870),(1322,1108001519159402643),(1323,8539466439748039542110470267093014),(1324,133606435250359),(1325,1855536378965327952),(1326,8966176093294126874824),(1327,9076843046387410714824),(1328,74962477695182193261347014),(1329,1121530463808970968),(1330,160950038533970314825782403086),(1331,8523395679382683443335),(1332,12765561280205473407007),(1333,29319845722928921377816598),(1334,113643491624268673533354039),(1335,11437373169657520209951),(1336,73752592536779443454320793),(1337,133606502260949),(1338,1062978719844090060),(1339,1697892797673570336),(1340,106114683740217),(1341,1121528814205984976),(1342,999887088878010507),(1343,10551893412126692425745),(1344,1085497268072161425),(1345,133603280773274),(1346,981886983818403975),(1347,616568497505077240885111349426),(1348,133605831172311),(1349,968361341193633926),(1350,299616249518986732073845473305),(1351,1292583676697788442),(1352,118209782145162),(1353,284744042757759830836367278102),(1354,136905305702588),(1355,96768433021074),(1356,1085496717980942540),(1357,15503966391),(1358,8191322730618527293575),(1359,710650428004830577800832614425),(1360,16175161564),(1361,9076798001593969664135),(1362,1062978719844114637),(1363,1108019114163789971),(1364,16510541983),(1365,14832697501),(1366,8892393620046274076817),(1367,11806974655895244832800),(1368,11806353092076122865689),(1369,106114684551325),(1370,73148535482366097423524041),(1371,9076883578784056942790),(1372,1085494518957662409),(1373,7084369463005371957271),(1374,8670960620924479029388),(1375,1085473623807074449),(1376,10551803340134145040398),(1377,132506990485703),(1378,132506990485680),(1379,136905507037415),(1380,121510666248348),(1381,819741997224173593),(1382,9076843046386672410790),(1383,864778000343506977),(1384,136905708339389),(1385,1062978719373934731),(1386,299610809352780439751368302624),(1387,8670969634721742708875),(1388,1819510327235371014),(1389,16309346526),(1390,1108012517094400166),(1391,1103503417291456666),(1392,127005405356167),(1393,96723215973969593341706272),(1394,8523395679932774531207),(1395,12550750362),(1396,74357830295411194901184713),(1397,9150404801458388541468),(1398,132506923507913),(1399,135256239521979),(1400,103366643654795),(1401,1855518784363036704),(1402,74357129089431368774181011),(1404,29319808829438023770046493),(1405,8929309628392866971849),(1406,1012654900665982928595003195398),(1407,16711999710),(1408,121510733349021),(1409,1085473625417654417),(1410,134156593627341),(1411,135252212498582),(1412,127005875232903),(1413,1585386372356243488),(1414,1058448727910523015),(1415,9076843046387410739414),(1416,136903761952921),(1417,1121502421899804825),(1418,120410080534685),(1419,16376365243),(1420,16711909563),(1421,16309248215),(1422,3579060207452397232153),(1423,136905506881719),(1424,103366643867802),(1425,1004388484850630684),(1426,1121529913717514440),(1427,10551785325185745502233),(1428,1067475172176052429),(1429,1932097572362125344),(1430,129756399468732),(1431,1121530462130856089),(1432,1094478076094898330),(1433,136905506832571),(1434,8191340768109532520602),(1435,1117025214511390934),(1436,105563720106017),(1437,64383048328715367900954771),(1438,8486488680434569994374),(1439,129205166784551),(1440,106115422896298),(1441,93696068076206599713513494),(1442,10551929453568162258958),(1443,132506923630673),(1444,106115221397649),(1445,1004403334164193430),(1446,968376734893449369),(1447,29319845736440270149992480),(1448,869298093987979421),(1449,1094477525197996179),(1450,1666430276136091730),(1451,12953321625),(1452,12987052816778589241376),(1453,8191340769209044164755),(1454,1670883296013762582),(1455,16175038669),(1456,12618090910408166268950),(1457,12618090910408166268998),(1458,1108012517094514823),(1459,8191178615430451511443),(1460,8191223650876633850006),(1461,136905708208312),(1462,16711909564),(1463,1116979577060073505),(1464,136905708339384),(1465,16926990841650492131713038),(1466,16309256380),(1467,16309387452),(1468,8892375600151817486536),(1469,1089950282312065105),(1470,9187564037178396377293),(1471,16711925943),(1472,8191178615430451503246),(1473,136355549880537),(1474,12765561280206010277917),(1475,116009685147786),(1477,15704965174),(1478,3579060206902842753046),(1479,15705047104),(1480,1116992773347090489),(1481,129205167079578),(1482,94018647244934),(1483,1094503917571096746),(1484,106114013339790),(1485,1080950778497736734),(1486,87421711769734),(1487,450658839430619424624453533712),(1488,4888511378152899033249193016942618),(1489,123615100291544634567647238),(1490,8523382168583801094294),(1491,11806208974138462429213),(1492,103916399575194),(1493,27506309415048039130251290),(1494,29319808829438021958082586),(1495,12214657078),(1496,1108019114164297941),(1497,1062978718233141391),(1498,15436529718),(1499,16107618358),(1500,9187586566722344640678),(1501,129205234262170),(1502,8892380109250009637006),(1503,981904030141407378),(1504,8671005642622873198726),(1505,132504104689817),(1506,8892393620048891740359),(1507,12654903332112488210463),(1508,13872496542762008059929),(1509,1966187),(1510,132502292406414),(1511,842260551895695494),(1512,102815008776326),(1513,1058470171877130378),(1514,106113610784921),(1515,193138594659002634868287946758),(1516,135805188907062),(1517,8117414157133615882380),(1518,74357904041853441945976966),(1519,103366643761299),(1520,3579078221848289452046),(1521,711654512695975969),(1522,999919527893991578),(1523,4990044759108075033841701747089430),(1524,130307899768862),(1525,114912589840528),(1526,1094495120403939478),(1527,19647258443765338347929626),(1528,98416425255046),(1529,135256239522002),(1530,609139950058450875203970031750),(1531,596753897990752253614205550732),(1532,999886538719502471),(1533,12550619275),(1534,127005942538390),(1535,8892127869183204720784),(1536,8043645190835213647905),(1537,11806208973588706598929),(1538,120407194820742),(1539,968376734960574611),(1540,6272586602631016144947),(1541,9076838535089524097190),(1542,128102769434758),(1543,986376289995858059),(1544,1098998170074448028),(1545,111829918476942290041921591),(1546,11437499272096421175334),(1547,1802419),(1548,999919527356768410),(1549,12953297049),(1550,963870386017198219),(1551,9076626847212990881930),(1552,1089992620221554834),(1553,716156463526068362),(1554,132502963167313),(1555,12617969311018801094687),(1556,118209782366343),(1557,837756402579128347),(1558,8855274911783164182555),(1559,26296202859679909463449614),(1560,1089968424253653008),(1561,999887088878010503),(1562,999887088878035079),(1563,3039585),(1564,284755528844466903999347687453),(1565,15839232093),(1566,103366643810474),(1567,1107986125593714823),(1568,10671505551),(1569,12986944727638216015889),(1570,8191340768108727459987),(1571,9076838540038198575238),(1572,9076892588182737838246),(1573,12550873258),(1574,135804921208999),(1575,70125925533155687133732935),(1576,995415378779332754),(1577,131947905556497),(1578,716157561896435770),(1579,9150589446846235230297),(1580,981886983817895994),(1581,132506923630768),(1582,8191322730618527391891),(1583,999886538786652295),(1584,999917325447807111),(1585,135252212367495),(1586,12986944725439192760337),(1587,1116971880478941265),(1588,53198639723788536736989320),(1589,134156526633148),(1590,1099010263091732651),(1591,131954348875936),(1592,103366643761301),(1593,1058470171877269642),(1594,963875879346765849),(1595,129207784521915),(1596,1058448726903865479),(1597,16108044473),(1598,859166961513258265664530341919),(1599,131951059804241),(1600,1108012517094195335),(1601,9799082127),(1602,11812397191),(1603,75264709168094750700929176),(1604,999887088878067851),(1605,16644882552),(1606,8670969634721742692491),(1607,12987016787981905813536),(1608,128655344140454),(1609,65289410570967669760229521),(1610,133057014022223),(1611,1121528814205984944),(1612,16712040635),(1613,131956831862838),(1614,8892398125847945208020),(1615,127004801384586),(1616,136353804386393),(1617,963853889651286094),(1618,1108020210857074854),(1619,1053959970750283865),(1620,1089954680358510679),(1621,1058472916629209118),(1622,34760233285634986286137366),(1623,128658296356943),(1624,103366643630227),(1625,103366643671187),(1626,846779544618852486),(1627,7969822190145430036616),(1628,132505916735676),(1629,87421443301514),(1630,119311374590104),(1631,837756402579759239),(1632,12953518240),(1633,999919524135018579),(1634,15503909023),(1635,702640713217220636),(1636,130305752514731),(1637,8043428987816060264527),(1638,16510574751),(1639,113947088066166841755746318),(1640,9150670557824788332711),(1641,136905507012792),(1642,8191178615430451536019),(1643,9076892559591005741203),(1644,7084252339176946802713),(1645,1089993713021296727),(1646,9150693078025170075814),(1647,8191075032089131860107),(1648,792721506018967691),(1649,604188190085781300094659166379),(1650,8191178615430451511449),(1651,9076626847212521013386),(1652,136904164704409),(1653,1117023007769755754),(1654,136905708339416),(1655,136904768413846),(1656,103371201321300480420937750),(1657,103372086783084842814472214),(1658,129205234262192),(1659,8117553797862142460051),(1660,8892389116999019921579),(1661,1099011913835569335),(1662,132502560841867),(1663,1067432284041068560),(1664,74357129256082150528745622),(1666,12654858277971051143182),(1667,16241279089),(1668,132506923171921),(1669,127005942538418),(1670,1040434330609311894),(1671,9150404794861318774800),(1672,986391134543888539),(1673,11437499272096421175318),(1674,12550815898),(1675,1094495120404078731),(1676,10201473048),(1677,1040455773703241863),(1678,16617317561422626556932412917332377634),(1679,122601586999374),(1680,1107986675685179539),(1681,981870484633411611),(1682,131956025802831),(1683,16712081601),(1684,9187577554573475643545),(1685,15704997946),(1686,8966104026351018393747),(1687,1917158),(1688,1035933478015475745),(1689,134156257861819),(1690,11811512359),(1691,16242311282),(1692,702645114417979425),(1693,1053944579198402698),(1694,106394364249422160665968672),(1695,711654509138894875),(1696,8043492070650799079567),(1697,7896044219949998620695),(1698,79167052046361),(1699,12987052816778924785689),(1700,16617317571321613030285861654378921990),(1701,8191075032088930541703),(1702,1053921484755968033),(1703,94911671576630870917136428),(1704,118207768879242),(1705,16175161437),(1706,1004405533522993302),(1707,106115489857681),(1708,132502560956561),(1709,11812519951),(1710,596758430023418982762189094944),(1711,981870485908709403),(1712,11806461196059701379097),(1713,716158662817759366),(1714,206716307021912),(1715,129207784661131),(1716,9076838516946373910663),(1717,12550643859),(1718,1324114368224616471),(1719,1058448728715878547),(1720,999887088878043281),(1721,1751956332824813574),(1722,129204428587147),(1723,129207784308875),(1724,999886538987937931),(1725,126459072405683),(1726,1121530463808970936),(1727,9187586566722344911032),(1728,8043744286519219970071),(1729,716158662683549838),(1730,74357904041852894002430098),(1731,8929016827888512802847),(1732,8191075032088930623626),(1733,6863008500583537827867),(1734,66498483964537087903039633),(1735,6789122481387425939592),(1736,990879889489084569),(1737,120407060603014),(1738,131953878229050),(1739,15705227350),(1740,819741997962543137),(1741,106114684543133),(1742,102814874558598),(1743,16107880534),(1744,1085464276884332678),(1745,1085489020929548464),(1746,6973621448971180490896),(1747,1108012513067032647),(1748,122601586933790),(1749,16309256349),(1750,12765583798204147130397),(1751,1004402778501988382),(1752,702640713217089569),(1753,9002857885867223261337),(1754,103916398821404),(1755,1116992768381034553),(1756,75263491412736369298186390),(1757,846816880412436791966988501014),(1758,111829881506892948957519927),(1759,1040455772025577638),(1760,1099011914909606073),(1761,1884256),(1762,1950075682826665998),(1763,1670852505929695246),(1764,999919527893639322),(1765,131954280882240),(1766,1085496166009733226),(1767,1053948423730757738),(1768,10551974491763392094230),(1769,134156526633153),(1770,65288156192370657376403591),(1771,133605831205053),(1772,106115422748825),(1773,133606770819260),(1774,75264709168090900665401496),(1775,8855301930079440609313),(1776,864774697848676383),(1777,711652310518341665),(1778,6899802946929463337105),(1779,711654513232846881),(1780,70730351788215666627207306),(1781,1116976276981882958),(1782,9150566947541339070491),(1783,9150422813660022513722),(1784,106394622395774242019573792),(1785,16711876791),(1786,9076892583234331394235),(1787,708157923351723369901733822496),(1788,1544785255830536266),(1789,86871620321313),(1790,8486186877131357364311),(1791,8855139800492855271457),(1792,1085473625686122641),(1793,284753715345052498618726211606),(1794,16107913306),(1795,8855401009271242760281),(1796,7895909108658951888924),(1797,8191178615430451437703),(1798,8191340757661487718547),(1799,1099011915513651410),(1800,986394431937814670),(1801,132505849626812),(1802,6862873421734660751393),(1803,12953510048),(1804,5801338663746843266007961497813024),(1805,8191070527389254688902),(1806,8855148809891132743705),(1807,188030850195478),(1808,925792),(1809,1966176),(1810,127008761233591),(1811,1117024664487215287),(1812,1966310),(1813,1035907084434268175),(1814,58035339135439730027274273),(1815,702614320642777113),(1816,6369414459848823588067810228781066),(1817,11584825526706189361181),(1818,16108011616),(1819,106115490054289),(1820,1117024663345430617),(1821,1117010367815032890),(1822,16174817463),(1823,14899749047),(1824,12987016787981636984849),(1825,64684468167424273584160919),(1826,8191340745017036750982),(1827,136354877866097),(1828,129204428611723),(1829,864778000075071521),(1830,7084198295981418356761),(1831,67102135213101559642742929),(1832,284755528844466903997535723542),(1833,118208171532426),(1834,1004420377198420115),(1835,864776900026572833),(1836,8855121781696299016225),(1837,4503214924862473048370571058618457),(1838,9187564043226314383574),(1839,126456723021888),(1840,71032730830567869609361547),(1841,56825306493165181198278796),(1842,8486367051903113371681),(1843,34758831188952601950634006),(1844,284752505349182113926925770781),(1845,1117014218320576540),(1846,1966314),(1847,8191178614880561479833),(1848,15704342631),(1849,1400667868462891030),(1850,11806208971939506397216),(1851,12765561280206010277919),(1852,121509659238538),(1853,16175120604),(1854,27808651527885493341773846),(1855,1053947873034772511),(1856,981890282486972449),(1857,105562780581921),(1858,8043645186437167136801),(1859,15705260122),(1860,1053947876525031457),(1861,15827824379233628250182),(1862,1053947876122378273),(1863,136902150971549),(1864,4990044759108075033841701679734806),(1865,29319845682366284873023505),(1866,9150670554528803823816),(1867,132504104468625),(1868,16376365241),(1869,136904164737240),(1870,136905037177048),(1871,1080983763846643793),(1872,132501755330590),(1873,105563720744993),(1874,1917024),(1875,8855274888140710928435),(1876,9187586568370672705720),(1877,9187564043226314358984),(1878,136905372786904),(1879,604181238171991177670350160006),(1880,96721149956649937485103136),(1881,1085496716839944380),(1882,9187586568370605482154),(1883,9076843046387410714833),(1884,1116998272918601785),(1885,12618117929806504124441),(1886,9150666051479267958950),(1887,10551929459065653248025),(1888,133605629771965),(1889,5801155429879026014521381324292113),(1890,10551947467966604615705),(1891,132506923311291),(1892,8892380109250009637034),(1893,7674638256168789745799),(1894,129207314784443),(1895,12765583798203610259485),(1896,15839223978),(1897,132506923581627),(1898,1058472368820109488),(1899,16175161531),(1900,8670811972446337482890),(1902,126456051654710),(1903,1112489169290649654),(1904,12986944724889504055321),(1905,284755528844466904000756973590),(1906,284755528844462396549617623062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456618,get4 s2456618 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456618 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13f427c83f5173d 0x3b7207ac1d901ea 0x1ea407a837197b2 0xdc43d440f58f5e) (w 0x2bde1558b9286e3 0x1ed40bf8b899776 0x1e925cfc7a90ae6 0xe94139828111a6)) (q (w 0x13446e48be50ea6 0xe925ecc60b0992 0x277c5ad85611766 0x1ebc5ec860b097a) (w 0x75c550808d118a 0x2f64204845d01de 0x15cc3da88ef0c16 0x2e7c3d1856f0f6e))) (q (q (w 0xfd40ec84fd0d8e 0x1eb41b887a90f5e 0x300c3d24bb381ea 0x8c413782730502) (w 0x5ac0bc87530016 0x1e8c5d9817d037e 0x1ecc2b787b7173e 0x13f4369868f0aea)) (q (w 0x7643d787a907ea 0x2e7e1b880f50f5a 0xc9c46e85b3141d 0x10d246ec7bb0ea6) (w 0x244c5fd8ed91bd2 0x2372489c60b02fe 0x3b7246ec7a5137a 0x244c3d188dd0b9a)))) (q (q (q (w 0x8241068089040a 0x1eb41b88b9f0e2e 0x164c3d481d901ea 0xa0c2c540f588b2) (w 0x754065800b190a 0x182c0448d71181e 0xa044e64a0f8f52 0x15bc3db88dd173f)) (q (w 0x3d42ba87b30b9a 0x231472248dd8f52 0x182c5d9c909186a 0x23406788c49a07) (w 0x5ac51581d117b2 0x1ed43db8d0311ba 0xfd430585730ade 0x1ea407a8a0f0e2e))) (q (q (w 0x231451548dd8f5e 0x1cd43a98909186a 0x1ebc30581fd03ee 0x26545d9873497b3) (w 0x283c38b8bd911ba 0x237607a87af0c16 0x24ac35d83dd14b5 0x2e743a984d71b5a)) (q (w 0x3622495c4110292 0x182c61a892b120e 0x1eb41b887af0f52 0x24aa4cac0f511ba) (w 0x3bc0ea81d1011a 0x1eb41b8899506de 0x1ebc3d4860b11ba 0x266c3d6437181ea))))) (q (q (q (q (w 0x3bc5f8836f1726 0x74c48381d1118a 0x1e8c07a860b17a2 0xdbc3d648c586e2) (w 0x2340ea891301de 0x11642c9860b118a 0xdbe1b887a301ea 0x30d44888bd1120d)) (q (w 0x3d41b887a306de 0x3d63d48edf0c16 0x1ea43dc85d31db9 0xa0c3d540f581ea) (w 0x3c12e896c86df 0x4dc1a380b30482 0x9e430a42418376 0x2f4a1b8c34504ea))) (q (q (w 0x176c47c48c58a0e 0x23e60ef86d091bb 0x226a488c22f1c51 0xb34170491384a2) (w 0xe842ae42cd85b2 0xb6415882cc9257 0x237448989110526 0x9041a142cd8526)) (q (w 0x17b4353889a8483 0x23bc436888b08be 0x2514342868900e6 0x121c7218273068e) (w 0x79442980ef1032 0xa1a353c7490f0a 0x244e02e82710106 0xcac353496d849e)))) (q (q (q (w 0xb3c16882e30e1a 0xb3c4b682cd0596 0x1f9415882f7059a 0x2a165c2f905ea) (w 0x16c21f42cf80b6 0xc7c168c2d304e2 0xb3616683350636 0x226a169c1ed1065)) (q (w 0x10fe16682510bb6 0x10fc353c29305b5 0x8bc44d42cb8596 0xb2e16682510596) (w 0xb365b184111bf1 0x10fe3e982e90f79 0x25b6413815d0f9d 0x35fa4cacde10fb9))) (q (q (w 0x17f4264499b8b9a 0x182c2d185a1063a 0xdde1bb852c8b43 0x31222d1c4e5042d) (w 0x239468945fd8ba6 0x296e07d8a0f88be 0x15445a04bb3890e 0x167c2d285091a66)) (q (w 0x27542e145a58ba6 0x2f6607d8ee49683 0x1f143e387370fa2 0x340e1f3845e9893) (w 0x1d2c42a8b111335 0x34ce17182e705d2 0x21342b6898710a1 0x324a426c8470a16)))))) (q (q (q (q (q (w 0x26442024c93841e 0x5a44b18a36880b 0xb9c07b89449aff 0x378650886049b13) (w 0x3502499c1171265 0x7945b94d4181a2 0xe744e14de985ce 0x5024e1c13d0282)) (q (w 0x1eb204fc143013e 0xcdc3854df985d2 0x390e47786a08e17 0x34a20d2c19f0349) (w 0xc0464c85c50aca 0x1eac2008a749933 0x85405644018ac2 0x41c4098b44815b))) (q (q (w 0x13e42c804e9a53 0x1df44cac1e51329 0x207a722ce4b0e86 0x1c4276cc811195a) (w 0x186423f4edb890a 0x36ee6dd87d89dbf 0xf241aa4ee78fce 0x3ba6703883286ab)) (q (w 0x36fa775c44b086d 0x20ca6dfcc4708de 0x227a1fbcc7f07ee 0xa052c1d9014a) (w 0x12e450b4b1b9636 0x1bf630586fd0b52 0x45c09485a309e5 0xb7c0e1852504fe)))) (q (q (q (w 0x182c16d8c171c2e 0x6ec48145a385ea 0x31fc27d86d30ca2 0x168c00589cb00e6) (w 0x3484292827f03b2 0x385c16f81c301de 0xcec48d82af1ba6 0x182c16d8c1709a2)) (q (w 0x1acc413452585ea 0x149448d89108b47 0x1f0217ac33b05ea 0x2032292c7cf0ade) (w 0x2d2a488c8530ade 0x82c1a94b4b852e 0xfa42c78b9a9ba7 0x200471e88e69c2f))) (q (q (w 0x3a5c6fd42f585ea 0x255c2524e3d83b2 0x11466be899b08a2 0x121474bc0fb08bd) (w 0x3bbe07a860c9ddb 0x2cc217ac2f51c7d 0xa842eb82dd0562 0x2d7e2708b5e9663)) (q (w 0x1a9a71fc48309f1 0x173c48046a78ba2 0x3bc643281d69203 0x23ea779c483109d) (w 0x13947514ef58a7a 0x3be66e48ea29def 0x2a6e2cdc50d6d 0x13bc7064efb981e))))) (q (q (q (q (w 0x222627688889c1b 0x26525b2c5d916c9 0x2c6c37e4995825e 0x27c617b89f08dfb) (w 0x2cf2727c1651c9d 0x8145174b3d800e 0x2ee62e88bb8945f 0x36226fac60b1be9)) (q (w 0x7ac74941e583ca 0x3a4e1b18e949b13 0x90a532c1df14c9 0xbac5d942438a22) (w 0xb4618c82d09767 0x3aba6dfc60b1b7d 0xd6c05f4e958572 0x137e10784de817f))) (q (q (w 0xf325fbc20f17ed 0x13bc5ad43cd87aa 0x137e0b984de87ab 0x16ba216c5db0859) (w 0x317a2d0c5b10b42 0x5ac38745af8222 0x17c0e74b5b89de 0x263c22e4b15962a)) (q (w 0x12fc2d285ac931f 0xcc418e89b911b2 0x16962418700897f 0x51a190c1830641) (w 0x264c3b741478432 0x146e28d837291b3 0x356a4c9c8e11149 0xbac3804c5f84e6)))) (q (q (q (w 0x3abe0aa87609ab7 0x1d0a5bac33b16e9 0x76a717cde71c5e 0x305c2d54efd829a) (w 0x3bfe2ea8b1b0a0e 0x5240ae8b930f95 0x3c0e17e83529e03 0x26447144f058502)) (q (w 0x2a82783cb1b1dfe 0x17047834f099636 0x3c2e26b8efc9e0f 0xcfc19d87671cfe) (w 0x3c362b985c10c0a 0x3a92787cf051c79 0x13b47838e871e1a 0x3c1e27886551636))) (q (q (w 0x3c360ec8f0f1671 0x2592371c6e30965 0x342c26b84ab1b6e 0x1d6c3e087d713c6) (w 0xcd419d82b108c6 0x18142d68323067e 0x175478685c1182e 0x13b43ff8b1b09e2)) (q (w 0x39b47838d2f1002 0x3bfa255cf0908c7 0x118c2558e290b82 0x7640d680b088c7) (w 0x1d0407b87ac8163 0x62402a81b08957 0x85401d4189831e 0x1f024b2c1430282))))))) (q (q (q (q (q (q (w 0x2c6e3bb87ff02ba 0x3a8a77fc05b031d 0x1fa2783c1d9035e 0x23643c44b6f96de) (w 0x10fe21f87a29e13 0x1edc3f282e910a5 0x3c3e2b788529e1b 0x3c463c2827d0e29)) (q (w 0x35166a289d30e49 0x3a620c4c1890359 0x8147054e99856a 0x132c61084ce9e27) (w 0x37ec60d81dc8997 0x17c477a8e9a9843 0xc422f8c60b0b8a 0x104414684b7119e))) (q (q (w 0x145c28e887e9d37 0x167414488dc8a3b 0x3bd62c985010a16 0x2a72fce5f0fc9) (w 0x182c17b89f1111a 0x27c6664858c911b 0x16262aa82630b11 0x7ac0f68c311b0d)) (q (w 0x113c42c8b789863 0x225c17a8018889f 0x1f740fa8724912f 0x1f5a5bcce570ec2) (w 0x11d2664c7e507e6 0x32c0054d87893a 0x29141d884750992 0x395e23188890852)))) (q (q (q (w 0x3c5601a8209027d 0x1e22489c2531225 0x1df278bc73305de 0x3341534f199bce) (w 0x233e46789aa854f 0x213a78dc5750e79 0x26163f187b5130a 0xa6c6ed8ce30635)) (q (w 0xacc09f4ce3866a 0x15cc3b34ddb828a 0xc7c6a0831a9e3b 0x53469f87549a83) (w 0x3aea69fcd230f8a 0x2a3c0db48eb91d6 0x3c7e5578738951f 0x1f5a790cf1d0eb5))) (q (q (w 0x9b2791c75b064e 0x121c34d4f2580e6 0x344c53c89aa9e4f 0x192c30e86490cf2) (w 0x3ca6114852e94f3 0x3cae3a082e70fb5 0x1d026c5cd8b0f59 0x203c3ed882b1792)) (q (w 0x1e140ef8768901f 0xbec2ed8d6883bf 0x117c1ee88789793 0x191c363864b11d2) (w 0x163c76485589ad3 0x24a45c24ec98b1a 0x2fd2494c41116c2 0x11725fac00708c6))))) (q (q (q (q (w 0x3cb6477818b1686 0x1df43ee8a650f8d 0x141c5534f2f8ec2 0x1d0c0fc8738954f) (w 0x7c43b04f318e62 0x3cd65af89d49e67 0x2cfe0398b3f0f79 0x26542488b4709f9)) (q (w 0xb1c6898b3e968f 0x3dc3288673115a 0x14cc5a38cc8967f 0x1b4c38384fd0bda) (w 0x1e943f48491167e 0x265639c8995137a 0x2e5259fc3870885 0x35c46ac8c350216))) (q (q (w 0x228c5c94b47944e 0x33260a787e8972b 0x3cde2ea84630c19 0x2a962b08aa51531) (w 0x1f9439581e90f09 0x104463e8e769e73 0x3cee75988b29cef 0x101c5f583cf098d)) (q (w 0x37521cac3950852 0x352c5154407806a 0x1d2a263c16b09de 0x2fae3c3881b1d7e) (w 0x2aba6a5c48308b5 0x2d644174dd58d1e 0x1df275fc8151092 0x2a3e3598411151e)))) (q (q (q (w 0x3cf63c38a131069 0x1d9279fc2d30f09 0x1e063c08941174e 0x361406980cf1661) (w 0x250615085d713de 0x33724f7c11b17f9 0x16cc2d24ba78462 0x318e08b8c629e83)) (q (w 0x2ea665a824f1751 0x20ba65ac0f710c5 0x2c246234dfd9bfa 0x311a7a1c5db045e) (w 0x9c4016824f1516 0x11ac67645318a62 0x1b04258446b8a52 0x3d1614b8d849517))) (q (q (w 0x8243e38c430e31 0x2a140e64c4383b2 0x6327a3c08d0222 0x141c2e98aa712de) (w 0x31762788c5c9e93 0x7540eb82071509 0x2fd2092c4f1024a 0x81c62e4a858baa)) (q (w 0x3d2e2b9879a97eb 0x23ca666c5d31999 0x23ce07b8b2705d6 0x3ca2593c2b30351) (w 0xbac77682c706d6 0x120c42a4f2981f6 0xc8c3bf4f4d92c2 0x170a7a8c5b31e9f)))))) (q (q (q (q (q (w 0x32ec0784f5388fa 0x3d5e53687b89eab 0x2c5f881771725 0x3d640468c789eb3) (w 0x9bc5e68bfe98f3 0x31e663c895297ff 0x31e40bd80051751 0x135c77e880a9753)) (q (w 0xb540b888290ed6 0x2ea43c3823f17f6 0xd143f342d5800a 0x31e614188509753) (w 0x9601580251115 0x940058bf11add 0xb5641a82d512a6 0x39d26b7c2eb058d))) (q (q (w 0x21fc0c582430d0a 0x8bc3dc82c711c6 0xbbc423879f0452 0x29ec131835490ff) (w 0x15f21aac563091e 0x33b22bec60b0602 0x182c29c835513aa 0x3ec67787b894f7)) (q (w 0x28442f94e7581de 0x3d6630582511896 0x2ea613982811751 0x96c02180690d49) (w 0x249c0ce830f096a 0x3a5a021c6410cf2 0x9445084069890e 0x1a966d1899084b7)))) (q (q (q (w 0x254a1e8c3d110a9 0x27641e84a118f56 0x15d42b08847192e 0xf46171880b12a6) (w 0xd0a6d1cd5309f5 0xe944e443d187a2 0x254c4e4c5610f56 0x1a145d483d10fce)) (q (w 0x3aca1e8c30f0cee 0xc8c5088953074a 0xd1c514868c9423 0x134468587b91a66) (w 0x211c45b82af06c6 0x15d43bf8eb31542 0xfa42c3880b12a6 0x161e14087e704e6))) (q (q (w 0x211c4d685c913cd 0x254c2ba85610efe 0x250c2c3c5871016 0xc8c50882810fce) (w 0x163a1e8c30707a2 0x34da4f3cac5165a 0x174416e4a1187a2 0x2e243e842dd85f6)) (q (w 0x1dac19987d09453 0x254c5dd814d02ba 0x2b160a4815d0fa2 0x1f440a5833f0ed5) (w 0x2cb64a9814915ee 0xd344ec8f570fcd 0x1b2c43685ed05c6 0x14cc42a848309fa))))) (q (q (q (q (w 0x163c2c68c9707d2 0x32745808cf69d2f 0x3adc2c84c9d8a76 0x154468d800b193a) (w 0x13b430582530aa6 0x34cc1a687e6993b 0x192c30e82c705c6 0x8bc3dc8107168a)) (q (w 0x32741358f250452 0x52c3b58e970ac6 0x211c5968cf50fa2 0x15bc2ba8c3110a2) (w 0x202c4a988351036 0x524562882909da 0x327617b8bfc965b 0x3e4083874b0f72))) (q (q (w 0x206c4e98cf781de 0x347274bc4ed1016 0x13ec12283c704c2 0x13f45c688bf128a) (w 0x18b43638099012e 0x191c03c83f519ee 0x202c41a881b0c9a 0x2b1441484ed1d2e)) (q (w 0xa0439687e703d2 0x20fc3fc879f0506 0x91669b8b2d04e6 0x98642385751015) (w 0xc044cd4245848a 0x32a42418855078f 0xf74509464d88fa 0x33dc32688ed117f)))) (q (q (q (w 0x15bc4288261048a 0x76a326cc311016 0x13b44148ac59aa6 0x914618864d1036) (w 0x202c2b7885112a6 0x354c6c44245906a 0x6cc67b8f3c8c9b 0x13c466d881a965b)) (q (w 0x2dc2618c2450f0e 0x211c29c860b0602 0x1f9a5b8c80b0aea 0x1dac1638e8f1a66) (w 0x3b3c11483550f72 0xdac1f1852f1272 0x2dc43a58e75140e 0x182c29c8f590fa2))) (q (q (w 0x1b4c339881b1052 0x211c27e86c70d76 0x13bc61889530aea 0x13c441a880b07ea) (w 0x23725b8c2450f0e 0x307c3868cdb8552 0x1ee411785b919ef 0x13c440d860b1e52)) (q (w 0x34761228787106a 0xbbc3dc82f50fcd 0x347429985ed05d6 0x34ce0898bfc9a3b) (w 0x374a73acf4f0685 0x9143c3828105fa 0x21dc2d98e749ba7 0x13f4369868f12a6)))))))) (q (q (q (q (q (q (q (w 0x34cc3dc4e8f906a 0x1f9c74782e305d2 0x215468e874b1ba6 0x19cc477886d16e2) (w 0x1b4c36386cb108e 0x30c427e89530aea 0x1e1c41a880b07ea 0x3c143a54b71848a)) (q (w 0x76410081fd0fce 0x202c64a883516e2 0xa0c10689cc96e3 0x2dc439682450f0e) (w 0x3ec5c6887e9863 0x8bc53d87b910aa 0x7fc4a98575108e 0x21445e68c310fce))) (q (q (w 0x206c405874b1a0e 0x1cb4044883509e2 0x206e122878716e2 0x1f440e6814907a1) (w 0x254c724898b1976 0xa0c40d82090112 0x9143c38d590496 0x100243fcb710e5a)) (q (w 0x392400582310a16 0x7e43b58d8312a6 0x2f3461887e710fe 0x22441a84ef0506) (w 0x1e1c5b8872d1036 0x9164058c95048a 0x1832200c33719e9 0x1d2c654849112ee)))) (q (q (q (w 0x2bf4245481b848a 0x14542e68f4c8917 0x25de1f9880a90ff 0x29ee116822f0191) (w 0xfce5bd83f318f1 0xa043f38d5311a5 0x202c1f9856f10a2 0x161a1f9c95304e6)) (q (w 0x161e122823f067e 0x1dac405856f10a2 0x5a45dd43f387e6 0x96c3bf4afd8666) (w 0x254c76b8d3696e3 0x2e341f987d0971b 0x2e362c3876a87e7 0x30c6306852318b5))) (q (q (w 0x21444a983f3048a 0x202c2ba88470ade 0x231c40d84fc98f3 0x206e122823f0d1a) (w 0xd0c64ac323072d 0x1f9c173881b1a0f 0x9bc0448b7b1b36 0xfcc122823f18f2)) (q (w 0x15bc42889530e96 0x91454d481b9016 0x2dee4058575108e 0x294c1d785531301) (w 0x230c650896101f6 0x5544148aff0c1a 0x9bc125808907a2 0xfcc122823f04d6))))) (q (q (q (q (w 0x15d442389530e96 0x2dec3dc881b0ed6 0x30c4405856f10a2 0x21444a983f3048a) (w 0x202c2ba88470ade 0x2dee618826a9037 0x524618c3d10496 0xfcc122823f1036)) (q (w 0x211c2b7885112a6 0x86a40dc80b0aea 0x23436e832d0666 0x33d44c582510112) (w 0x254c40d87d105aa 0x33d210dc3f3048a 0xb561f9895315ee 0x5dc54b825112a5))) (q (q (w 0x211a16ac3f305aa 0x15bc2ba88511862 0x8fc0a489531016 0xb543e8824507e6) (w 0x206e1228b7a8dbb 0x20a44ef85611301 0xf4465d8155144e 0x211c40d824b04a6)) (q (w 0x202c2b7857510a2 0xb043b583f3047e 0xb543e882450436 0x345210dc9530dba) (w 0x195c32c42c18532 0xf744bb83c30876 0x117427e8e3f0702 0x191c47486c708be)))) (q (q (q (w 0x8fc41f87f90c96 0x214216ac961048a 0x202c2a9856f0b1a 0x1f440ae882914a6) (w 0x9bc136898b0a46 0xb5452781bb00e6 0x258442a87b9020e 0x8fc2e685db10fe)) (q (w 0x151c10d8787048a 0x914306851512a6 0xf7451c42d584c2 0x25843dc8b2d07a3) (w 0x91411f85db10fe 0xb540a4821b0f0e 0x183440582610a2a 0x96c4a14261848a))) (q (q (w 0xb562c385610c06 0x191c3428ba90646 0x1e1c122823f0372 0x98414087e70436) (w 0xa0416a87e687e7 0x2ea416ac32304c2 0x154e1308245047e 0x2f7c0a180210015)) (q (w 0x8619980e915e2 0x3660cd80d90281 0x8612880211115 0x1dac10c84d101b1) (w 0x1d2c2c38aa105aa 0x19040db80ef0262 0x154c34286870c8e 0x1e1c1408245047e)))))) (q (q (q (q (q (w 0x11f413082830436 0x145442640d985c6 0x87c33281318aee 0x91411f8a110496) (w 0x5046d28c70843f 0x94444580210432 0x186409840218436 0x92c192830d0176)) (q (w 0x843e88a11043e 0x15e42a387f90f3e 0x1e403a807700e6 0x11f4141872d07e6) (w 0x191c0db80ef0cee 0x1f9c06c83470d0a 0x8fc13082730502 0x8610d8787048a))) (q (q (w 0x21541dc80b908e9 0x3dc248848b12f2 0x843a58ca917d6 0x1dc41f87f90f3e) (w 0xa0c39683f300ea 0x191c0db80ef08fa 0x1f9c06c83470d0a 0x8fc13082730502)) (q (w 0x27cc10d8787048a 0xb5426888da8043 0xa043f380211542 0x9841398245047e) (w 0x52c5c640219a6e 0x9842b788510042 0x28a4405821b0f0e 0x14b2010c0210292)))) (q (q (q (w 0x844a940b98b0a 0x2ee1188b0c8043 0x20d206cc3630dd5 0x312c68540218042) (w 0x4aa098c2510526 0xbdc49c860d08de 0xbd42ad82870b0a 0x8bc13588dd0bb6)) (q (w 0x24ec02f80831a16 0x4ae49d8c410016 0x1f6c773815d1b89 0x87e1418dca8437) (w 0x2408e87d7011e 0x8bc49d826b0256 0x38fa095c8dd05ea 0x13443ee8e4510fa))) (q (q (w 0xbe42aa87e9099a 0x3bc68585db188e 0x33c117832b0fb2 0x1dcc005810d0196) (w 0x237409582530e1a 0xbd463a423f85ea 0x914496821a848b 0x4c43de85db047e)) (q (w 0x33c117832b01de 0x43439c870d0ee6 0x237409582530016 0x218a10dc07305ea) (w 0x2a3432884d10162 0x1f6c773815d0d6e 0x1f6439c84870ee6 0x87c38d40b18042))))) (q (q (q (q (w 0x2c411f87d700f2 0xad44b387e91c1e 0x1dcc10d826f05f2 0x33c065810d0186) (w 0x94c195800b0e1a 0x1ef411785db0256 0x237407782f50262 0x78c0dd40b19a16)) (q (w 0x117c14183e70e36 0x15bc32888ef0fca 0x121c2f687070dfe 0x14cc17c87d70fd2) (w 0x14bc3b987390fb2 0xb409181171852 0x3bc17180b1190a 0x176c17a88dd1a16))) (q (q (w 0x1dfc3f240b1845e 0xabc15587d70ade 0x244a058c2f50162 0x2c45c7412b8efe) (w 0xa5c68541e385ea 0x87e0aa87568437 0x8fe2bc81e31cbd 0x91639e856f0e91)) (q (w 0x98622984490b59 0x2c64282830489 0x35c404481d50196 0x2ef453a42d59912) (w 0x33e452f43b98b06 0x22a405583b98772 0xa0c5e6890d0157 0x1d24044807f1ab2)))) (q (q (q (w 0x15d42b787470e8a 0x13bc278873d0ae6 0x6a216ac2d50c16 0xccc43243f3867e) (w 0x11f4676874c88df 0x134c26a86ce890f 0xd0416a8f308917 0x7640fd87431bc6)) (q (w 0x2a7462e800a85ab 0x33c6e4452d9af2 0x15de27288b48aa7 0x139419e825f1691) (w 0x161e78d87448b07 0x160e16a85830e71 0x5ac00580530aed 0x37ec26389251c22))) (q (q (w 0x76416a87390b06 0x2a74492800a8aef 0x15dc6f38d39181e 0x15de3a181d909da) (w 0x269a2c1c5730e8d 0x75417a860d0bb2 0x2c04081d300c2 0x2240ea4659953a)) (q (w 0x379c32c811f0ccb 0x1d0c16a873903b2 0x3cdc15a84be8cb3 0xcc461e8319069a) (w 0x1ea218cc3311506 0x203225fc71700f2 0x31b2343c72f00f2 0xc6414086f70b82))))))) (q (q (q (q (q (q (w 0x39e463b43198662 0x26e41988bbb12de 0x3134279860c8dbb 0x16c4e5818302f6) (w 0xcc4128831b1776 0x1ddc50a88008dd7 0x239c23e8a148def 0x50c23e86f71206)) (q (w 0x6fc00f821707ee 0x94118888b00e6 0x1b7428586eb0016 0x67c18d8bdf055a) (w 0x31ac5dd82510292 0x9fc18c83311372 0xa04637834903b2 0x96c1408e6c803f))) (q (q (w 0x2a3c743401f803e 0x85c29a8e130042 0x32840ec80190b76 0x5dc64f826e804b) (w 0x13440cf8025037e 0x258c15a81491372 0x31ec17e824f06a2 0xbd44b48c4b04a2)) (q (w 0xcc418c801f069a 0x70425d84f2804b 0x177c30689631d32 0xd341a88969004a) (w 0xc6419882f5003e 0x962e6852a803f 0x67e3a480fb0f6d 0x33ca0dfcf2d0d8d)))) (q (q (q (w 0x168a10bc74301f6 0xc66419819f1122 0x82198cadb0041 0x29e40db43498b62) (w 0x168e2e080208a6b 0x41c0ae8dc71b79 0x170645d80208b63 0x11de23b860b08e5)) (q (w 0x173e2e7849516d5 0x1db22cfc59f0041 0x23d44e946dd8296 0x1bde19a8cf48dd7) (w 0x3c3c5c4831516e1 0xcd418d4315901a 0x7a18ac251062a 0xc540c3472d89da))) (q (q (w 0x1d2e5a98020862b 0x26923b5ca850041 0x172c27f478789a2 0x1f642418cc889ff) (w 0x2d123cfc50708c6 0x1b1c32888ef1a06 0x1f923dcc1070da6 0x1ee42b784f91aa6)) (q (w 0x1e7c17647d18fae 0x1f743ec87a50fa2 0x2c4176479f88c6 0x1dcc7518b8f0f3e) (w 0xd9c2c28a748f3f 0x17f42d38433174e 0x32041188d8517e6 0x141c231860b000e))))) (q (q (q (q (w 0x29d42c2826c8b4f 0xd9c129898314c2 0xa7450b800b06ca 0x23dc0178507055e) (w 0x1ce2017c4630c16 0x18fc6f347d185aa 0x9fc589463f83b2 0xc6c157877e8fb3)) (q (w 0x210a3f3c2510646 0x1fe62b985750dee 0xa0c1a281e90e4d 0x38a43f387f904e6) (w 0x1a342b985751086 0x13942858aa48fcf 0xc8c2b08aa116ee 0x1e0439381e9068a))) (q (q (w 0x38a40d982730506 0x7a62b985751086 0x39ea3c0cc951c51 0x3c046e181db09a2) (w 0x210c7148823052a 0x15d4116800b0ae6 0xf9c1f08a068ff3 0x1214405cd690376)) (q (w 0x22343a2481b81f2 0x2cf44a48dc31036 0x2c17a87e10ff2 0x322a3f0c575045a) (w 0x1f8406487f996fe 0x1a3c0f447e1845a 0x3afc16c86d30526 0xa0c39383f505ee)))) (q (q (q (w 0x2dfc42480c9022e 0x370c40d87451c52 0xdc208bc5751292 0x3afc14586d30d1e) (w 0x1c9c3c083f50d06 0x9bc12880870f96 0x120c006811704d6 0x1e645bf88490192)) (q (w 0x370c4a488390fe6 0x45e2b985751086 0x206c3a287e1111a 0x7a62ba89491b86) (w 0x182c4c18d7b05b5 0xbdc129811704e2 0x1d142b9884303d2 0x15d44a48dc31036))) (q (q (w 0x11f44f18ebe822f 0x6ec3238d690d8e 0x359c2858b4b01de 0xbdc71581b309e6) (w 0xfd44a4881b0e8a 0x210c1298cfd0e4e 0x15d40f48e290ae6 0x29ec3fc41e99b86)) (q (w 0x45e6e1811703d2 0x7a61fa866f13a5 0x82145c0831475 0x247418842d99246) (w 0x10a621480208cdf 0x822ebc5d70041 0x172c01045d58baa 0xa5e14b80208b97)))))) (q (q (q (q (q (w 0x8214dc29b0041 0x16f4010429d853a 0x16ae2d580208b7b 0x822d4c5a90041) (w 0x141c01045ad8b5a 0x1e0645180208a0f 0x10da286c5930a19 0x107c01044378b26)) (q (w 0x108e2118020883f 0x10c2213c4270041 0x10bc01044318b26 0x174e2e98020885f) (w 0x822efc5930bbd 0xa8c01042a18542 0x1e664df80208547 0x82285c5930a15))) (q (q (w 0x273c010465b8cb6 0x8ee11d80208fc3 0x823fcc8710041 0x29cc01047098e12) (w 0x20d62c98ab49053 0x8241cca170041 0x164c57d483f963e 0x21365d88020908f)) (q (w 0x82428ca890041 0x2974010485597ba 0x21c667d802090cb 0x8243eccd30041) (w 0x2fcc010487f9666 0x22d668b80209147 0x8245dcb250041 0x2bbc01048f597da)))) (q (q (q (w 0x1b163628020923b 0x82491c9e30041 0x2484010492d94b2 0x24e656380209243) (w 0x824a1cb970041 0x19a401046558caa 0x254e6e080208cd3 0x824b0cdd70041)) (q (w 0x164c43349699c1e 0x21be437802090cf 0x824bbcd2d0041 0x222401040038006) (w 0x25e654180209113 0x8221ac5930869 0x24c401049839332 0x26666fa80209263))) (q (q (w 0x3122462c8c50041 0x17f401049a78b26 0xa9615280208bfb 0x824dfcec10041) (w 0x220401046fd8dfa 0x272e59880209103 0x3baa2d0c5a10041 0x164c26549cf8b26)) (q (w 0x278e67180208997 0x82153c593054d 0x2dd40104a119cae 0x28a66d58020942f) (w 0x820a7c14f0041 0x3cdc010446388c6 0x29667a280209477 0x8252ecaa70041))))) (q (q (q (q (w 0x33340104a619e92 0x29d65ca802094e7 0x824e8c9d10041 0x25040104395872a) (w 0x2a0e66b80209283 0x8210dc21b0041 0x98401048f791ee 0x85e2c9821684c3)) (q (w 0x822c9cb770041 0x2d2c01044ff89fe 0x1e7e3cf8020950b 0x822d3c5a70041) (w 0xef4010402f805e 0xef6687871a8043 0x2a2630582b51949 0x2782546c8950f9d))) (q (q (w 0x7fc72649e18942 0x174417c82de951f 0x31cc6974aa7823a 0x1455485d913ea) (w 0x2aa62788c6102fe 0x2a55ac17b179e 0x261c7144aa99552 0x2b1e27888c30a16)) (q (w 0x2b1c56dc4f10a99 0x2b1c1288ada958f 0x2b1c461876a958f 0x1dae2788aa9023e) (w 0x2aa673685391a5d 0x1dae55a8bfb0ed5 0x2ad60bc842b1749 0x2b1e002808b1781)))) (q (q (q (w 0x2b6e1fa827311a5 0x2bbe342818b1a25 0x94c57bc50d188d 0x24ec11785db15f7) (w 0x2e2a586c08b000a 0x5dc1604b1384a6 0xc3c7a88596963f 0x1b0c35f86230dd2)) (q (w 0x2aac3a981551b5a 0x2a94280850b0df6 0x158455087a30f5e 0x12b412580f504a2) (w 0x207c241882a8b2f 0x2cb644184fa964b 0x13ea598c5850a55 0x1db426b8af90266))) (q (q (w 0x21043d088370fd2 0x23fc5b141338fa6 0x23fe26b84831c7e 0xc9c26b8b2d061d) (w 0x63c0d74b2d82aa 0x15ac3db418f97b6 0x7fc16a41af8f6a 0x27b420888ea8ad7)) (q (w 0x2cce00f87a491d7 0x1eba09dc13b014d 0x84a5a4c75303e6 0x1c5c3a98b4b867a) (w 0x7fc0fe81f30f4a 0x2d5a5a9c7350f5e 0x1e945a98b7183b2 0x306c3d24b7591aa))))))))) (q (q (q (q (q (q (q (q (w 0x1d4c3d78b530402 0x1ac65d4b7796ea 0x2e360e780a716f7 0x6940538b7b0399) (w 0x2dec201858a96f7 0x2aac01c87a90112 0x36645ea87a48b17 0x1d4c5bb87170b16)) (q (w 0x162e0ec8b5316ea 0x2d2e6cc8b4b0f49 0x2145ce87210015 0x2760e9809d0102) (w 0x27604e8bf91739 0x68c65d825f0279 0x29c5c6806b0342 0x2147aa409d813a))) (q (q (w 0x364204ec09d0102 0x363a0d0c035173a 0x2746c881c71d32 0x162c0ec8b4b0342) (w 0x23545ab87a4813b 0x2760ec809d0ea6 0x68604e8b490e69 0x68e19e825f146d)) (q (w 0x68c3d281ff0f5d 0x68404e87350b16 0x27604e87351596 0x27604e8b770e2d) (w 0x16a20d0c27f1399 0x141c3d9425f8812 0x3a1c26b8f208b17 0x19d60a486748b53)))) (q (q (q (w 0x74246ac1f90f8d 0x23543aa4acb82ce 0x2b0c55b48d58f7a 0x1f0c3738770956f) (w 0x643aa87c50f8e 0x17b40c347c3857e 0xc9c21c4b498e0e 0x1f8c3e681550da2)) (q (w 0x3ac25a5c8250ece 0x87c3ed4b5390be 0x2dd6757881e843f 0x19dc46389ab09f6) (w 0x10625bbc6850d1a 0x1f6c3ab84fb02aa 0x10665bb83431d62 0xba45bdc1551055))) (q (q (w 0x188c4d5821f15d6 0x106442f84fb0da6 0x29dc2f44419857e 0x2dec3b645e985d2) (w 0x1d9c0fc8e3e94ef 0x16da575c84f0fc6 0x1a8c37c83ad0a92 0xb9c06f86310c6a)) (q (w 0x11405b840f05d2 0x2e1425a86d10782 0x1ba4342819d0336 0x19ec33b86430d82) (w 0x554193830d0cfa 0xa041cb4045851a 0xb146b682c2816f 0x66e610889e81bf))))) (q (q (q (q (w 0xcfc2c988471a5d 0x24fc2b98e7e875b 0x18d62b085b79672 0x139c28184e5075a) (w 0x2ab21d6c89f1556 0x227c19f83ad0c6a 0x18d617e89c2875b 0x1bc07181a90196)) (q (w 0xeb419e8abf1bf6 0x1be00481d909d2 0x140c1b480390159 0x15844a840ad850a) (w 0x16b44c185d30c87 0x7c3aa86a39cee 0x2fc408780cf0eba 0x1db41428009000e))) (q (q (w 0x39c31a46f99a4e 0x114c26e875f0df2 0x242688071015a 0x1d7614286d48df3) (w 0x18a400f86a30f85 0x20dc31a8bf1021e 0x112422984dd103e 0x1be405681e101ce)) (q (w 0xa1400384d11c5e 0x7640ee875d00e2 0xbd404e8d270012 0x316a351c06f1d46) (w 0x24a44c18cab0a86 0x18a400f87c30906 0x1dec0778bf1021e 0x112422984dd0c6a)))) (q (q (q (w 0x379c056836501ce 0x1a8c750877d0e9e 0xa1404e875d00e2 0x3a8c0ee82f51a4e) (w 0x764003800900de 0x3c0c6f3406f89a2 0x7640ee82850efa 0x3c0c71740ad9d46)) (q (w 0x3a8c0ee8285015a 0x39e1d680ad83b2 0x2b40738c1b1c79 0x7646ab819a815b) (w 0xe3c60540e7867a 0xeb60d98e2e850b 0x3914229c33d1479 0x9122a1c1b3075a))) (q (q (w 0xcf41a882458502 0x2d4231ac1d90fa2 0x1a8e19e80ad0502 0xa345b082e31461) (w 0x1f3c4138ee9146e 0x1c8a37cc01f0f0a 0x231c6788b611132 0x38543e3475d8d6a)) (q (w 0x1d7417f8ca09133 0xb8c44c8d130ce2 0x76437c8d57069e 0x27407d801f067a) (w 0x1a8c44cc62905ea 0x150e2a184e50c6a 0x370c2b7807f1065 0x1f741b481fb1002)))))) (q (q (q (q (q (w 0x1f8c28188468d47 0x1f5c2b785731bbe 0x150c2b586a29253 0x2a3a2b5c4e709d2) (w 0x15ac3ee83691252 0x139427386350a86 0x13c4296454389d2 0x1f443ee8a8f0ad7)) (q (w 0x18d62a181d91c8a 0x31ea351c33d1aad 0x24a6140826517a6 0x24a2092c1250015) (w 0x2a8c005492993ea 0x13c46bf81251252 0x2fd421b833d16a2 0x150c51b84e509ce))) (q (q (w 0x14e0298b2689cf 0x28dc273816719be 0xcf42a181d909e2 0x76429640e781ce) (w 0x18d40fd84e789e2 0x39e2a180e71c8a 0x1f720fdc1ff1e65 0x7ee3e881fb19b2)) (q (w 0x7640d0452d81ce 0x394c332452d8a5a 0x18d627886588a87 0x1c943a181ef0ec1) (w 0x39e073852d1a72 0x14b60058c411ae9 0x15844148ab706d1 0x196628384170ba6)))) (q (q (q (w 0x23021b2c36510c9 0x172c45d85bd15da 0x196476e45cb8ac2 0x22ca332c56f0f6e) (w 0xa0c247486590b2 0x2a4035800a9183 0x27d614189299d96 0x6a518c60b16d5)) (q (w 0x1ffc3c88a3d8fd6 0x2a3e5e583190ade 0x2a8e703856f1945 0x3772547c019151e) (w 0x2ab617f85c50676 0x2ade10584f10b9a 0x16a460a866b1c7d 0x8a40c38d2b1d4a))) (q (q (w 0x246c5ff80b705c6 0x30e44004abf83b2 0x14942b7875b0ffe 0x2afc5c54b278632) (w 0xbd400c8b27016e 0x81c27781c503b2 0x82c2788ca1003e 0x1d4a103cab70676)) (q (w 0x36bc50087af15f2 0x2d4460d82449403 0x328450f4245867a 0x135c0aa8d390822) (w 0x1d0439b8d5705fe 0x2d5c1a787310e86 0x6427782450676 0x13c400f820705ea))))) (q (q (q (q (w 0x344c3ae8670848b 0x2edc59380fb0df2 0x39c13f82810a4a 0xb8c17f8e991942) (w 0x644e6833b069e 0x6cc097801f05ea 0x914278820709de 0x1f1c07d8d12840f)) (q (w 0x1dfc3e742458f5e 0xad42b9856f0f9a 0x2d8a17fc7c10562 0x1aec47486c7135e) (w 0x257c6de46bf8d7e 0x27cc3a446f9982a 0x1d762b9856f0e8e 0x120c507495f8602))) (q (q (w 0x15cc0c38ea50f6a 0xe4c1018ddb01de 0x297c587836b1592 0x1dfc2c2850d0a52) (w 0xac474c82b5116e 0x13bc278860b05ee 0x3bc535439385c6 0x5241ed83e3039a)) (q (w 0x104435f84b30962 0x15bc41988271c72 0x2244d7c4ef09e2 0x3a6414384d10412) (w 0x3af21c9c2070726 0x10c24f9c26b0aa2 0x151452f4a6b8892 0x5941368ac90aa2)))) (q (q (q (w 0x13bc30580d70392 0x8c4296810b09e2 0x9b22a2cc6b13e6 0x42c06b82570392) (w 0x26cc69d49f38012 0x15cc5a54ab78392 0x7340ec82031626 0x81c277825704d2)) (q (w 0x2afc620826c957f 0x2d2c5c54b0f956e 0x15c0d48b790ae6 0x4e413682570de2) (w 0x2adc58781cb0386 0x15141cb8c9113e6 0xaa445b82b314d6 0xbdc1588e99056a))) (q (q (w 0xb8c10384ef0726 0x257c3ae84f1112e 0xc242ce413985fe 0x152434787030686) (w 0x6c5a786d30d8e 0x120c2088e3f143e 0x28b40358c228037 0xc260448d831cc6)) (q (w 0x71c0d288591bb5 0x22415882b30612 0x3a0c1cf8aab0072 0x1454268801b03b2) (w 0x1e4427787ff05c6 0x81c3eb88010fd6 0x13c444b880d1d32 0x1d6c26b80448567))))))) (q (q (q (q (q (q (w 0x1cf418082b2808b 0x320209cc2ff0272 0x2b2452f89150b0a 0x182c63d8e99116e) (w 0x94428689631caa 0x13c44b181691896 0x377209cc13909de 0x1cc2159c60b0b8a)) (q (w 0xc743858149175a 0x1d1c4de8f1e85ff 0x1b4c1d38d0d0d1e 0x1acc27c8b4f01de) (w 0x134460b43098822 0xacc65082ff0612 0x1cfc3a084110e86 0x4e410387d10e7a))) (q (q (w 0xace19a84ef09e2 0x1b1c47783e316c5 0xbfe20884f9169e 0x14e472e8f590a19) (w 0x2c5a184c4f11336 0x17d45888e6d0796 0xc2630583090b8a 0x152468a870316a9)) (q (w 0x13e45a781490d8e 0x1dfc2688807143e 0x16a21c9c3350c0a 0xabc12d87010e16) (w 0x15fc40483930b66 0x3ae440684110906 0x13bc3ff88010fae 0xe4e2788019040e)))) (q (q (q (w 0x4f40a0839d0945 0x172468a81c1038e 0xe7627882af0576 0x1c2c15e84551821) (w 0xe9e19a860509de 0x346a0bdc17b17f5 0xa6400582311662 0xcd41ce8603074e)) (q (w 0x1434184817b0c16 0x2c118888a873b 0x94457381c91caa 0xe760bd84f1073a) (w 0x2e9c118888b0a19 0x2f7a1d3c60b011a 0x2c7c00543cb866a 0xc241ce83a708ab))) (q (q (w 0xc2609c82b302f6 0x15cc75285a915d5 0x3bc1648671118e 0x143455b8eab039a) (w 0x13c444b820709de 0x24341dc8a46873b 0x8a41ce8e49074f 0x224141807f179a)) (q (w 0x23541cf8b79051a 0x81c27884ef0c16 0x2b84296439d83b2 0xc2c69543b98506) (w 0x1516164866d0cf2 0x95c0358bf7145d 0x3a40448d830772 0x26022a4c09d073a))))) (q (q (q (q (w 0x6a413186d50bfe 0x59c02b8c470356 0x182c2868257000a 0x360c00545c989e2) (w 0x1b5611885ff84d2 0x42c37d803b0279 0x13c4623800b0aa2 0x12ca378c60b04a6)) (q (w 0x2cda35fc4110d7e 0x504011852f0a72 0x1b543788111027a 0x3a42a485c904a6) (w 0x182c0ec809d073a 0x13c418481391a66 0x4240808a1a8047 0x1ad437484611b7a))) (q (q (w 0x19f433d83a907c6 0xa3420883111d36 0x2341328da0873b 0x32ec1d4c1cd027a) (w 0x5245ba820301d2 0x20043e387af073a 0x13bc3cb87f1103e 0x151c12584f1112e)) (q (w 0x94c65d454984a6 0x19ee072800a8b93 0x13c55043a98752 0x1bca374cda10286) (w 0x36f426886218c42 0x98c62385011542 0x1ba60aa8cc70dd2 0x11845b181091dbd)))) (q (q (q (w 0x1aec25883a307c6 0x54c62186c711de 0x1efc3c6875518b2 0x182c20886e90f92) (w 0x2bc01185c90a92 0x94c101800b01ca 0x13c444b81391a66 0x1ba628a84ef0612)) (q (w 0x228423e899b1055 0xc2c33e88c709fa 0x1d7c14683f5064e 0x1ba43ed87c50e46) (w 0x8c125820709de 0xc2469984f10a92 0x1ba610185150272 0x36bc3d181550ea5))) (q (q (w 0x34cc18481b30dd2 0xea374c2030272 0x11f455081431592 0x1d4a378c41115f2) (w 0x1bc43a88759073a 0x233462146fb8a8e 0x104437d8c590966 0x80c278889709de)) (q (w 0x231c58581428df7 0xc44139867d1b42 0x1d7c14683f512fe 0x1eb43ed87c50e46) (w 0x17242a486e90df6 0x2c07282070046 0x34cc12582530406 0x145427783090272)))))) (q (q (q (q (q (w 0x1f04378875a8dd3 0x2c07286e90ffe 0x94c27783a90406 0x8c2e485150a92) (w 0xc2444b81391a66 0x25fc3ad402389e2 0x1bc63eb871f1abe 0x266c3d087fb0739)) (q (w 0x2be423e84830b2e 0x15240ec854702aa 0x34cc143800504ae 0x1bc420885150272) (w 0x9bc13982090406 0x225c125808d0462 0x13bc10384f10612 0x1bee61b8dbc8b2f))) (q (q (w 0x1b5c268822309f6 0x331c1ce815f1542 0x165c3a887590ea6 0x13c444b84ef0de2) (w 0x9cc2a3800d0496 0x95c2a4820303b2 0x9bc1048287000a 0x34cc103808d0462)) (q (w 0x57e28a81390612 0x12cc0ca83e5012d 0x18bc35d83450962 0xfd436986c70d1e) (w 0x1d5462c87191886 0x10440af87bd0f82 0x9cc278889709de 0x95c2a4820303b2)))) (q (q (q (w 0x9bc1048287000a 0x34cc103808d0462 0x25e28a81390612 0xa3419388b11805) (w 0x1f6c3e287230ebe 0x82410180970f5a 0x34cc184820709de 0x9bc139824b0272)) (q (w 0x13f204bc08d0462 0x52423e83111106 0x23408881cd0282 0x3a1c011882682bf) (w 0x36a409784ef0ade 0x57c5ce81958366 0x1f14146824b01d2 0x4e469987ad0612))) (q (q (w 0xfd41038e85025e 0x207c0d98da90e46 0x314376415f89de 0x17247a3800b0752) (w 0x3a1c413825302be 0x4bc18481390ade 0x57e27781b31b52 0x35640048d83074d)) (q (w 0x209c1dc828300fe 0x13c4305856f1d0e 0x8240d98da909de 0xc9437043a78112) (w 0x13f417283450906 0x62c46386ef0d0a 0xea614686710cda 0x20ac4cd83551621))))) (q (q (q (q (w 0x8a413983a9114a 0x1e5428a827104da 0x1f1414687db1042 0x1c8c1fa8e850f5a) (w 0x15bc4138e870ae6 0xc2444b881f074e 0x81c09781391a66 0x13bc27881b31b52)) (q (w 0x310407286ec86ab 0x57c1aa808d0396 0x57e0978139074e 0x7041aa80970329) (w 0x4bc1d3815f038a 0x1f3c57c876882bf 0x2d2c72e8974832b 0x11a40ca86e90a1a))) (q (q (w 0x34cc10384ef08fa 0x225c0af84110272 0x80c0ec84f10612 0x311a1aac12f012e) (w 0x14343da8975157e 0x13c430586e91336 0xc2410381391a66 0x4bc04b81c30382)) (q (w 0x25e2b9856f06aa 0xfdc3b48b2d0fc9 0x81c2b780970f9e 0x7640af812f0612) (w 0x1ea204bc24b0406 0x25c3eb87c1008a 0x57c09c8d33040e 0x80c0ec812f0612)))) (q (q (q (w 0x25e2b9839c808b 0x20043e387af16ea 0x1e921aac7970fe2 0xc44187828d064e) (w 0x5546d686c30c46 0x92c0228354861f 0x4e469984ef0a2a 0x4bc184889702be)) (q (w 0x17da022c20309e2 0x2294290876d10ca 0x1d9c1d489871542 0x331c1468573050e) (w 0x1d5c3a887530e26 0x14543ad87550ec6 0x9cc11488970c16 0xe9e4cd8286873b))) (q (q (w 0x2be45a783e30f81 0x135c20888ff0906 0xee663381328753 0x11f457c82ff0f81) (w 0x10441d483b9074e 0xe761ce84d704da 0x225c10381391a66 0x57c278812f0612)) (q (w 0x9b4138820303b2 0x300a1dcc1c5008a 0x1d845ba83270872 0x1f1c3d787250a93) (w 0x9b413983b90fba 0x13bc0e28203008a 0x4e46998309040e 0x21940d64045825e)))))))) (q (q (q (q (q (q (w 0x35f429c899b0572 0xae6752828701d2 0xee67528987050d 0xa1c0748b370281) (w 0x1be411482710396 0x1c942a485010a1a 0x57c02282730f5e 0x1f1c27784f1112e)) (q (w 0x34cc42f87dd0612 0xee4103812f0272 0x327c13843b9840e 0xae40e4816702ca) (w 0x1ebc39285490772 0x34cc27787dd0f8e 0x4bc18482070272 0xe9a15cc273008a))) (q (q (w 0x19c435a8b6108fa 0x7341dcc0ef0592 0x8a4118800b02ce 0x81c09c82711b06) (w 0x13c40978309112e 0xa1a2a4c04502be 0x10c22cbc2af1afa 0x42c07180d71b72)) (q (w 0xee22e4c4f109de 0x310413881cd0452 0x57c27888970b92 0x4e41848597008a) (w 0x15221dcc207025e 0x9c21dcc3b90392 0x34cc2788897073a 0x57c09783090272)))) (q (q (q (w 0xe761038b790572 0xb9427e861b08fd 0x1c4c66383eb068a 0x1d8c3ab87510eb2) (w 0x1b044638dad0eb6 0x36f437a86f30d1e 0xe741338c470a02 0x13bc3058b791e8e)) (q (w 0x225c0af8411040e 0x114278812f0612 0xea1cec2b904e6 0x38c0a0813d050a) (w 0x2340e582671882 0x15bc67542678c16 0x61c40685470ab2 0x2d846de84830a02))) (q (q (w 0x19c433686b50dde 0x2e740e680ef0592 0x99c13882290462 0x4e4146839d0772) (w 0x4bc184889702be 0xa1615c804509e2 0xe7604e88fd1dc5 0x2e740e680ef074e)) (q (w 0x81c13382710462 0x57c2788309112e 0x1ea41fa8469008a 0x4bc09c8d330e2e) (w 0x18943a943b98572 0x1e9438b83f50772 0x34cc10382850f52 0x9cc0af812f0272))))) (q (q (q (q (w 0x11f417f42858572 0xea43e781331336 0x10443aa8c590ade 0x1c6410087c107ea) (w 0xe9c71d41338f7a 0x80444b86b308fa 0x36421d3c7bd0e32 0x73407783a709a2)) (q (w 0x360c118800b02ce 0xa14099826704e2 0x13c444b84ef0572 0x4bc18482070272) (w 0x2a133c04502be 0x1584143428595f6 0x1412b84d1134a 0xae452684b28573))) (q (q (w 0xa1408881cd0292 0x4cc1fa82011b06 0x1ef43e087c70e32 0x4e410384ef0c16) (w 0xc2444b815f0822 0x98c02284f1025e 0x502099c26704ca 0x369c2ce42b981d2)) (q (w 0x188c35b86f516c6 0x11f4234828d0622 0xae40c643a78822 0x1841d38141018a) (w 0x13bc30581cd0292 0xc2444b81391a66 0x92c0af84f1025e 0xa1215cc26504c6)))) (q (q (q (w 0x4cc15c810b0222 0x13c4305826704c6 0x3a41f94133808a 0x42c022800b00ae) (w 0x292202bc111038e 0x11f42348b61051a 0x2c1298f1c84cf 0x10441aa830f0eb6)) (q (w 0x120c0c342b98496 0x16cc6d943a79d4a 0x1bbc185859b0646 0xa34164866d0cf2) (w 0xfa44fa43a98496 0xea43d7839d176e 0x99c15c80571462 0x225c10384ef0a2a))) (q (q (w 0xa9c0e180ef02be 0x4bc09c8d330612 0x72c08882850452 0x15e30584f10216) (w 0x15c00582531a55 0x4bc184810b0222 0x82401a814480af 0x234118826f0266)) (q (w 0x19ea153c12f0272 0x114099814119c2 0x15c153812f0272 0x184062800a8573) (w 0x8240448a2d0282 0x4bc09c82a70572 0x1d4404b42a780ae 0x3a6c18783590eb6)))))) (q (q (q (q (q (w 0x316450f40978822 0x5941aa809711aa 0x10440a480610016 0x303429740618496) (w 0x38c0448269027a 0x25e30582031b06 0x1f1c46a8c5905fd 0x22451642b98f82)) (q (w 0x1da4011876685ff 0xc3c3ad856f0ae6 0x92c20882b906aa 0x11f4234806105fe) (w 0x13c444b815f054e 0x4bc18481391a66 0x15c28a84ef040e 0x338404b800a8047))) (q (q (w 0xbfc02281330046 0x13bc28a89db00c2 0x13c41848897040e 0x11a423e805702be) (w 0x4bc09c8d33054e 0xd46c78f468047 0x8c413781330412 0x13bc02b8023011a)) (q (w 0x8e09783090272 0x116046823104e1 0x36b202bcd831ac5 0x1da43db8a8d119e) (w 0x237c6de40618f9e 0x1f043d4839f1e46 0x1404030856f0fae 0x5242088e6d12de)))) (q (q (q (w 0x3140b08af8812f 0x6343e0839f0eb6 0x388c03080970ade 0x1044516814900ae) (w 0x3c8c48f40578412 0x1f043d48c091abe 0x10442b78060812f 0x36540aa862a82c3)) (q (w 0x388c278889702c2 0x365204bc4ef012e 0x13444d7416184ce 0x28c465b80a10356) (w 0x8a4278889702c2 0x9b4141820904e2 0x134454540a181d2 0xa2c51786710742))) (q (q (w 0x1ea4604800b0592 0x71c04b80e90142 0xa0c02b80ef0216 0x9b411482730266) (w 0x4e469984ef04e2 0x225c0af8411040e 0x114278812f0612 0x2be471140578046)) (q (w 0x25c315875a812f 0x128c2478368812f 0x72c33d86ec8143 0x15c0458089038a) (w 0x4bc09c8023008a 0x382426b8a8e8047 0x6420880971c46 0x25e6928da880af))))) (q (q (q (q (w 0x2ac2099c52500ae 0xa3407d8327133a 0x1f6c3a08f2b0ebe 0x331c5ec415f8f5a) (w 0x104457c87310ea6 0xf1435b415f82be 0x85c3b08b75064e 0xdd40af87dd0f5e)) (q (w 0x14e4243415f8032 0x269a0b0c0191942 0x1f1c3d1871907ea 0x4cc0b0815f0f82) (w 0x641ba860b0a2a 0x39446658da882bf 0x375474341c5998e 0x3b9436987db1e56))) (q (q (w 0x71607d81c509fa 0x15cc3da8251133d 0x72e1ba81c50f52 0x3a941738dd50d6d) (w 0xdd43ee87af042e 0x72c5db42678032 0x641ba8267038a 0x12147108ee8838b)) (q (w 0x57c15981c502c2 0x13c430581b30032 0x57e011820709de 0x1c920e2cca31001) (w 0x1c3417041cb9db6 0x8bc4ec805d0552 0x57e0af82a78c16 0x33b41998bbb1551)))) (w 0xace0af860b02d2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,121510666362994),(12,14362787926),(13,90553455116412463424674242308927899974675712025313312),(15,14362878139),(16,16107987058),(17,1040454120140644467),(18,1121523866068074662),(19,126456052449450),(20,8523413698179507732623),(23,41210834812539132203867341071372566642),(25,1188999232510689289),(33,567608602161276519391595796357003050434577),(34,127005002817671),(39,132505983983792),(40,2332739577330310856690096788619295),(41,56826339537857106123284619),(43,326707298047872376391848894160649044058144),(46,11812520075),(48,326702977488978606511650112342177929117722),(50,111612242542731),(51,1058466319492587659),(52,12618117929805699014681),(55,1085489016835563553),(63,132506654941329),(75,1080986520745885726),(78,12214255649),(79,65288783350142316842197135),(80,72846304004942242701181104),(82,58034933307062961994530849),(85,1508155971290449502527348303936626119619453238572005597326),(86,132505983500321),(88,129208119910464),(89,708186330525489717430808944659),(91,132506923311292),(92,72846525428928118129041574),(93,1058472918575620231),(94,34456821090471478885957638),(95,2028471242300489109506482273075206),(96,916177787583101432530488442964),(100,8486502173637977514081),(108,1117025214175772877),(109,136905372188702),(110,16616891588724640494861850376637980693),(111,93702598165047054264844328),(115,121506236358689),(120,67101286662874168734859398),(122,135801901146166),(139,69521130658506892114133023),(146,539806844012511055577709920394),(149,9003069559448427348107),(152,129208119943351),(153,2676392991920772035456541011989788881804591134),(156,8523400166486213287960),(157,537328847096122236276697055372),(163,4381475898980263973644066238890120),(167,136904970092658),(175,69823694123322665361080435),(176,74357830277392396130123865),(177,1825580289944514897476308764278790),(189,12550660235),(195,16644915320),(196,4462669911486872350414054800654482),(197,3383607),(199,4462669911486872350414054800588938),(202,4868238865723254535751849076211744),(205,10604380193),(207,8855256894083166822423),(208,12953321617),(209,120959232368797),(210,66800826086393288456257672),(211,995398333932773533),(215,131957100298294),(222,26297162157915291007500302),(223,874021033058849703535061688342),(226,117657945448526),(229,684626314170916880),(237,29319845736435318991872026),(238,86871888756769),(239,8855148809891133005857),(241,15503646784),(242,2398324453952106733582),(244,29319845682366284872990737),(253,105563586494497),(259,1040454122422394995),(265,106115489833105),(267,6937123890989139388337624120483895),(269,127005942538354),(271,8043645193032022056987),(272,11806461178465904492561),(273,194620672491619),(275,1819509227992186914),(277,1324114368224616454),(281,8523413698177427456135),(283,1324114368828596230),(285,136903292018802),(287,105565398114368),(288,239478555724302879372056982676053456799775627191435274),(289,33853797224871843596697634),(290,767579046122680660263902314521),(291,931039717331005828323848421448),(294,13282160193960348811304),(298,1058448728715944075),(301,16443596987),(303,1108019663919267923),(304,1108007018663657586),(307,296761784698631275127209539385658754924569),(322,609136322690466510438440943731),(325,7453250304037310570635),(328,1378164162030886930),(331,12282388594),(333,12550824050),(334,12013690994),(336,102816619585650),(337,100617327632498),(338,614092012594616748403703898226),(339,1040454121751445663),(345,5050891987013000060475185994793075),(348,4422040718791956252641306880958522),(352,12550619283),(357,131953946189936),(358,34760011924706101771714630),(359,85221950218374),(360,842273747645980823),(361,1080925487582421023),(362,83567246057496),(364,1062978720179241074),(366,1121496924475826326),(370,11806208971389213605905),(374,15436611648),(377,297135834935421602510680637464),(378,1581239),(383,716157013416132753),(388,8523400167585724915736),(394,16644530296),(396,39881261889498400266438196853694193696),(400,120409074057355),(405,968374537145335946),(408,15503966322),(420,1108009767241400434),(432,14794739153262386675778),(434,8671014676764995264626),(439,132506923434129),(440,960738188240665845361017094161),(441,12027736546106405347334),(442,105563317993505),(443,8560329705973458714759),(449,16926990787607296603275286),(452,14295900304),(456,9076847545038497456278),(457,5030609577408278456367616650493984),(458,8191340775256961974386),(459,132506923270320),(460,53198639705774138227523718),(463,105563585888289),(466,132506923376816),(467,136355146047575),(470,85772107784223),(478,9150449851753615007760),(483,1121528813870317721),(485,12550750355),(486,4807480787639140784653320109416470),(488,217903744039531901117022855194),(490,986400482003247251),(491,7564011834922329391252),(501,12986944727088460570656),(503,12987052816778924777545),(507,16107307089),(510,279803768724115271212572344337),(511,118478862757740625932124176),(512,129205167063197),(514,9003069574842999734472),(515,65288156192370657376477319),(523,1085496717980950733),(524,2765589162746997141186881557770097843444834336),(525,12470512453668838203410),(527,118211795902578),(529,120410819158130),(531,117112149532786),(532,120410953375858),(534,571983612040409045366091284506),(535,120410684416114),(536,981902380739747955),(538,579423041849184339849221587059),(539,981901281160478835),(540,11843327642267988451354),(543,9150449853955188408377),(544,65289927079803932852248712),(545,16617236399593237087901235419493253126),(551,1085495068377948360),(552,75264524642103368145567896),(553,869281600038436897),(554,102815008637062),(561,14967038066),(562,119861331779735),(564,14564114486),(565,9187586561774542667927),(566,1292565532004139034),(567,102814874525843),(571,972895731106496662),(575,123314123386405015691821122),(581,117269494288334069109948482),(583,1121528813870227632),(585,117570471175457090184601610),(586,136903762043084),(595,136354006220952),(596,7626485626920758319577906935300162),(597,8043600154838469697559),(607,819734300642762767),(611,986376289995956359),(613,67103463626397585247453299),(621,1115169304938632429110081844723050369817632774),(623,8892317018168329642123),(627,968361341596344353),(639,136903694426226),(641,132505379938449),(642,9076798001594171072659),(643,129208120270962),(645,15436898419),(646,15705333875),(653,98531328466168114862940166),(654,4464575984432851640345),(655,1080949679992610849),(658,16107651130),(662,1058442680126816390),(664,609136323133260425802380664974),(666,3914940843157395123115444261830678),(667,13282196222757367775272),(673,8191322730618527293578),(674,579412155650027063224675123222),(677,132506923532405),(678,15705293015),(681,8191340743367433838739),(693,968361891486474385),(699,986406526094942232),(702,1121523865531023513),(703,36574175444400737622622240),(705,128653061644312),(707,15436283928),(708,611613412322217341253833859243),(709,8670992131822111735862),(713,15839232114),(717,13651113095329869389874),(719,135806129561714),(720,68312389427989571186147442),(721,2007154),(722,36574286124867380379582496),(723,8671010168767589179506),(724,1053962170041901149),(725,1108019663919792242),(726,1108019662846050418),(727,999886538786676871),(728,284755831075917288663582760974),(730,13872496542212319518776),(731,128655746646049),(732,129203757637771),(733,963870386419859479),(734,16712114290),(735,132506922918027),(736,136903291977842),(737,16712081624),(741,1121528814138777714),(743,136903627735224),(745,16577781874),(746,16577650802),(747,16577388658),(751,9150697576126098096243),(756,36574286156377732552253472),(759,1950155949793017888),(760,1121523315775332568),(764,2398324453952576544793),(766,1058473471284396146),(767,51687740717204678892404870),(775,14351864145614343323654),(776,986375739971551366),(777,14499438098204019736582),(778,1747451633954258978),(779,14942159955973048975366),(780,15089733908562725388294),(782,3449143),(783,3481969),(784,1670888794243072032),(785,3547451),(788,14362001441),(790,3481873),(791,3547409),(794,64985629571546872262434840),(796,3514649),(797,3547417),(798,188022327369750),(799,9187347830307059146785),(800,3416349),(801,1117025214511497392),(802,3547421),(803,3383583),(806,72846451038388647910129681),(807,3514655),(808,3547423),(809,1769969632091111458),(810,10604134430),(811,14499591248083033849922),(812,1085496718316494962),(813,14899667058),(814,3186983),(818,8670956103025092583478),(819,3186995),(820,131951999467550),(821,2892087),(823,1400651923061030938),(825,3547447),(826,990912328101421083),(827,3383611),(828,3416379),(831,13872496542762679066649),(832,65893947393870761792094364),(833,3579064710499651502097),(835,1116971880478400527),(839,3547457),(840,3187043),(841,716152614832693382),(842,1819515829223211086),(843,3187015),(844,14942313105852063088706),(845,1020135437826175646525613670425),(846,123324084731801905205657650),(848,12618009843415447429145),(849,106113610784913),(850,9003096604687772131504),(851,1121499123901980838),(852,3187027),(855,2810177),(857,284755528881373903497283764246),(858,3514711),(860,3579060201952221806617),(861,3383643),(862,1292583126337929242),(863,284755528881373903497284149274),(864,3514715),(866,136903963148402),(871,14315123807345938333762),(872,11806208973589243494429),(874,69821775621406602988560522),(878,9150287688076464742427),(881,27808651527870649867649038),(882,4464634531228745654297),(883,29319808829440772280672285),(885,195611150781955346336275677201),(886,55616491349509745386061958),(887,3416435),(891,15772115120),(893,106691946773530774965018679),(894,1099002568859426930),(896,36574286124867380446691360),(897,3383667),(900,1108009767442727026),(902,100615985488010),(903,8191070527389791625366),(912,66496823744058005826723980),(918,122610244919483),(933,842266599142613106),(934,136349643120727),(949,14429937823),(959,134156593750204),(960,842271545871089778),(963,1933405),(969,134155117068476),(972,986406529451376754),(975,8228112634874803667008),(981,132506923434160),(988,106690950599804599530684447),(993,539806541522675632447970295863),(997,15436562490),(1000,105563317084184),(1004,1121502420826005649),(1008,842273746773524594),(1011,15791448857819310727199),(1020,1058473471284658290),(1022,529893348768457662137108791310),(1029,240186967199484584104573526038),(1031,931005870987166365753912754266),(1033,1292580927314640918),(1037,29319661214943689786515481),(1044,129757070663794),(1050,69823657419017042332819571),(1052,74357940935341041421811826),(1055,136903694671986),(1059,8892389109301163663475),(1062,1108009767711449202),(1064,124259512541298),(1066,74357276821012142955217010),(1067,1884273),(1069,2629919),(1070,2398346975798534291481),(1071,1116998272918749241),(1072,1117024659184681049),(1073,10551947470165694996502),(1075,8191340774705729871987),(1076,1292568830941724704),(1077,1072112597870639041122626953241),(1078,3449209),(1079,1017933924591100018),(1080,1098993770350174322),(1081,119311441690777),(1082,26599578134303431016497166),(1083,36574286124865180886564896),(1084,12986944725439260139551),(1085,2892063),(1086,136904768422002),(1087,136903292051570),(1088,16711925874),(1090,72539681625894416395108392),(1091,8681480432176133911903036615426074),(1092,990912328974811250),(1093,129205166981262),(1094,122607828672650),(1095,16711925975),(1096,8855419025868775497821),(1097,86441553801713007995387935),(1098,8855301932278463569979),(1099,14362820694),(1100,39881261968737745529168045335988387865),(1101,16108044518),(1102,27506087995559712257204238),(1103,105563720646689),(1105,135255098540146),(1106,11437526296992653131814),(1107,136355079839911),(1108,109962371203209),(1109,129758144102539),(1110,10551974489564368805902),(1111,2629947),(1113,132506923630800),(1114,986406527370879090),(1115,1933497),(1116,9187586566722344992951),(1117,1121526064285810802),(1118,132506923581642),(1119,240186966904300631986192728086),(1120,1121528813870227601),(1121,15503966423),(1122,8671010166015588909170),(1123,3514721),(1124,2892097),(1125,1445708812874547232),(1127,12802558334100885135386),(1128,2580767),(1129,29319845686888028321480733),(1131,127005875372202),(1132,7084369466306188484638),(1133,29319845722916825407553568),(1134,127005875388566),(1136,2629943),(1137,19647073926779507122053142),(1138,2810167),(1139,16106913871),(1140,3449175),(1141,299616249482075199291347124249),(1142,26599578080260235488083990),(1143,3383639),(1144,3088727),(1145,36572035410387666330664985),(1146,986406526230118514),(1147,74357608916463510541615218),(1148,11806208973589243486237),(1149,14832853192),(1150,1117010367546597430),(1152,1121530462063755417),(1153,16107421726),(1154,16107700288),(1155,999887088878043275),(1156,986376289995923603),(1157,8191196629828960985235),(1158,1085496716571312273),(1159,103366643826827),(1160,16644964472),(1161,1080993116071444619),(1162,102815814008966),(1163,999886538786652299),(1164,129758144315579),(1165,132504104698040),(1166,135255098351730),(1168,136904365760626),(1169,136903694680178),(1170,986406526632845459),(1171,3416411),(1172,515036254982446490892715040910),(1173,129207784259659),(1174,129208119910514),(1175,12765664863547799822362),(1176,136904768684146),(1177,100615582834826),(1178,26599578080260235488075790),(1179,26296202859679909463449626),(1180,136904970133618),(1181,127005875323022),(1182,15436333086),(1183,15704768542),(1184,8338910223695779127410),(1185,1058472919582457970),(1186,19647110820264355939139598),(1187,136904835317790),(1188,15436791894),(1189,981870487116439579),(1190,102816149545099),(1191,262466865186225991416331452422),(1192,1117025214578606256),(1193,1099002568859132018),(1194,8486340030308973068315),(1195,132505715417264),(1196,968361341596418201),(1197,8634076146023963771018),(1198,2332704912893443004169322554933270),(1200,124259780763762),(1201,12550873242),(1202,534850550383536969121187135622),(1203,135252615291046),(1204,1099007517198532722),(1205,8191075032088930558091),(1206,8855419042361449373723),(1207,129207784136843),(1208,16712040668),(1209,135797739929686),(1211,8080642278820318175346),(1212,103366643630194),(1213,1053944578527314058),(1214,1116976274834137143),(1216,1085497266260017296),(1217,74962403881174953736159346),(1218,792356587177400500631468638240),(1219,132506923581610),(1220,9529810983),(1221,129205167063182),(1222,118208171548817),(1223,4462429720892452689616495507144726),(1224,134156593750236),(1225,11843354666614263267366),(1226,5030619471559233034823523358998559),(1227,13651108582383788974135),(1228,1017936125695058034),(1229,1121528813870317752),(1232,14765490293),(1233,8191345281055680061587),(1234,1933532),(1236,1053944578527420558),(1237,11585073225236054728730),(1238,1085497268072218825),(1240,1693488158186602552),(1241,11812429963),(1242,9113412235774139252814),(1243,1693481561116835896),(1244,134155184119995),(1245,1396207697464320022),(1246,1116998272919207993),(1247,122609640906866),(1248,9076798001593969860743),(1249,66800678634040638034854036),(1250,9150670557827942711496),(1251,13872496542762007986201),(1252,132506923311280),(1253,842273745968218226),(1254,12953452704),(1255,1103501769634365555),(1256,8670956105778502656114),(1257,10551893412126692392977),(1258,132506923507916),(1259,1950091627960090650),(1260,127005942538416),(1262,12987016787981636993041),(1263,1058467972921270426),(1264,75263048690874751508447377),(1265,73753330438070338275729522),(1266,1400655221998616608),(1267,132506990379184),(1268,3579078226246335963158),(1269,999919527894032538),(1270,10551929440923711389721),(1271,1040449723772100761),(1272,8892375590254467743915),(1275,2028466290842674116885172300431366),(1276,1108012515953549478),(1277,1292566082363932698),(1278,8634076146574324023500),(1279,16926990841650492131688462),(1280,37055922174764479404074164320406339614),(1281,8670992143371883397274),(1282,1121528813870252208),(1283,29319698144468883111936022),(1284,869298094524833945),(1285,1121530463204991160),(1286,132505111232617),(1287,284752808613717738307371589654),(1288,74357608866926666775715954),(1289,29319698112917294823981078),(1290,29319698112917294823981070),(1291,14765531250),(1292,10551803340134145040406),(1294,7933050323380293140618),(1295,29319845736440270149648410),(1296,35063091961364546388115530),(1297,596758433233301074223644999712),(1298,129207784661197),(1299,999886538719543441),(1300,14765236338),(1301,986376289995956366),(1303,8117283551094550700171),(1305,102815746965565),(1306,16926990841650492131721238),(1307,106115221414045),(1308,26599578080272879938953242),(1309,1761394),(1310,156547503123621811077211596800599508926496),(1311,12987052816778052313120),(1312,106115221397657),(1313,132504104698009),(1314,9076798002144061571207),(1317,66496823744058005491163275),(1318,1562802403186180128),(1319,10551929453568162258970),(1320,35365286531782856464203842),(1321,4503237210804313755287719671758870),(1322,1108001519159402643),(1323,8539466439748039542110470267093014),(1324,74357276816523389754818674),(1325,284752808613717738307371589657),(1326,9076856557181527548018),(1328,71032915280008501645238386),(1329,1121530463808970968),(1330,19647221500728248306376718),(1331,8523395679382683443335),(1332,12765561280205473407007),(1334,113643491624268673533354039),(1335,11437373169657520209951),(1336,73752592536779443454320793),(1337,127008291151986),(1338,8670811972445465002098),(1339,9150566931048664883227),(1340,710635919714376543991970873366),(1341,999899733798363233),(1342,999887088878010507),(1343,10551893412126692425745),(1344,1085497268072161425),(1345,9076622334267044814962),(1346,1004403332486447218),(1347,616568497505077240885111349426),(1348,134705141178534),(1350,8855301948774091194429),(1352,118209782145162),(1353,284744042757759830836367278102),(1354,136905305702588),(1355,96768433021074),(1356,1085496717980942540),(1357,15503966391),(1358,8191322730618527293575),(1359,710650428004830577800832614425),(1360,16175161564),(1361,1080981568514433113),(1362,1085496717980967130),(1363,1121496923670569107),(1364,16712024297),(1365,14832697501),(1366,1121531561508348056),(1367,11806974655895244832800),(1369,106114684551325),(1370,8523382168580378509459),(1372,1085494518957662409),(1373,7084369463005371957271),(1374,8670960620924479029388),(1376,10551803340134145040398),(1377,132506990485703),(1378,596758126906533873263992627226),(1379,1058472368484376715),(1381,8191075032089131925643),(1382,9076843046386672410790),(1383,864778000343506977),(1384,136905708339389),(1385,1062978719373934731),(1386,299610809352780439751368302624),(1387,8670969634721742708875),(1388,1819510327235371014),(1389,438260093752707001742983929873),(1390,1108012517094400166),(1391,1103503417291456666),(1392,127005405356167),(1393,96723215973969593341706272),(1394,8523395679932774531207),(1395,12550750362),(1396,74357830295411194901184713),(1398,132506923507913),(1399,11843327641718031310870),(1400,103366643654795),(1401,1855518784363036704),(1402,74357129089431368774181011),(1403,74357572022975363122511987),(1404,29319808829438023770046493),(1406,129205166923933),(1407,16711999710),(1408,121510733349021),(1409,1085473625417654417),(1410,134156593627341),(1411,135252212498582),(1412,127005875232903),(1414,8523359632990055522419),(1416,136903761952921),(1418,549711572035007005252333518987),(1419,16376365243),(1420,16711909563),(1421,981886983951990811),(1422,3579060207452397232153),(1424,103366643867802),(1425,1004388484850630684),(1426,1117012560395837527),(1428,1067475172176052429),(1429,1932097572362125344),(1431,1121530462130856089),(1433,963873136808820790),(1434,8191340768109532520602),(1436,105563720106017),(1437,64383048328715367900954771),(1438,1035948325248360595),(1439,136128400686889749762659555718424179056646),(1440,136905372819660),(1441,93696068076206599713513494),(1442,10551929453568162258958),(1443,8892330530616881914001),(1444,15939103901042480971832),(1446,968376734893449369),(1449,792356585627846976845457915936),(1451,12953321625),(1452,12987052816778589241376),(1453,986375740105891990),(1454,1670883296013762582),(1455,16175030477),(1456,12618090910408166268950),(1457,12618090910408166268998),(1458,127008761372807),(1459,8191178615430451511443),(1460,8191223650876633850006),(1461,136905708208312),(1462,16711909564),(1463,1116998271308333089),(1464,12953264161),(1465,16926990841650492131713038),(1466,981870487116668955),(1467,53339695282435397733331475673884581920),(1468,105563586428961),(1470,9187564037178396377293),(1471,16711925943),(1472,8191178615430451503246),(1473,136355549880537),(1475,116009685147786),(1476,15772115098),(1477,15704965174),(1479,15705047104),(1480,1116992773347090489),(1481,129205167079578),(1484,106114013339790),(1485,1080950778497736734),(1486,87421711769734),(1487,16174817440),(1488,4888511378152899033249193016942618),(1489,123615100291544634567647238),(1490,8523382168583801094294),(1491,9150693078025170075783),(1493,27506309415048039130251290),(1495,12214657078),(1497,36574249186331140179812377),(1498,15436529718),(1499,16107618358),(1500,1121528813870047398),(1501,129205234262170),(1502,8892380109250009637006),(1503,981904030141407378),(1505,132504104689817),(1506,8892393620048891740359),(1507,12654903332112488210463),(1508,1121523313090437255),(1509,1966187),(1510,132502292406414),(1511,842260551895695494),(1512,102815008776326),(1513,1058470171877130378),(1515,193138594659002634868287946758),(1519,103366643761299),(1520,3579078221848289452046),(1521,711654512695975969),(1522,999919527893991578),(1523,4990044759108075033841701747089430),(1524,130307899768862),(1527,19647258443765338347929626),(1528,98416425255046),(1533,12550619275),(1534,127005942538390),(1536,8043645190835213647905),(1537,11806208973588706598929),(1538,120407194820742),(1539,968376734960574611),(1540,6272586602631016144947),(1543,986376289995858059),(1544,1098998170074448028),(1545,111829918476942290041921591),(1546,11437499272096421175334),(1547,1802419),(1548,999919527356768410),(1549,12953297049),(1550,963870386017198219),(1551,9076626847212990881930),(1554,132502963167313),(1555,12617969311018801094687),(1556,118209782366343),(1557,837756402579128347),(1558,8855274911783164182555),(1559,26296202859679909463449614),(1561,999887088878010503),(1562,999887088878035079),(1565,15839232093),(1566,103366643810474),(1567,1107986125593714823),(1568,10671505551),(1570,8191340768108727459987),(1571,9076838540038198575238),(1573,12550873258),(1575,70125925533155687133732935),(1576,995415378779332754),(1577,131947905556497),(1578,716157561896435770),(1579,9150589446846235230297),(1581,132506923630768),(1582,968361891486474387),(1583,11140472847),(1585,135252212392071),(1586,12986944725439192760337),(1588,53198639723788536736989320),(1589,134156526633148),(1593,1058470171877269642),(1595,129207784521915),(1598,859166961513258265664530341919),(1599,131951059804241),(1601,9799082127),(1602,11812397191),(1603,75264709168094750700929176),(1604,999887088878067851),(1605,16644882552),(1606,8670969634721742692491),(1607,12987016787981905813536),(1608,128655344140454),(1609,65289410557456870878118033),(1610,132506923171901),(1611,1121528814205984944),(1612,1121525515402305689),(1613,131956831862838),(1614,127005875183766),(1616,136353804386393),(1617,963853889651286094),(1619,1053959970750283865),(1622,34760233285634986286137366),(1623,128658296356943),(1624,103366643630227),(1625,103366643671187),(1626,86441553675610017862246425),(1628,132505916735676),(1630,119311374590104),(1631,837756402579759239),(1632,12953518240),(1633,999919524135018579),(1634,15503909023),(1635,702640713217220636),(1639,113947088066166841755746318),(1640,9150670557824788332711),(1642,8191178615430451536019),(1645,127006009647254),(1646,9150693078025170075814),(1650,8191178615430451511449),(1651,9076626847212521013386),(1652,136904164704409),(1654,136905708339416),(1655,136904768413846),(1658,129205234262192),(1659,9076838516395477295242),(1663,1067432284041068560),(1664,74357129256082150528745622),(1666,12654858277971051143182),(1667,96722957958256535798218784),(1668,132506923171921),(1669,127005942538418),(1672,986391134543888539),(1673,11437499272096421175318),(1674,12550815898),(1676,10201473048),(1677,1040455773703241863),(1679,122601586999374),(1680,1107986675685179539),(1681,981870484633411611),(1683,16712081601),(1684,26297162157928485549760526),(1685,15704997946),(1687,1917158),(1688,1035933478015475745),(1690,11811512359),(1692,702645114417979425),(1694,106394364249422160665968672),(1695,8043618172539943247899),(1696,65893393987035604224016527),(1697,7896044219949998620695),(1698,86443509197128211359801366),(1699,12987052816778924785689),(1700,16617317571321613030285861654378921990),(1701,12618117935304398225478),(1702,1053921484755968033),(1703,94911671576630870917136428),(1704,118207768879242),(1705,16175161437),(1706,1004405533522993302),(1707,106115489857681),(1708,132502560956561),(1709,299616551934913580619228512281),(1710,596758430023418982762189094944),(1712,11806461196059701379097),(1714,206716307021912),(1715,129207784661131),(1716,710606902247952746125117874198),(1717,12550643859),(1719,11437526291493953937430),(1720,999887088878043281),(1721,1751956332824813574),(1723,129207784308875),(1724,999886538987937931),(1726,1121530463808970936),(1728,8043744286519219970071),(1729,716158662683549838),(1731,75264709069012260095205526),(1732,3579082724898160984081),(1733,8043618185727237677083),(1734,66498483964537087903039633),(1736,990879889489084569),(1737,120407060603014),(1739,15705227350),(1741,106114684543133),(1742,102814874558598),(1743,16107880534),(1744,1085464276884332678),(1745,12987593324600847106080),(1746,6973621448971180490896),(1748,122601586933790),(1750,12765583798204147130397),(1752,702640713217089569),(1754,103916398821404),(1755,1116992768381034553),(1756,75263491412736369298186390),(1757,846816881224440323224990384150),(1758,111829881506892948957519927),(1759,69823805015469484915482758),(1761,1884256),(1764,999919527893639322),(1765,131954280882240),(1766,1085496166009733226),(1767,1053948423730757738),(1768,10551974491763392094230),(1772,106115422748825),(1773,972865490711134344),(1774,75264709168090900665401496),(1775,8855301930079440609313),(1776,120958897053866),(1778,6899802946929463337105),(1779,711654513232846881),(1780,2398324455051618361358),(1781,1116976276981882958),(1782,9150566947541339070491),(1783,9150422813660022513722),(1784,106394622395774242019573792),(1785,16711876791),(1787,708157923351723369901733822496),(1788,8043600137796039745593),(1789,86871620321313),(1790,1035911484024758359),(1791,8855139800492855271457),(1792,1085473625686122641),(1793,284753715345052498618726211606),(1794,16107913306),(1795,8855401009271242760281),(1797,8191178615430451437703),(1798,986388934446801043),(1801,132505849626812),(1803,8707655923193254387742),(1804,5801338663746843266007961497813024),(1805,8191070527389254688902),(1806,8855148809891132743705),(1807,188030850195478),(1809,1966176),(1810,127008761233591),(1811,1117024664487215287),(1812,1966310),(1814,58035339135439730027274273),(1816,6369414459848823588067810228781066),(1817,11584825526706189361181),(1818,16108011616),(1819,106115490054289),(1820,1117024663345430617),(1821,1117010367815032890),(1823,12987052816778924843040),(1824,12987016787981636984849),(1825,15237447501882203758617),(1826,105563720712225),(1827,136354877866097),(1828,129204428611723),(1829,864778000075071521),(1831,8191178614880561422481),(1832,284755528844466903997535723542),(1833,118208171532426),(1834,1004420377198420115),(1836,8855121781696299016225),(1837,4503214924862473048370571058618457),(1838,9187564043226314383574),(1840,71032730830567869609361547),(1841,56825306493165181198278796),(1842,8486367051903113371681),(1843,34758831188952601950634006),(1844,284752505349182113926925770781),(1845,1117014218320576540),(1846,1966314),(1847,8191178614880561479833),(1848,15704342631),(1849,1400667868462891030),(1850,96723068665775011412770848),(1853,16175120604),(1854,27808651527885493341773846),(1856,981890282486972449),(1857,105562780581921),(1859,15705260122),(1860,1053947876525031457),(1861,15827824379233628250182),(1862,1053947876122378273),(1864,4990044759108075033841701679734806),(1865,1117025214175879373),(1866,66499000725603519577538694),(1868,1802425),(1870,136905037177048),(1871,1080983763846643793),(1872,132501755330590),(1873,105563720744993),(1874,1917024),(1875,8855274888140710928435),(1876,9187586568370672705720),(1877,9187564043226314358984),(1878,136905372786904),(1880,96721149956649937485103136),(1882,9187586568370605482154),(1884,1116998272918601785),(1885,12618117929806504124441),(1886,9150666051479267958950),(1889,5801155429879026014521381324292113),(1890,10551947467966604615705),(1891,132506923311291),(1892,8892393622248183169194),(1894,129207314784443),(1895,12765583798203610259485),(1896,15839223978),(1897,132506923581627),(1898,1058472368820109488),(1900,539806538902967725016008245270),(1902,126456051654710),(1904,12986944724889504055321),(1906,284755528844462396549617623062),(1908,1080981568514555993),(1910,12618009843414642122777),(1911,122058005798966),(1912,67102319806644185816260750),(1913,9150638961153368858711),(1914,13651613032275862511698),(1915,995415927058317345),(1916,67103463608377689448333345),(1917,8080394567646136377478),(1918,29319845736435318991872029),(1919,8043618172539877081231),(1923,66498004475292510776819745),(1924,9150449851754554531870),(1925,3579078221298600763421),(1926,9150666030035837517881),(1927,136355548954703),(1928,8855148803290908991518),(1929,8191178614880561406087),(1930,65287861012938631364616327),(1931,9150296712868308394014),(1932,711654513232322590),(1934,128653330079772),(1937,864776895597092923),(1939,1020135437826175645975857856537),(1941,8043645190834743615543),(1942,1022573837773095336522956595222),(1943,475425195966071847431755145230),(1946,132506923524313),(1948,8855301933380123099169),(1949,1085496718383448252),(1951,1080950779504238625),(1952,74051171000361621890990112),(1953,1040455773099319455),(1955,65893320078456071998611591),(1957,15704121379),(1961,16712081497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456618 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x295c3508d19033d 0xa3436386cb11de 0xfdc2928bb709fa 0x182c67685390a42) (w 0x1bec27e430f86ea 0x325c1fb8525176e 0x95c01485510a02 0xc3c02e826b04de)) (q (w 0xa600c83750822 0x344c187c66b09f9 0x1f1439180fb07ea 0x1eb46d487411e56) (w 0x13bc0d982b30052 0x13c400c802306ea 0x2a8a014c207054e 0xcfc1cb42b382c2))) (q (q (w 0x1d242b9874706ab 0x341c3da439d8ade 0x104477286a11576 0x23bc369868f0ae6) (w 0xea61fa84fd0d8e 0x1eb440780fb1e59 0x21b436389bd0032 0xea40cf43b98d96)) (q (w 0xfd427e83b91dca 0xea600c856f137a 0x1acc1dcc4d1131d 0x1c5c38d841101f6) (w 0xe741d487230e5e 0x6a1d4c9bd0032 0x1f0420880fb0772 0x1cf43d48393101a)))) (q (q (q (w 0x1ffc3c887eb0fae 0xacc01489bd0752 0xdd4277860b0a2a 0x13c400c815f0046) (w 0x91200dc207054e 0x85c35b82670ce6 0x643d787dd05ce 0x15bc77440298e86)) (q (w 0x2004014816102bf 0x8c277860b0036 0x6e27882a7040e 0x5861f48a0507ed) (w 0x3a1c6898aaf0f89 0x3ec7728dbb1e56 0x23bc36986730d1e 0x15a122c4fd0d8e))) (q (q (w 0x1d0439b8451073a 0x91409c83090e7a 0x145400c84690052 0x11f4103837509de) (w 0x13c400d84a702c2 0xe24050401b8046 0x6a02bc957140a 0x3ab40af401b854e)) (q (w 0x13c423e8ca1038a 0x13c46cf40a18046 0x2ff417183468273 0x3bc0cf815f8d1e) (w 0x1f9427e8ee50da6 0x58641988270e92 0x1b4c077815f0f51 0x1cf427e8ee5048a))))) (q (q (q (q (w 0x15bc3ff88010fae 0x13bc1fb813902c2 0x81c011837509e2 0x4e6050801b04e6) (w 0x2a243bf8b0915ed 0x13c4305822f12ce 0x1a84357834682bf 0x10440af87a905ce)) (q (w 0x1ffc40087d70e7a 0x81c011837509de 0x57e00d813904e6 0xfd41ee8b630e45) (w 0x1a3447788c709fa 0x35f20b0c3470d0a 0x58417189bd0b8a 0x2aec1fa8ee4848b))) (q (q (w 0x9143ed87390e36 0x307a014c3750052 0x182c11784f1161a 0x259c544877e848b) (w 0xb8c0b08ea504cf 0xa40f1822f048a 0x13bc278860b02be 0x9cc103802306ea)) (q (w 0x6e00d81390142 0x259c46e890f0e19 0x6444b822f0526 0x6e30584f10036) (w 0x2a014c0bb0015 0xa42868a95174e 0x182c0bd83351966 0x4ca050c01b0506)))) (q (q (q (w 0x13bc0d981d9040a 0x7ec099413989e2 0x27e401b81a48267 0x2e9c2a889a51556) (w 0x39b40058231008a 0x5940b380890c16 0x8c00d82830266 0x145427784f1040e)) (q (w 0x154402240378366 0x2b74555415f8016 0x180c0af8bd304c6 0xdc54a85c516da) (w 0x4cc19f816702ca 0x6cc0508139039a 0x8c10384ef0a2a 0xa0c044860b09e2))) (q (q (w 0x253422a40378036 0x13c427781b30266 0x8145ce81cc8143 0x13e410b41398112) (w 0x1f120afc6b5118e 0x34242d441618572 0x231c0af821709fa 0x58460a86710d6a)) (q (w 0x7ec00c8ca1137a 0x3a642278cec834b 0x1fc30584510a72 0x6945008160842f) (w 0x6427781b31942 0x7ec044826f0452 0xdc57081390142 0x81c27880230036)))))) (q (q (q (q (q (w 0xb0400541618a2a 0x253463481c1034b 0x1fc01e821702c2 0xdc57081390142) (w 0x13c401182070a2a 0x22a201bc01b0112 0xe64634807106c6 0x14c201ecae104de)) (q (w 0x98c12880718a1a 0xf4141813315ce 0x81c27785150366 0x70c00d80890c16) (w 0x13c401b8c1d038e 0x2bf403840a18046 0x1c6305801b0112 0x11a41468cad012d))) (q (q (w 0x13f204bc01908fa 0x32b44638c011d3e 0x344c14686711db2 0x6465089bd176e) (w 0x25c74e81338a4a 0x14940d985010aa2 0x2db209cc4f109de 0x85e19f81619556)) (q (w 0x95c09c8ebd15ba 0x3bc103827100e2 0x2840118037183a 0xa0c044860b09e2) (w 0x25c67640718036 0x2aac5e9853d0a02 0xcfc2e28605152a 0xa0c60e80ef0c16)))) (q (q (q (w 0x14045e9409784c6 0x149404b81331cda 0xa0c038826315ce 0x6c10384ef0366) (w 0xdc60e81c701de 0x1c6050802309e2 0xcfc0d685fb0579 0x71c07781390aae)) (q (w 0x1b41d980cd0186 0x11bc12b84ef0732 0x70c570812d0142 0x6c044807104da) (w 0xc142788037183a 0x2aa04bc2070046 0x2ae137826d00fe 0x11ac19f853d02c1))) (q (q (w 0x95c0558139012e 0x4b41cc806d08de 0x2840388ae104da 0xdc07781c3183a) (w 0x13c410384ef0112 0xde00d80230c16 0xbe467380050509 0x9c4278860b154e)) (q (w 0x6c0448037045e 0x14341298cf680e3 0x2f3413880711c4e 0x6c305822f0112) (w 0x1c654d801b806e 0x3bc204bc01b0c19 0xcd40bb8bdf04d2 0x6c118817b0016))))) (q (q (q (q (w 0x2c12883ca8143 0x1160bd8251008a 0x2ae0bd808d08a9 0x2e2061c2e90685) (w 0xabc0d28603005a 0x143400d81d7063a 0x32e42c28376805b 0x1aec25984d10c0e)) (q (w 0xd1c74386850822 0x5fc5e78b8f05d2 0x143400f802d0292 0x5ec19a8e6d04e6) (w 0x3d402280ab04de 0xb603880190142 0x5a45e7811103f5 0x6c0ec81d303aa))) (q (q (w 0xb40c3407182f6 0x173402280ab00e2 0xf2016c097003e 0x2245708e49173a) (w 0x120c2bf403d84fe 0xcbc1a8404585d2 0x117447885ec80e3 0x218c0ae86bc812f)) (q (w 0x16403181aa8143 0x2e60b98c188157 0x1f92099c20f1495 0x15b4411413983da) (w 0x2f1c22e4161904e 0x5fe4ca877282e7 0x6963d680a10f45 0x2ae0ec80ab1d45)))) (q (q (q (w 0x1920e1c2031911 0x844559405f80be 0x17b2103c28100cb 0x1b2c4368187074e) (w 0xa1607d8d6e848b 0x4da153c5b30b59 0xace1e18135167e 0x7a15cc5730fd5)) (q (w 0x120c3f842bd9186 0x1f5460d873a8583 0x1fba182c1ed03ce 0x164c26884e51442) (w 0x1dfc2b085b30c0e 0xc261ad835d06b2 0xcbe580816f0359 0xcfc15c83090fe9))) (q (q (w 0x28644c587be8613 0x1adc38e86510506 0x34a431e807300f2 0xe261ad8357020e) (w 0x1fb42768f0b0fdd 0xc243ac81e10712 0x1fc43f582b90fea 0xe243f683099186)) (q (w 0xae43fa875903c2 0x9cc64a43898fe2 0xe4e17483470186 0xc8c555854b0bd1) (w 0x16341cb83a50a66 0xd744cb439d8ac2 0x19643df83a986b6 0x262c3df88930fde))))))) (q (q (q (q (q (q (w 0x1944377871d0506 0x1adc358807300f2 0x1fb4083863d1a52 0x1fc41c483050612) (w 0xae43fa835b06ae 0x266419843058fd6 0x28ec15c87f50a0e 0xc1466287748613)) (q (w 0xece2688a288713 0x55449387590962 0x120c22d8bab0d62 0xd641ab814f0ff6) (w 0x13bc3f887ef06b6 0x1efc1c487ed0662 0xae43fa85070612 0x1fea0a7c3050eea))) (q (q (w 0x1cec3f88483078e 0x116c31e847d01f6 0x1bcc35a835b06ae 0x1fb2184c14f0752) (w 0xc143ba8309198a 0x1d640fc87f08613 0x1fbc34788670726 0xd5c22d82cd0d6e)) (q (w 0x2bfc3fd835b06b2 0x230c00f87d50fda 0xc143ba814f0036 0xae43fa83090f7e) (w 0x1bfc4d842cd89a2 0x116c16688ef1322 0x7c3ea82e90582 0x2bfc3fd835b06ae)))) (q (q (q (w 0x53c00d88c30fda 0xc243df83050eea 0x1f520a7c2b90fea 0x16441398281068e) (w 0x13f42f683e90a66 0x23bc34786c70dfe 0xd5c241845b0d6e 0x15d43f942c186b6)) (q (w 0xc162ba87ea859b 0x53e0a783098fe6 0x352a1acc5710fe9 0x24721c4c35b06ae) (w 0x1faa1d4c5070ba6 0x53c1dcc7f70ade 0x1fcc4a187f4829f 0x18e03185750ae6))) (q (q (w 0x1e641d885730fe9 0x18e3f588b500c6 0x175c50883af13a9 0x22240a787a70772) (w 0x299c2848850878b 0x118c214814f0f4e 0xf245e243c7878a 0x2cf41da847b1652)) (q (w 0xf1c005812110de 0x1e9c2eb8889078a 0x10a423183b9029e 0x138c0c243c580c6) (w 0x4a447a87e11a02 0x1e9c2eb800b1382 0x18c2148463029e 0x13846804063878a))))) (q (q (q (q (w 0x175c1e280630242 0x10a4231814f0f4e 0x3014533830880c7 0x10a4031812711ea) (w 0x18e0a787a708c6 0x53c3d384ef0cb5 0x6162778ad68253 0xb342eb85071171)) (q (w 0xee40a787a70fd6 0xb3415c87f4859b 0xb8c10d8308859b 0x1fb40f683b90582) (w 0x1fc4094877500c6 0x53c3d382f50faa 0x18c16687fa80c7 0x53c54d87a680c7))) (q (q (w 0x15cc49687f48253 0xb063f5814f0f4e 0x11f42428b2f0e75 0x20e2166c14f0f4e) (w 0x134427b43c5909a 0xd661ac87f2878f 0xa5c19f826109d5 0x15842d186010c06)) (q (w 0xb0403185d706b2 0x2be2130c14f0f4e 0x1d643df82cd03f2 0xf3c555833501b2) (w 0x1f541ad8b050c06 0xb0403187ef05ea 0x53c3d387f10fda 0x168c130856706c6)))) (q (q (q (w 0x18c231865a80c7 0x18e1dc814f0f4e 0x1fcc031801b0251 0xbec5fe40d9860a) (w 0x12143fd873b0253 0x387c22d838901de 0x1e9c1ad83570fda 0xc9c7194261829e)) (q (w 0xebc50e84c88583 0xa0c4e9871c859b 0x7b45fe89d901de 0xbd43ea80d90eea) (w 0xc243f8814f0f4e 0x1fac2b787f70552 0xa242ce86f50ca2 0x18e031835b06ba))) (q (q (w 0x19441a38c5f0375 0x1cc4a243058d1e 0x94c02e893b04e6 0x98461481210016) (w 0x3bc17183050d6e 0x7b403188dd1a16 0xbd43ea80d90eea 0x53c3d3822f0fe2)) (q (w 0x17615c87f50612 0x1ed2031c01f0fb9 0x15cc3db87b30cb2 0xbd43d4856f0aea) (w 0x1ec0ad81b881b3 0x53e1998cb08243 0x386a130c33312f1 0x163a15cce4f1e26)))))) (q (q (q (q (q (w 0x118c27943098a06 0xd6643481b886af 0x28ca1adc2cb0f9d 0xb6c16f834505a2) (w 0xd6432382e30d0a 0x9ac03982730372 0x8bc0f182511116 0xcd41cb42d18bb6)) (q (w 0xd7612185ec85bf 0x2e1c50e853b0a5d 0x1764522837915ca 0xe2620e836886c7) (w 0x3c321dcc4c11349 0x108459d43c995fe 0xfce4fd81b68797 0x14fc5df842706d1))) (q (q (w 0xac456889bf0bea 0x2a20ec60b0b7a 0x94404681c90e96 0x182c1e244279316) (w 0x8041fe43c588c6 0x13542698a5087fb 0x118c4cc445580ba 0x11ae0f886d088c7)) (q (w 0x2112237c8911065 0x11ee404801b0aea 0x53e18f814f1229 0x254a243c20b16ad) (w 0x2a82251c5070b46 0x33a442444a7954a 0x11f42ba801b0e8a 0x13c400c84850906)))) (q (q (q (w 0x138e2d1896889c3 0x16ac41c802f06c9 0x182c28385a70b46 0x21240c384f109de) (w 0x138427880190906 0x2aa4498402f8aea 0x14c6270802f08fa 0x14c449c84ff0e89)) (q (w 0x12142708575005e 0xbe278801908fa 0x138675289391b85 0x10ca298c5071b85) (w 0x9b4004858506ca 0xd9627884ef17a6 0x13bc2b784a71c71 0x14c42788019074e))) (q (q (w 0x6401784e1074e 0x6c6e144e189e2 0xbe01784e10a7b 0x20042418ce91019) (w 0x6423e802f038a 0x37f440a402f89e2 0xb8c02b85f689c3 0x14e47978eb104e6)) (q (w 0x15bc6e188331a4e 0x1a1403c84ed0c16 0x1f1c0a58a7f0c8e 0x1c94277877d0ec2) (w 0x141c4b040579002 0x41c48d8a790a7f 0x225c4ec87af16a6 0x1df43b087c70296))))) (q (q (q (q (w 0x20cc323868509de 0x13b46e188010ade 0xbf475845499d4a 0xa04797454b85c6) (w 0x20cc2a5854904e6 0x191c34280790ade 0x1d843e3814b14fe 0x15c40084ef0efa)) (q (w 0x15e27781dd0e4a 0x21244aa84831429 0x1a0c39545498aea 0x38e22a5c56f185a) (w 0x240c2a585518ade 0x78c79183708a97 0x1a3c30787a905ea 0x1dc03a810701fe))) (q (q (w 0x277450a8a130da6 0x1c7c40688090906 0x200c3c887c11856 0x225c4818e290a96) (w 0x15c27781dd09da 0xe9a2a5c05d07ee 0x1a0c2b6c4d11542 0x1db4397814b1b12)) (q (w 0x13b444b87d30f12 0x15c62a5805709de 0x9cc1408c030ee5 0x15845af89808b1b) (w 0x1c543c1858f8b1a 0x1a3c2a587710e9e 0x13bc0ee84fd0da6 0x15c27688970906)))) (q (q (q (w 0x165e64e87528b27 0x165c5608c9d0f45 0x1e44e9854901de 0x1526276889709de) (w 0x78c07783270859 0x1c5c6e8814b0b2f 0x152438c87130e4e 0x15cc2ba85930f72)) (q (w 0x77427e86d30ca2 0x15c402b848309de 0x1c5a2a4c4ed112e 0x1c9c51c88ed0b2e) (w 0x1c540a5857507ba 0x164e66383f50e32 0x225c2b884830a92 0x15c27781dd09da))) (q (q (w 0x2b0426d8e3e8a93 0x3c8c443864f118e 0x3fc3d482f50fae 0x182c0778107020a) (w 0x1e4440184ed112e 0x1d6c3e084ad1b52 0x136e02e84ef1856 0x18142ca83230619)) (q (w 0x91c00085b30836 0x1a7c73d851506e6 0xd8432b86df0d56 0x38fc26884d90d32) (w 0x21b447486c708ba 0x192432586470cf2 0xfec26d81b711da 0x152c2bc81dd07f2)))))))) (q (q (q (q (q (q (q (w 0x1f042568da91006 0x1c7c2778c2b0eb6 0x15c2a4880d0906 0x602e84ed112e) (w 0xbd43eb8f23110d 0x231c07781070f52 0x120c00084fd1426 0x36a43e08c2b101a)) (q (w 0x225c256860b0a92 0x15c27781dd09da 0xa2416087d68003 0x3bc3d482dd05ea) (w 0x19443118dd1149e 0x136e7a984fc86e7 0x13442e18b7d1621 0x136c1f48f5309f2))) (q (q (w 0x152623e85f089b7 0xfdc40484fd10ae 0x30ac1b986d309b6 0x12b46d487c10eb6) (w 0x13bc0ee84ed112e 0x13f21b9c00100ae 0x225c674847d0b26 0x15c27781dd09da)) (q (w 0xb0226dc3730002 0xbd416e871b0512 0x2b0452780ef097e 0x1c54389814b1ba2) (w 0x4a44aa45718e32 0x2b042ba80ef0f46 0x1e453f89d3168a 0x251c2c68c5a8b27)))) (q (q (q (w 0x1dc42778903127e 0x15c434783730b26 0x136c36986510c46 0x225c0ee80570002) (w 0x1d4a2c6c4ef09da 0x15d44aa80ef0252 0x1e453f89d3168a 0x188c2b8858d1646)) (q (w 0xdcc26d86d30ca2 0x225c25680570002 0x627781dd09da 0x350a02bcec31645) (w 0x4a603c89d31582 0x3c4413982e308a1 0x240a1b9cc030da2 0x38641b987731a4e))) (q (q (w 0x13f4369868f0aea 0x1dc439983f5090a 0x37dc02b81290efa 0x7742768897095a) (w 0x3b821b9c4ef0002 0x1df46d4873307ea 0x15bc6938832890b 0xb8c228883289b7)) (q (w 0x3cbc758827304fa 0x3b8441784db0fba 0x114644b80790aea 0x9d413c80dd0331) (w 0x19041938c03012a 0x17432386850c92 0x25426d87dc812b 0x1e5c41687c70296))))) (q (q (q (q (w 0x11441fa83f107da 0x37632386c70d0a 0x11f42708ead1c0d 0xfd427e85750ade) (w 0x1b1c24280dd0e86 0x77400083730c8e 0x12b427784ed112e 0x25469387d681bb)) (q (w 0x3b8463f83f907f6 0x200c3c887c11856 0x225c06e88010e7a 0x427781dd09da) (w 0x3761b986470d8e 0x1d846638ee10e61 0xdcc32386c701ba 0x13bc0ee84ed112e))) (q (q (w 0xbbc75840dd8002 0xa9c4e341998fba 0x23cc1758289051a 0x10240cc82f50f5e) (w 0x191c43a8ccf0d0a 0x351441b80790296 0x3b8440087c70ec2 0x3e406e8ca10c16)) (q (w 0x13bc0ee8001090a 0x6662768897095a 0x52c13ac3dd11d9 0x3e440087c70ec2) (w 0x7428d42a7912e 0x2a8414282eb1692 0x187434b82f50f52 0x194447686cf0fae)))) (q (q (q (w 0x134426c80950c96 0x1f046158df7101a 0xfe41fd88030f22 0xa9c1fa8df1198e) (w 0x121407c819907ee 0x13bc0ee8897095a 0x13b400080dd1942 0x163c49f409580ba)) (q (w 0x1dc4277890309de 0x19446fb80570252 0x225c25686d30d1e 0x13b400084ef03ba) (w 0x1d0c632873c80af 0x3746508057012a 0x427781dd09da 0x284c13a889680af))) (q (q (w 0x1c54389814b01f2 0x1c7c0e587110e32 0x77400080570e4a 0x15e276889709de) (w 0x3bb204acad116d9 0x37632588e907ba 0x4a627e87b91205 0x12da0ccc2150fb1)) (q (w 0x2fea0e5c45b07c6 0x38a213acc7312de 0x142c69782a7894e 0x293c0a48b8886e7) (w 0x134471f883287db 0x17641c88acc87e3 0x14bc23e89b68723 0x114679f87e487f7)))))) (q (q (q (q (q (w 0x297222dc27f0fc9 0x78441944858ba6 0x217226cc7690f0a 0x15a26dc7e5151a) (w 0x173429a860d04fe 0x3dc26d88f310a6 0xa343b487851c3a 0x430644db8f9e)) (q (w 0x68228dc5cd0332 0x163602b8571842a 0x14d4509827f07ed 0x230c40c8e39020e) (w 0x136428d88330b1a 0x136c3a487cf0f0a 0x5e40c0816f0292 0x25cc2768d868b1f))) (q (q (w 0x23e406188191e1a 0x19dc3278685149e 0x2a340ef82c10cfa 0x136c3a4858f0fca) (w 0x1e1406980cb0292 0x14540b7876902f2 0x1edc0c087cf051a 0x164e1988e288b1f)) (q (w 0x34406588dd0b1d 0x1214736458f9c52 0x1c022c7ce290b1e 0x1344429883310c2) (w 0x165e3a4885305d6 0x17263c281e71065 0x16cc2e485c10b2d 0x43c06687490b5a)))) (q (q (q (w 0x13242ea88f5023e 0x3722066c42f0b1e 0x38fa2cbc42f0b1e 0x1da426c8a1910f6) (w 0x132426888330b2e 0x214c3e7842f0b1e 0x33440c8785020e 0x2b546e48a8c819b)) (q (w 0x165e42987b70fca 0x1edc0668a731c51 0xb8c68540cd9102 0x214c4198e290b4a) (w 0x206426484d10b82 0x16b42d9858f12ee 0x10bc06682a30bae 0x7647068f3e8547))) (q (q (w 0x33417a87e50546 0x1e0450185a0819b 0x10bc26780cd000e 0x16b2151c0090b1e) (w 0xa8c28485d315be 0x132406687810b42 0x10bc2c78009000e 0x10bc0108348819b)) (q (w 0x33614e80cd0c16 0x28241558e3700ad 0xbac3a4872d0556 0x214c15f82e31e1a) (w 0x1f9419d81ac8547 0x21e40ec84d909a2 0xf9c1ee8b4509ee 0x193c35a88c708be))))) (q (q (q (q (w 0x38e41518a6f0ce2 0x202406382890b1e 0x13bc3c281071066 0x3b82151c4ed1032) (w 0x18fc4568eed07be 0x1ad432787850e92 0x15cc34e4349918e 0x186413782350a2a)) (q (w 0x9cc023807300fa 0x7b41a38937185e 0x3343ce80af000e 0x1bbc15f88331012) (w 0x29bc0c586850cda 0x13b440c84ef0f0a 0x7ac4e9407d80ba 0x1f941a481990e56))) (q (q (w 0x29bc338864f00fa 0x1e1408388331012 0x1784276881909de 0xe6c155879280fb) (w 0x1f417185f50be6 0x1f630582890546 0x7b440c881b0e91 0xa543db41999066)) (q (w 0x10b4714407d80fa 0x1f3c26c8a8d185a 0x163c6e482f50fca 0x354003800917e2) (w 0x9cc2aa826a8547 0x234c2ed822f188e 0x13244ad84d11c52 0x1da441983f7099e)))) (q (q (q (w 0xa8c7068e6f0412 0x242c782f50fca 0xa8e3e780d5000e 0x13447148aff0b2d) (w 0x7645b488330992 0x20cc2688d888693 0xd243c28c2d0992 0x1bb46e4872b1012)) (q (w 0x165a1a4c58f000e 0x20cc26889c3042a 0x27ac26489e109b2 0xd245138be51b92) (w 0x245f880c70b1e 0xa8c15480d5000e 0x351c41940c79032 0xb141ee8671118e))) (q (q (w 0x2bfc42982eb1766 0x1f3c71484c909a2 0x67c3a488191012 0x354144858f0f6e) (w 0x1f40638819019a 0x2e94714407d852a 0x354003800917e2 0x30a03ec58f00fa)) (q (w 0xabc03e40c78646 0x3560878d0080fb 0x8562c78b891cd9 0x2374714429580fa) (w 0x3741f088ac8547 0x1f9417a87b70252 0x1d240cc8ee903ce 0x20cc40c87851012))))))) (q (q (q (q (q (q (w 0x374446882c081bb 0x38a457f8e388333 0x6ec1f081288693 0xf7e0838d6903da) (w 0xf741f08d0508bd 0x4a60838129085b 0xbf426c821106a5 0x4a40f5872b04fe)) (q (w 0x20241a483df0fca 0x37441988190f0a 0xf741e384c88693 0xf1e22e845f0812) (w 0x133e3db810d0545 0xd2614a80dd0692 0x1edc6e48c2d09b5 0x2e9406a8a910e92))) (q (q (w 0x38a42ec84c913d6 0x163c00483490856 0x1f9206ac215019a 0x1e1440483df1836) (w 0x13b406e88331032 0x17c471c434981aa 0x13b4714834908fa 0x146c71c434981aa)) (q (w 0x13640cc81290fca 0xa3408383490ed2 0x20643c287cf1012 0x85427680dd1066) (w 0x133c71480d5019a 0x35427680dd052a 0x67c55a881881ab 0xa5671480d501de)))) (q (q (q (w 0x9741bf886106b9 0x214c57183d50686 0x1e740ec8aff13be 0x39b471484ef0b1e) (w 0x1bfc06a88090aea 0xa54689818b0d0a 0x1edc17380cd025e 0x74212ec2150f9e)) (q (w 0x11ac3b4825d0aa6 0xa54689818b0d0a 0x3342c7812f05ce 0x35427782150f9e) (w 0x2bbc368425d8f6e 0x5442408d488693 0x231c4d584fd09f6 0x1a1434681090cee))) (q (q (w 0xfdc1e486d10692 0x1da454688191066 0xbfc5ad8ab503b2 0x9743a4810b1212) (w 0x20f43ce80af0f6e 0x33410a87cf0b1e 0x1f9406a8e2909de 0x1f4151415180ba)) (q (w 0x1f606a8215023a 0x20cc77483c71031 0x1ad4404858f156a 0xa546898671118e) (w 0x1d2417582150f9e 0x13bc7148aff10a6 0x1f43db80cd01aa 0x206407383f084bb))))) (q (q (q (q (w 0x974067811f0992 0xbac6898671118e 0x3342c78749052a 0x214c3db82150f9e) (w 0x13bc714807d15fe 0x42c5b440cd81aa 0x13bc03e8151019a 0x1da203ec58f01aa)) (q (w 0x7440ec82030692 0x3363db8b690fca 0x20cc030c15500c1 0x47e18382030ed2) (w 0x18618380610ed1 0x50415583d71621 0x36e421880e301ae 0x3c3408f883300c2))) (q (q (w 0x42c5b480cd05c6 0x1f441388190822 0x13ec51383f680c3 0x2da43f2889103f2) (w 0x42c03e88330ed2 0x3b3a066c10b0e1e 0x23dc3e782691256 0x174c7368a750a0e)) (q (w 0x1da44198575108a 0x20240e881d70406 0x1f44138009000e 0x47e36386bb0216) (w 0x224425883e31011 0x1f3c48582031066 0x47c208806108c2 0x33436388ef0d76)))) (q (q (q (w 0x18640c807d104e 0xe8c30c847f16c5 0x24bc258815307c6 0x47c47786bb0822) (w 0xfdc44884fb0d8e 0x76410187691066 0x424513880903a2 0x1e74057881900c2)) (q (w 0x42c03e8827107a 0x1062030c05d0f6e 0x22447148a3b15fe 0x22540ec883307ee) (w 0x289c3e781d112b2 0x42c5b4807d0ed6 0x275a030c0610f6e 0x1b4c54681550512))) (q (q (w 0x13ec165835b0546 0x20cc3b4889107ee 0x2d9c73781d90412 0x1f44138b6900c2) (w 0x231c44340618216 0x38a472d85db09f2 0x1da43e7889103f2 0x214c17a8a8d0fca)) (q (w 0x52408582dd1066 0x1c5e880d301a2 0x336030816500fa 0x1840b2807d08dd) (w 0x38e4181814081a3 0x2984736411f88fa 0x47c35f81519c52 0x20cc0a4882708b2)))))) (q (q (q (q (q (w 0x230c714411f9012 0x42c105811f1032 0x1f40038bd1018a 0x316068806102ca) (w 0x231c76783db09f5 0x5444d5867d0d82 0x3143f28a8d0a3e 0x1edc06888331012)) (q (w 0x5943e78769019a 0x1c030814917a2 0x38a2030c07d104e 0x2f440b281510036) (w 0x316030807d000e 0x652066c22f1505 0x7346c1840903b2 0x24e41348e3909c6))) (q (q (w 0x39b447b8a75118a 0x20cc062847b1c52 0x42c030860b09e2 0x1f44138009000e) (w 0x20647038a0680c3 0x24e47488852818b 0x174c3a480c506d6 0x20640cf85070f6e)) (q (w 0xce46ab872a818b 0x7646ef8dff03fa 0x28ec4198ee9018a 0x33403087491cda) (w 0xa1442940c58ba6 0x1adc2d586730b7a 0x20641148eed053a 0x841ee8a3b188e)))) (q (q (q (w 0x1843a480071012 0x3142e980cd0f6e 0x377a062ce291066 0x3463a481b31132) (w 0x3d0a08fc2051ae1 0x3bc0cf87031dea 0xfdc7708ee50d8e 0x10443a48e29023e)) (q (w 0x184068881908f6 0x59403e8827018a 0xa7c15140d19066 0x1acc0ca831901de) (w 0x20cc77488911bfe 0x31440c841100c2 0x186068807d104e 0x1860308cc51c51))) (q (q (w 0x304a062c1d918b9 0x25b454940d18dde 0x115427c41518f9e 0xe0443686c70bd6) (w 0x28e4509864b0c8e 0x3c340f68107149e 0x214c3db883d0fca 0x13e41c2845482a7)) (q (w 0x21b436385eb0bda 0x6dc509864b0c8e 0x85602e861682ab 0xd8212ec05d0c31) (w 0x17434c429580ba 0xa8e02e86ce853f 0x183a16ec05d0cad 0x174309431980ba))))) (q (q (q (q (w 0xd7602e8ba286b7 0x124a1b0c05d0951 0x1740b143a380ba 0x2f602e80bc82c7) (w 0x9021e3c05d0885 0x1745eb424180ba 0xf5602e848a8793 0x248a02ec05d0565)) (q (w 0xa2416242b38606 0x7d60fa876887af 0xea671483a91cd9 0x8fa1edc307112d) (w 0x6cc69f423f85ea 0xeb61d68f1887bf 0x38b21f8c4f11539 0x7ac0f4441997a2))) (q (q (w 0x7860f08efc83d3 0x206a0f5c5d311ed 0x6c49c443183ce 0x3362eb80cc8887) (w 0x2962230c5a313c5 0x13b41ca446b8bae 0x11be31a83ac872b 0x128a016c76b0059)) (q (w 0x11640af447b8036 0x41c4098a4e82bf 0x1206175805c88ff 0xa3c245c3190545) (w 0x2efa147c2c50b6a 0x20fc11d82f914aa 0x128e1178bb88927 0x12a61748b430bd5)))) (q (q (q (w 0x12c64aa85751855 0x133e17687cb17de 0x2a12fc5b304bd 0x13c41018167186a) (w 0x3cc44b874912b2 0xc643c280af0202 0x20f454686150746 0xc32079c3410f3a)) (q (w 0x2a026c30b009a 0x5040a280e3006a 0x6220a2ce99041e 0x83c0a2800901d2) (w 0x1edc07b874901de 0x279445241458f0a 0x1d2464c88531e1a 0x148418d85f90512))) (q (q (w 0x222c13983350452 0x26cc4b7878503be 0x2b9c0bd817100b6 0x1f9412982cb0f6e) (w 0x80c546834480b7 0x238c0c587490d0a 0x241c07781d90592 0xa343f28037122e)) (q (w 0xd120bdc7b70f9e 0x2a3461681df0872 0xa1a0efc7cf0fca 0x25b41d8828b8516) (w 0x1f3c12986771356 0x1a1416983448597 0x77c3f287850596 0x16c3db827302f6))))))))) (q (q (q (q (q (q (q (q (w 0xb2e0748e6282f7 0x1bac172810301e5 0x2024165872b1e72 0x77c146803f00b2) (w 0x1d243e783250646 0x9cc3f287850bf2 0xa2e129828a81e7 0x1cac79c864714fd)) (q (w 0x25b416588090d0a 0xa2c1d8805901e6 0x5ec2fc83230e92 0x9cc0ef87850fca) (w 0x54202cc05b0f6e 0x1a7202dc2e701ee 0x330c27c40f384ba 0x1a3447788c708ba))) (q (q (w 0x3c0b1417b8d0a 0x2ce02381370166 0xe1c00784d5078d 0x4dc09a84f909fa) (w 0x11c3388639118e 0x79c5b982c5146a 0x56c02e416381ee 0x22b427c84fd001e)) (q (w 0x193c4638137036e 0x3e07b81e70c72 0x56c26a8595143d 0x199c18c82950522) (w 0x111407086310c66 0x4d41c58011016a 0x2f205ac1e7026e 0x5426a8385051e)))) (q (q (q (w 0x22b427c84fd02b6 0x18ec32386d3036e 0x17b416380b50c6e 0x3c38286710cfe) (w 0x12440f380f702c6 0x2034175873c801f 0x15bc5cf872a816b 0x4bc0ec83750e3e)) (q (w 0xdc27140bd83fa 0x2c0e681d3019e 0x2c47248ae1173a 0x2243518b8f05da) (w 0xde05e81ff03b2 0x74a058c28308b5 0x1d9c01e835308f6 0x2c401b87570eca))) (q (q (w 0x7642b985750ade 0x2240ff81f3025e 0x6843eb4037817a 0x7fc0ec80bd006e) (w 0x240c19e8e00806f 0xdc7228dfb075a 0x1d2201bc1e7025e 0x2f639e856f173e)) (q (w 0xdc0ec80cf9836 0x38417e8d3881c3 0x1c7a070c1d91982 0x2414100872b0ade) (w 0x9a40f5415b81c2 0x31740e88023118a 0x24246c1810b02ca 0xd9427141638016))))) (q (q (q (q (w 0x94c011850705b2 0x169a045c1c30116 0x58c61a84c70046 0x15d439487270116) (w 0x227c0ec8e830ae6 0x10445ae416396f2 0x73628085071b7a 0x38401b81630fa1)) (q (w 0x30d4078416382b6 0x141c00d808b01e3 0x7ce0ec889f16f2 0x231436a85a7188d) (w 0x3c430584f10046 0x227c0ec808b16b6 0x2a078c1f316f2 0x3c4088810b0116))) (q (q (w 0x58c10082ed171e 0x1f4444f8b7902b6 0xda2078c03701c2 0xa7403f85070e12) (w 0x2b8430580230016 0xa0c5a38253121a 0x12120adc9051ab2 0x42c51382ff0046)) (q (w 0x58c2df800a82c7 0xa0c57041f38fa2 0x7ce078803703e6 0x7f628f856f073d) (w 0x8c49c8b830bf9 0x44461a82311e2a 0x314428388a28403 0x3224517860b0046)))) (q (q (q (w 0x28ac07482010016 0x2244c6816303fa 0x3c40ec815b03e6 0x1e12011c0370fa2) (w 0xf9c2d841398272 0x141c2808107039a 0x15bc2df813882b7 0x2c07880231672)) (q (w 0x15bc09c828315c2 0x73601180f11672 0x7ce3de81ed0ee1 0x298a037c06f1541) (w 0x7f61b38b110b8e 0x2b3c72581d91251 0x2b4a100c89f1906 0x3a9c3db426984a6))) (q (q (w 0xa3e27889028517 0x2ff45dc811b1e2d 0xd1c171893d045e 0x9cc27882f50ee6) (w 0x1ccc24e899a8523 0xd1c17182e71e12 0x1dbc49e82810ee6 0x1b4c347828f0522)) (q (w 0x1c52148c27309e2 0x13ec1fa8b9b0506 0x13c43be87770522 0xa565f4893e8523) (w 0xcfc27882911876 0x1dec14884d70e9e 0xa46278877d09da 0xcfc5b684e90b9d)))))) (q (q (q (q (q (w 0x240c4e4893e853b 0x13445bb42cb8ee6 0x2a8470b83230ee2 0xe5c1c9839d05be) (w 0x3a843be893f052a 0xb2e165876f06ae 0x182c668896713cd 0xa3c06d82cb052a)) (q (w 0xa3e14884f109da 0x276412982a90655 0x298a129c8d7045e 0x266a148c48f092a) (w 0x25b2165c48f092a 0x7840ed87690802 0x10043ad42d38ade 0x1cf465a8ec50a4a))) (q (q (w 0x11a427c86d30ca2 0x39b4147847d093a 0xb4c5b584ed1c0a 0x2764736828f0c16) (w 0xb4e27682cb1c0a 0xdca153c50b054d 0x13c4276835705a6 0xa4615a829085a7)) (q (w 0x13c41ab82d306e6 0x3dc51a42d989da 0x1ea439e828d05cb 0x14940ae81db06cb) (w 0xbe4158830119ea 0xb647028e6d05c6 0x13b41ab828f05a6 0x3a6414e42d389e2)))) (q (q (q (w 0xb66268875b053b 0xb642b7829d1121 0x13b470284d709a2 0xb2a16cc2d3053b) (w 0x134416c8e7b0522 0x19440db429185a6 0x1cf427c80f70da6 0x24040ed847d08d2)) (q (w 0x312c0a482930bea 0x96c1288bbb0636 0x381414e8e6d0c16 0x14da165c4ed051e) (w 0xf042c0809b0492 0x314c36d835f077e 0x10541e48319129e 0x29a425980130096))) (q (q (w 0x1aec30f81b9036e 0x1b1c36686510c5e 0x1e44404815d0da6 0x33a417183648137) (w 0x13e423e8b6b1be6 0x182c0ae81db0136 0x14545e582730bc2 0x236c3eb409b9c52)) (q (w 0x17d40a4847d03b6 0x312c5738323065a 0x149412d82510596 0x39b4702829d0136) (w 0x13c427683570c16 0x26e1488273051e 0x3ab424c844f0129 0x26c04ac5390c16))))) (q (q (q (q (w 0xa7628584a68523 0xd5c14882cb9a5e 0x26e04d84f109da 0x370c2b780951065) (w 0x11b204ac09b1002 0x1c947648a7f0496 0xb9204dc90d0ac6 0x354404f429185d6)) (q (w 0x22ac4c08bbd056e 0x316c1cb87ab116e 0x1d0c4398561094e 0x574146809b0522) (w 0x200414784f106ae 0x94c3d784ed103e 0x26c16f87c68137 0x3a946e18095106e))) (q (q (w 0x26e400856f1066 0x5241ac82d110bd 0x27e3ee825115ce 0xbbc42f89ef0e85) (w 0x1f1c0ae835905c6 0x1f743928079013e 0x26c13982810506 0x207c6e1856f1066)) (q (w 0x13b475288371002 0x2ff204dc095051e 0x8bc133409f99b6 0xcc27e42678c16) (w 0x18b446388a50132 0x1a2c34686270316 0x27fc1a383a30d0a 0x1e417481e5051a)))) (q (q (q (w 0x1f6c39187ad07ea 0x2c6c0ac87951056 0xc42019c30702ba 0xa3404cc8a51312) (w 0x6e40398687097e 0x796323818b0cee 0xd1c6db864d0779 0x1f6a169c1e50d0a)) (q (w 0xcc16987d7158a 0xcc133829c8067 0xa3c27884ed06ae 0x27a019c09b012a) (w 0x36da169c22f1b7e 0x1a141a389850ae6 0x2d940ae82d303ca 0x14347438d2f171e))) (q (q (w 0xd5c14082830066 0x25414784f109da 0x2184341403384e6 0x76c4488cff1836) (w 0x293476741e58ade 0x1cf460d875b09ae 0x20343d48c090522 0x2f2c1438c7f03ca)) (q (w 0x3052169ce0502ba 0x3ae43d4834711c2 0x9fc02c856f0fae 0x15644b783a105a6) (w 0x8a41318bd30aba 0x9cc1ab860b19ba 0xf2202cce6d1c52 0x105408183110092))))))) (q (q (q (q (q (q (w 0x1a140288a350cee 0x1ea41a38359051a 0x5743c887d71d72 0x159443981448093) (w 0x16c51a89a50e92 0x2c478684d1067e 0x76c44887b70516 0x24413f80490ade)) (q (w 0x2f2c139830706ae 0x1404702815d1cda 0x25404d803300b2 0x12627884ed051e) (w 0x76c26881e51349 0x38c20a2ce051796 0x85431180430cc6 0x1dc03a86d30d92))) (q (q (w 0x1d6c26b8be109f6 0x14439e84151836 0x1c7c3d4828d0522 0x31fc0a28791101a) (w 0x1642808049050e 0x26c04a84f106ae 0xcc702815d1796 0x2a42021c28f09da)) (q (w 0xbd4117809f1226 0xcc7148e6d0086 0x10e14682908067 0x126697822f1921) (w 0xd5c0248253054d 0x13c42768033060e 0xb141f0830e8093 0x1d0462b82eb16e6)))) (q (q (q (w 0x1463d6882b0956 0x14460d839d0fb5 0x381441587ad051a 0x5746918b1b1d0e) (w 0x22bc0614059860e 0x51664a80779356 0x5143ed833b1485 0x20ac3d6828d00a2)) (q (w 0x2242028ce871c0a 0x1963f2874900ca 0x2e3c3b382070e8d 0x19626880651542) (w 0x39b40a2cab91971 0x13c427683570a1a 0xa9e1d183d483cb 0x19f44528d350621))) (q (q (w 0x1e7415342d38ce2 0x48451f8397107a 0x794169864f118e 0xba403b8a350646) (w 0x15bc146804300ca 0x135c26883730ae6 0x12402c805103b6 0xd5c14780950066)) (q (w 0x19604d84ed09e2 0x7963db8aa10f69 0x1940c38d5310a5 0x1440ed84d103ca) (w 0x12402c856f0ae6 0xa3c04a809b0066 0x14627884ed06ae 0x8a4125866f1829))))) (q (q (q (q (w 0x6e4039826f04da 0x3ae43eb82d30c9e 0x1963d4828d101a 0x796207848d0915) (w 0x13e427d83bb0096 0x6e45348dad05a7 0x135c32786c1118e 0xb8c11482c285b3)) (q (w 0xc8c125834d04d6 0x19c433e89ab0622 0x306c3ad426b851a 0x40c07e826b05b2) (w 0x10c39e80650a6a 0x200c3c8880d0f52 0x12402c80511a3e 0x13b41ab84590066))) (q (q (w 0x26c04a828f09e2 0x1d6c6ce831c8067 0xb4c25940499b6a 0xa6402484d7096a) (w 0x34bc1278b650016 0x3f44c5826d0a1a 0x6e40db80730206 0xd5c32786c1118e)) (q (w 0x26c14784f109da 0x20343c888031a3e 0x116401987c1012a 0x1665e1821880a3) (w 0x369415a804f0c09 0x368402c86ed027e 0x34c453847680b3 0x11f41f4831d0b22)))) (q (q (q (w 0x67427c84fb0646 0x1b0c35d86450d8e 0xf24020804b096a 0x1cf407280590122) (w 0x6e40db8ec501de 0x1e4404a828f09e2 0x26c68f84d70322 0xcc3e08299015e)) (q (w 0xeac0f2404188b2 0x12cc27c84fb0776 0x191c49386c7096a 0x13b41ab80410c92) (w 0x20343c8880309e2 0x116468f84d7012a 0x2592020c0af0136 0xb8c75c8d5101ca))) (q (q (w 0x27a41c1847d1bd6 0x93c48a80410206 0x347c04d8095051e 0xafc22c80330f82) (w 0xb741ff40418452 0x12d427c83bb091a 0x191c20789270d8e 0x2f8437180910c92)) (q (w 0x9bc039808f0372 0xcd461e824f0082 0x39b440385791572 0x13c41ab8b6504ea) (w 0x2544068803051e 0x347c26b80330f82 0x106276809b08b2 0xc8c19680c30fad)))))) (q (q (q (q (q (w 0xd5c020850d19ea 0x25440684f109da 0x14434680330f82 0x10476a8d2e8083) (w 0x10601987c1057e 0x2d9448a82990091 0x33d461e850d1a5e 0xcc3e080411b6a)) (q (w 0x10627684f106ae 0xc745b282991229 0xccc2868d2f187a 0x5240a6875b0802) (w 0x13c41ab84591a3e 0xa4c195404b89da 0x14646b822f049e 0x34bc2858d7718e5))) (q (q (w 0x1043d4805100b3 0x13c427683570096 0x10601987c1051e 0x5246ce85a903b5) (w 0x30f448a8299063a 0x14347438b65066a 0x10404d828f0dee 0x16427684f106ae)) (q (w 0x12e27884ed06ae 0x1f4c6f78d5b0e6d 0xf841d181ba80a3 0x231c1f584fb0546) (w 0xe743de40598c9e 0x1e8c3e980511836 0x19619f877e80a3 0x76c1ef80510b66)))) (q (q (q (w 0x1f2c69582531aa6 0x10402585250f8a 0x26c04a828f09da 0x10fc1a340418066) (w 0x3bc369809f0d1e 0x354c1fa81e909f6 0xa0414187bd0e32 0x14943e087cb1a56)) (q (w 0x2d940a7404b84e6 0x9442868f1d066a 0x784278835715ce 0xcc02581db0292) (w 0x13b414780950136 0x13c41ab83730082 0x98c195405189da 0xa4c19a831b121e))) (q (q (w 0x26c01980410096 0x1602047c095051e 0x187c16185990bc6 0x1b1c36686730e06) (w 0x13ec114855f0da6 0x1a0463f888b1232 0x9cc60d827f1a82 0x1cf413a85011012)) (q (w 0x94418d82890522 0xd5c19a8bbb0292 0x1040258e6d09e2 0x1ea4276809b0066) (w 0xa3c04a880d011e 0xfc1e4409180a2 0x28d401480fd0026 0x1f5c14383fd06b2))))) (q (q (q (q (w 0x52414480911d72 0xcd45dd831b17be 0x38a4736880904a2 0xcc020804b04e6) (w 0x1e4414780950136 0x4e028808f0f52 0x9d434a85150a15 0xab40a3403f8a8e)) (q (w 0x2b9c625831b1b3a 0x8640d386068123 0xa64072813f0b0a 0x93c48a8d510a56) (w 0x13c4305809104c6 0x2d9455c803b0502 0x143469783350506 0x12241fc829f007e))) (q (q (w 0x13ec6f8847d091a 0xd1c34688c709f2 0xa0438f8eb90fae 0x9cc27883570506) (w 0x26c01980410096 0x203440184ed051e 0x15e4047809500a2 0x5246c440138026)) (q (w 0xa0c128872315ce 0x4c74387ff1c0a 0x26c01980410096 0x4e276828f012a) (w 0x5241688df906b1 0x1c8c3ed8ae700f2 0x208c141828104a2 0x1ffc702882b0aea)))) (q (q (q (w 0x51201dc2731d0e 0x354c2868d2f066a 0x4c26884f106ae 0x10404d80330096) (w 0xfe276828f012a 0x224412883371bc1 0x12c2b7803f1cda 0x25404d80330082)) (q (w 0x4c26884ed051e 0x39b41288de0807f 0x34bc5b2804880a3 0x1442b08c170a1a) (w 0xfc3ad83370c0e 0x4c268803b09ae 0x26c01980410096 0x13c42768357012a))) (q (q (w 0x2aac65c4013851e 0xee03f8033867e 0x1f1c171815d1ccd 0xd4403883530646) (w 0xbd404e80f704fe 0x39141d687431bf6 0x273201fc77d03b2 0xac40a0404183b2)) (q (w 0x2434071810f10e6 0x392457088330016 0x7647528dc30ade 0x10444f8ea31002) (w 0x207c0098357007e 0x20ca01fc4f109da 0x2004752856f072e 0xa0c473403f807e)))))))) (q (q (q (q (w 0x13c4400803f0336 0x38b418e403f8026 0x1c0ec8dd90532 0x10601f801309e2) (w 0xc403682630149 0x376c625846710e6 0x3a408c8035027a 0x37646418ea30016)) (q (w 0x4c0ec84f10336 0x376475140318082 0x764278803115e2 0x306c5f140318026) (w 0x1060ec835104fe 0x12608c80351bb5 0xa0c025c56f0271 0x13c4020889f1672))) (q (q (w 0xda2028c013007e 0x50464982b514e2 0x4a038c0d310e6 0x2ce402584f1015a) (w 0x13c4009803f0082 0x1b408780708097 0x12c0c78189035a 0xc40ec84ed01d2)) (q (w 0xfc020889f1d46 0xda2018c4f10026 0x3c1c1e7803901d6 0x26cc10080a50352) (w 0xc4004806b0106 0x104751889f00a2 0xfc00981d909e2 0x4c19f8ea28063)))) (q (w 0x772020c4f10062 0x13c402083390342 0xc6018801303b2 0xfc0ec81e70179) (w 0x4c27880311c8a 0x10401b87328083 0x13c4009803f0062 0x27)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8228234247457905778832),(1,121510666362994),(7,164713282907300581937537245383196120678425),(9,1827031),(12,14362787926),(13,127008559587443),(15,14362878139),(16,16107987058),(17,8671010151721199214625),(18,1121523866068074662),(19,126456052449450),(20,8671010148971548123274),(22,127006143668339),(23,122607761612889),(25,16174874781),(27,6509830169),(29,132506654580881),(30,581901641051375349851271397521),(33,299616248301339463385859964953),(34,36574175444400187866800160),(36,7969961801733610020999),(38,1414163272303001611),(39,132505983983792),(41,56826339537857106123284619),(43,1004423125910388880),(44,39187627820239607358676298457290181064915926900746),(45,39881261899389527615105451885873848345),(46,25577393817150391245278141298661327990851740188678),(47,13624541323),(48,131952066846832),(49,117660294316096),(50,134156593750173),(51,1058466319492587659),(52,12618117929805699014681),(55,1085496713416957985),(59,299616248522722925113529073690),(62,131956093378672),(63,132506654941329),(69,72846451641914986899644555),(75,36573843362474465589395478),(76,6369444181292312450041462837887002),(78,12214255649),(79,15503646870),(80,27506087995559712257204246),(85,66498410321676530493775905),(86,132505983500321),(88,97316510761024),(89,214036185039945389884543622185169514101459907418177551),(90,1116976275706552375),(91,132506923311292),(92,999919527356768395),(93,1058472918575620231),(95,2028471242300489109506482273075206),(96,916177787583101432530488442964),(97,11806461178467179749408),(98,968361341596360737),(99,11806767454028502065184),(100,8486502173637977514081),(102,1040432129908039794),(103,106113610784792),(104,126034796857414182844719159),(106,1080984317696565360),(108,120409476186166),(109,136905372188702),(110,1080981568917536880),(111,93702598165047054264844328),(112,106112536551457),(115,121506236358689),(120,9664471073),(121,61479228978963046655470190819071311878),(122,135801901146166),(139,69521130658506892114133023),(143,999886538988011665),(144,10551947481160811274251),(146,539806844012511055577709920394),(148,4868169523248513226382540781387807),(149,9003069559448427348107),(152,129208119943351),(153,66496713050082214595928203),(156,8855301933377975492641),(157,537328847096122236276697055372),(167,846779544820203654),(168,39881261899389527615064919489227513878),(169,2765619107595204950145381918234197714673066010),(170,164715609117155299606559870824600372985878),(173,4766938253766190357722830500978719),(175,8701693507767119348545638724198432),(176,131956832157786),(177,8671010133578855112849),(185,240186967199498103152007438358),(189,6511203194343999572902320936321046),(191,5030619471559233061865463296565312),(194,1058466873409265803),(195,16644915320),(196,4462669911486872350414054800654482),(197,3383607),(202,4868238865723254535751849076211744),(204,29318849468124207614500886),(205,10604380193),(207,8855256894083166822423),(208,12953321617),(209,120959232368797),(210,4422025862299828705672540457263126),(215,131957100298294),(222,26297162157915291007500302),(223,874021033058849703535061688342),(225,999886538988003467),(226,117657945448526),(229,856757873700763987041237721114),(230,8671010151720326799393),(237,29319845736435318991872026),(239,4868253730072366973605221719531568),(241,15503646784),(244,3579082724898160951313),(245,8671010163816297185394),(249,7084387480703087362081),(250,8855139778499468075025),(253,105563586494497),(254,1121528813870293145),(259,132504104444057),(265,106115489833105),(266,1823976541990764550),(267,16711745693),(269,127005942538354),(271,8043645193032022056987),(272,11806461178465904492561),(273,194620672491619),(275,1819509227992186914),(277,1324114368224616454),(281,8523413698177427456135),(283,1324114368828596230),(285,136903292018802),(287,12281847872),(288,29233222134314316329594321042099601097795785900042),(289,33853797224871843596697634),(290,13024518337396371808312),(291,931039717331005828323848421448),(294,13282160193960348811304),(298,1058448728715944075),(301,16443596987),(302,1841990940500246534),(303,1108009760999751763),(304,102814874550386),(307,1085496718316527799),(308,129758144454795),(309,129362183934674533876162586),(322,11437526309087280939033),(325,8855274924974552252467),(330,15906095134),(331,12282388594),(333,12550824050),(334,1085496718249377907),(335,1824012830304206920),(336,102816619585650),(337,1747451636638908488),(338,614092012594616748403703898226),(339,16617317571327355649384538369299767306),(345,1121515067424317554),(348,999899733261787281),(350,127008492757179),(352,11584848044704326213661),(357,132506587971699),(358,4766915968734585979564082393727114),(359,85221950218374),(362,83567246057496),(374,15436611648),(377,297135834935421602510680637464),(378,1581239),(383,716157013416132753),(386,130872344585080843985477654),(388,1085497266796888209),(394,16644530296),(396,1751918947952836614),(400,120409074057355),(407,66196068168295132548989075),(408,15503966322),(420,284745856257174233466464870422),(426,132506923171997),(427,122610177523826),(428,19647110820264355939172366),(429,1769933346462318598),(430,15089702383366206349318),(432,930967483754975380807849967688),(433,4888632709881555368296136372732039),(439,132506923434129),(440,960738188240665845361017094161),(441,15436824691),(442,105563317993505),(443,8560329705973458714759),(452,986406530055766216),(456,8523395679382079324310),(457,96722957958226299228446752),(458,986406529921056882),(459,132506923270320),(460,53198639705774138227523718),(463,105563585888289),(465,14351814606019314769930),(466,132506923376816),(467,136355146047575),(468,16107659378),(470,86871888822305),(473,10537025629),(476,129757070581915),(482,9003029044096224927858),(484,23575307942155871548686342),(485,64987621918987124745617555),(486,4807480787639140784653320109416470),(488,217903744039531901117022855194),(490,14315123814493904920648),(491,1396214294534086678),(493,14362001467),(495,981886983817388059),(502,86446866914381592246091807),(503,12987052816778924777545),(504,968361891486376071),(505,18136064199188913963876374),(507,16107307089),(509,931005267003885418454130303032),(510,34155733486830477442940945),(514,9003069574842999734472),(515,65288156192370657376477319),(523,1085496717980950733),(524,7084391982655930638369),(525,12470512453668838203410),(526,616566985572980917562202628210),(527,118211795902578),(529,120410819158130),(531,71032619992486236486975602),(532,120410953375858),(534,217903744039531901117022855190),(535,120410684416114),(536,3579060206902305873945),(538,579423041849184339849221587059),(539,981901281160478835),(543,9150449853955188408377),(544,65289927079803932852248712),(545,1121525515335491743),(551,1085495068377948360),(552,1080969474289303585),(553,869281600038436897),(554,35365286531790004430790728),(560,8855441577958618652786),(561,124259780747378),(562,119861331779735),(564,14564114486),(565,8338910223695510388850),(567,7932802596809591758872),(575,26297162157928485549760538),(576,209531928449054416897175884165599798392596960473333766),(579,12953313433),(585,9187586554076820070514),(586,136903762043084),(593,136905372786871),(595,132506923581658),(596,7626953570371634206016490975977494),(600,1035930179481075739),(607,819734300642762767),(611,986376289995956359),(613,67103463626397585247453299),(615,4665429634035850269335508341833760),(623,8892317018168329642123),(624,1035945572240769113),(625,129208120131698),(627,968361341596344353),(639,136903694426226),(641,132505379938449),(642,9076798001594171072659),(643,129208120270962),(645,15436898419),(646,15705333875),(654,4464575984432851640345),(658,16107651130),(662,1058442680126816390),(664,129207850909792),(666,3914940843157395123115444261830678),(670,122606217748576),(671,1058472920991899762),(673,8191322730618527293578),(674,579412155650027063224675123222),(676,1121523315775332441),(677,614090803262959741558353764496),(678,15705293015),(680,1117024663345242191),(693,968361891486474385),(694,1117025204980883543),(696,12953264273),(699,986406526094942232),(702,1121523865531023513),(703,36574175444400737622622240),(705,128653061644312),(707,15436283928),(708,611613412322217341253833859243),(709,8670992131822111735862),(710,8228234251308209766553),(713,16107946098),(717,13651113095329869389874),(719,135806129561714),(721,2007154),(722,36574286124867380379582496),(723,8671010168767589179506),(724,1053962170041901149),(726,1108019662846050418),(727,999886538786676871),(730,13872496542212319518776),(731,128655746646049),(732,129203757637771),(733,963870386419859479),(734,16712114290),(737,16712081624),(741,1121528814138777714),(745,16577781874),(746,16577650802),(747,16577388658),(751,9150697576126098096243),(759,1950155949793017888),(767,51687740717204678892404870),(776,986375739971551366),(778,1747451633954258978),(782,3449143),(784,1670888794243072032),(785,3547451),(788,14362001441),(796,3514649),(797,3547417),(801,1117025214511497392),(803,3383583),(807,3514655),(808,3547423),(809,1769969632091111458),(810,10604134430),(812,1085496718316494962),(813,14899667058),(814,3186983),(818,8670956103025092583478),(820,131951999467550),(821,2892087),(825,3547447),(826,990912328101421083),(827,3383611),(828,3416379),(831,13872496542762679066649),(833,3579064710499651502097),(835,1116971880478400527),(839,3547457),(840,3187043),(841,716152614832693382),(845,1020135437826175646525613670425),(848,12618009843415447429145),(850,9003096604687772131504),(851,1121499123901980838),(852,3187027),(857,284755528881373903497283764246),(858,3514711),(860,3579060201952221806617),(861,3383643),(866,136903963148402),(878,9150287688076464742427),(882,4464634531228745654297),(883,29319808829440772280672285),(886,55616491349509745386061958),(887,3416435),(894,1099002568859426930),(897,3383667),(902,100615985488010),(912,66496823744058005826723980),(934,136349643120727),(959,134156593750204),(963,1933405),(969,134155117068476),(975,8228112634874803667008),(981,132506923434160),(988,106690950599804599530684447),(993,539806541522675632447970295863),(997,15436562490),(1000,105563317084184),(1011,15791448857819310727199),(1020,1058473471284658290),(1022,529893348768457662137108791310),(1029,240186967199484584104573526038),(1044,129757070663794),(1050,69823657419017042332819571),(1055,136903694671986),(1059,8892389109301163663475),(1066,74357276821012142955217010),(1069,2629919),(1071,1116998272918749241),(1072,1117024659184681049),(1073,10551947470165694996502),(1077,1072112597870639041122626953241),(1078,3449209),(1080,1098993770350174322),(1081,119311441690777),(1082,26599578134303431016497166),(1083,36574286124865180886564896),(1086,136904768422002),(1087,136903292051570),(1088,16711925874),(1090,72539681625894416395108392),(1093,129205166981262),(1094,122607828672650),(1095,16711925975),(1097,86441553801713007995387935),(1098,8855301932278463569979),(1099,14362820694),(1101,16108044518),(1102,27506087995559712257204238),(1103,105563720646689),(1106,11437526296992653131814),(1113,132506923630800),(1115,1933497),(1117,1121526064285810802),(1118,132506923581642),(1119,240186966904300631986192728086),(1120,1121528813870227601),(1121,15503966423),(1122,8671010166015588909170),(1123,3514721),(1124,2892097),(1125,1445708812874547232),(1127,12802558334100885135386),(1132,7084369466306188484638),(1133,29319845722916825407553568),(1138,2810167),(1140,3449175),(1141,299616249482075199291347124249),(1142,26599578080260235488083990),(1143,3383639),(1149,14832853192),(1150,1117010367546597430),(1153,16107421726),(1154,16107700288),(1156,986376289995923603),(1158,1085496716571312273),(1160,16644964472),(1161,1080993116071444619),(1162,102815814008966),(1165,132504104698040),(1168,136904365760626),(1169,136903694680178),(1170,986406526632845459),(1171,3416411),(1174,129208119910514),(1175,12765664863547799822362),(1177,100615582834826),(1178,26599578080260235488075790),(1179,26296202859679909463449626),(1180,136904970133618),(1182,15436333086),(1183,15704768542),(1184,8338910223695779127410),(1187,136904835317790),(1188,15436791894),(1189,981870487116439579),(1192,1117025214578606256),(1195,132505715417264),(1198,2332704912893443004169322554933270),(1200,124259780763762),(1201,12550873242),(1203,135252615291046),(1205,8191075032088930558091),(1207,129207784136843),(1208,16712040668),(1209,135797739929686),(1213,1053944578527314058),(1214,1116976274834137143),(1216,1085497266260017296),(1217,74962403881174953736159346),(1218,792356587177400500631468638240),(1219,132506923581610),(1225,11843354666614263267366),(1232,14765490293),(1233,8191345281055680061587),(1234,1933532),(1236,1053944578527420558),(1237,11585073225236054728730),(1238,1085497268072218825),(1241,11812429963),(1242,9113412235774139252814),(1243,1693481561116835896),(1244,134155184119995),(1245,1396207697464320022),(1246,1116998272919207993),(1247,122609640906866),(1250,9150670557827942711496),(1251,13872496542762007986201),(1252,132506923311280),(1253,842273745968218226),(1255,1103501769634365555),(1256,8670956105778502656114),(1257,10551893412126692392977),(1260,127005942538416),(1268,3579078226246335963158),(1270,10551929440923711389721),(1272,8892375590254467743915),(1275,2028466290842674116885172300431366),(1278,8634076146574324023500),(1279,16926990841650492131688462),(1282,1121528813870252208),(1283,29319698144468883111936022),(1284,869298094524833945),(1285,1121530463204991160),(1286,132505111232617),(1287,284752808613717738307371589654),(1289,29319698112917294823981078),(1290,29319698112917294823981070),(1291,14765531250),(1297,596758433233301074223644999712),(1298,129207784661197),(1299,999886538719543441),(1300,14765236338),(1306,16926990841650492131721238),(1307,106115221414045),(1308,26599578080272879938953242),(1309,1761394),(1310,156547503123621811077211596800599508926496),(1312,106115221397657),(1319,10551929453568162258970),(1321,4503237210804313755287719671758870),(1325,284752808613717738307371589657),(1329,1121530463808970968),(1330,19647221500728248306376718),(1334,113643491624268673533354039),(1335,11437373169657520209951),(1339,9150566931048664883227),(1341,999899733798363233),(1342,999887088878010507),(1344,1085497268072161425),(1346,1004403332486447218),(1347,616568497505077240885111349426),(1348,134705141178534),(1354,136905305702588),(1355,96768433021074),(1356,1085496717980942540),(1357,15503966391),(1359,710650428004830577800832614425),(1360,16175161564),(1364,16712024297),(1365,14832697501),(1366,1121531561508348056),(1367,11806974655895244832800),(1372,1085494518957662409),(1374,8670960620924479029388),(1376,10551803340134145040398),(1377,132506990485703),(1378,596758126906533873263992627226),(1379,1058472368484376715),(1381,8191075032089131925643),(1384,136905708339389),(1386,299610809352780439751368302624),(1388,1819510327235371014),(1389,438260093752707001742983929873),(1392,127005405356167),(1394,8523395679932774531207),(1395,12550750362),(1396,74357830295411194901184713),(1398,132506923507913),(1401,1855518784363036704),(1402,74357129089431368774181011),(1404,29319808829438023770046493),(1407,16711999710),(1408,121510733349021),(1409,1085473625417654417),(1410,134156593627341),(1411,135252212498582),(1412,127005875232903),(1416,136903761952921),(1418,549711572035007005252333518987),(1419,16376365243),(1420,16711909563),(1421,981886983951990811),(1422,3579060207452397232153),(1424,103366643867802),(1426,1117012560395837527),(1429,1932097572362125344),(1433,963873136808820790),(1434,8191340768109532520602),(1436,105563720106017),(1440,136905372819660),(1442,10551929453568162258958),(1443,8892330530616881914001),(1444,15939103901042480971832),(1446,968376734893449369),(1449,792356585627846976845457915936),(1452,12987052816778589241376),(1455,16175030477),(1456,12618090910408166268950),(1457,12618090910408166268998),(1462,16711909564),(1463,1116998271308333089),(1464,12953264161),(1466,981870487116668955),(1468,105563586428961),(1471,16711925943),(1472,8191178615430451503246),(1473,136355549880537),(1476,15772115098),(1477,15704965174),(1479,15705047104),(1480,1116992773347090489),(1481,129205167079578),(1484,106114013339790),(1486,87421711769734),(1487,16174817440),(1488,4888511378152899033249193016942618),(1491,9150693078025170075783),(1495,12214657078),(1497,36574249186331140179812377),(1498,15436529718),(1499,16107618358),(1503,981904030141407378),(1508,1121523313090437255),(1510,132502292406414),(1522,999919527893991578),(1523,4990044759108075033841701747089430),(1527,19647258443765338347929626),(1528,98416425255046),(1534,127005942538390),(1538,120407194820742),(1539,968376734960574611),(1543,986376289995858059),(1544,1098998170074448028),(1546,11437499272096421175334),(1547,1802419),(1549,12953297049),(1554,132502963167313),(1555,12617969311018801094687),(1557,837756402579128347),(1558,8855274911783164182555),(1559,26296202859679909463449614),(1561,999887088878010503),(1562,999887088878035079),(1566,103366643810474),(1567,1107986125593714823),(1568,10671505551),(1570,8191340768108727459987),(1571,9076838540038198575238),(1575,70125925533155687133732935),(1576,995415378779332754),(1577,131947905556497),(1578,716157561896435770),(1582,968361891486474387),(1585,135252212392071),(1589,134156526633148),(1595,129207784521915),(1598,859166961513258265664530341919),(1599,131951059804241),(1602,11812397191),(1603,75264709168094750700929176),(1604,999887088878067851),(1605,16644882552),(1606,8670969634721742692491),(1607,12987016787981905813536),(1608,128655344140454),(1609,65289410557456870878118033),(1613,131956831862838),(1616,136353804386393),(1617,963853889651286094),(1619,1053959970750283865),(1623,128658296356943),(1628,132505916735676),(1630,119311374590104),(1631,837756402579759239),(1632,12953518240),(1635,702640713217220636),(1642,8191178615430451536019),(1650,8191178615430451511449),(1651,9076626847212521013386),(1652,136904164704409),(1654,136905708339416),(1655,136904768413846),(1669,127005942538418),(1672,986391134543888539),(1673,11437499272096421175318),(1674,12550815898),(1677,1040455773703241863),(1680,1107986675685179539),(1683,16712081601),(1685,15704997946),(1687,1917158),(1688,1035933478015475745),(1692,702645114417979425),(1694,106394364249422160665968672),(1696,65893393987035604224016527),(1702,1053921484755968033),(1703,94911671576630870917136428),(1704,118207768879242),(1705,16175161437),(1706,1004405533522993302),(1708,132502560956561),(1710,596758430023418982762189094944),(1712,11806461196059701379097),(1714,206716307021912),(1715,129207784661131),(1716,710606902247952746125117874198),(1717,12550643859),(1720,999887088878043281),(1721,1751956332824813574),(1724,999886538987937931),(1726,1121530463808970936),(1728,8043744286519219970071),(1733,8043618185727237677083),(1734,66498483964537087903039633),(1736,990879889489084569),(1737,120407060603014),(1739,15705227350),(1741,106114684543133),(1742,102814874558598),(1745,12987593324600847106080),(1746,6973621448971180490896),(1752,702640713217089569),(1757,846816881224440323224990384150),(1758,111829881506892948957519927),(1761,1884256),(1764,999919527893639322),(1765,131954280882240),(1766,1085496166009733226),(1767,1053948423730757738),(1768,10551974491763392094230),(1774,75264709168090900665401496),(1778,6899802946929463337105),(1779,711654513232846881),(1780,2398324455051618361358),(1781,1116976276981882958),(1782,9150566947541339070491),(1784,106394622395774242019573792),(1787,708157923351723369901733822496),(1789,86871620321313),(1793,284753715345052498618726211606),(1794,16107913306),(1797,8191178615430451437703),(1801,132505849626812),(1809,1966176),(1810,127008761233591),(1812,1966310),(1818,16108011616),(1820,1117024663345430617),(1821,1117010367815032890),(1823,12987052816778924843040),(1824,12987016787981636984849),(1825,15237447501882203758617),(1826,105563720712225),(1827,136354877866097),(1828,129204428611723),(1831,8191178614880561422481),(1832,284755528844466903997535723542),(1833,118208171532426),(1834,1004420377198420115),(1836,8855121781696299016225),(1838,9187564043226314383574),(1840,71032730830567869609361547),(1841,56825306493165181198278796),(1842,8486367051903113371681),(1844,284752505349182113926925770781),(1845,1117014218320576540),(1846,1966314),(1847,8191178614880561479833),(1848,15704342631),(1849,1400667868462891030),(1850,96723068665775011412770848),(1854,27808651527885493341773846),(1856,981890282486972449),(1857,105562780581921),(1859,15705260122),(1860,1053947876525031457),(1861,15827824379233628250182),(1862,1053947876122378273),(1864,4990044759108075033841701679734806),(1865,1117025214175879373),(1866,66499000725603519577538694),(1868,1802425),(1873,105563720744993),(1874,1917024),(1876,9187586568370672705720),(1877,9187564043226314358984),(1878,136905372786904),(1882,9187586568370605482154),(1884,1116998272918601785),(1885,12618117929806504124441),(1891,132506923311291),(1892,8892393622248183169194),(1894,129207314784443),(1896,15839223978),(1897,132506923581627),(1902,126456051654710),(1904,12986944724889504055321),(1906,284755528844462396549617623062),(1908,1080981568514555993),(1910,12618009843414642122777),(1911,122058005798966),(1913,9150638961153368858711),(1915,995415927058317345),(1916,67103463608377689448333345),(1917,8080394567646136377478),(1919,8043618172539877081231),(1923,66498004475292510776819745),(1924,9150449851754554531870),(1926,9150666030035837517881),(1927,136355548954703),(1934,128653330079772),(1937,864776895597092923),(1939,1020135437826175645975857856537),(1942,1022573837773095336522956595222),(1943,475425195966071847431755145230),(1946,132506923524313),(1949,1085496718383448252),(1952,74051171000361621890990112),(1953,1040455773099319455),(1955,65893320078456071998611591),(1957,15704121379)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456618 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x379a018c0e70345 0xaa42d6403f88a6 0x11bc69c4041856a 0xfc01b80310097) (w 0xc400181a28063 0xdc2bb803f0096 0x74c0298e528063 0xcf451b801303a2)) (q (w 0x2c0468124807f 0x31740b4816b02ce 0xfe0ec803f03b2 0x301c62a896b0015) (w 0x12e1f88013060e 0x1c940ec827f0731 0xc43a1876103de 0x2040e9805507e2))) (q (q (w 0x7bc39281d90026 0xc43a1803f0ec2 0x1d840f787250a86 0x1d0c0ec8013007e) (w 0x6846fd40318062 0x2dc401881d9007f 0x14600988c28063 0x14e0ec80131869)) (q (w 0xc40ec83f106e9 0x21c053405380a6 0x3a8c0ec887300da 0x14c722889f006a) (w 0x391444f80490062 0xd6029803103b2 0x1f1a02ace65105d 0x764024407183e6)))) (q (q (q (w 0xc4029889f1c8a 0x20e2b784508093 0x125c59c80878a06 0xd444f8e450092) (w 0x3be201ac0530062 0x3a8c009842b02de 0x2e400540498062 0x3a8c01a80130092)) (q (w 0x3a405540538062 0xd4024800b09ca 0x14c0188ea31c8a 0x249401a800a8093) (w 0x2c52029c04903b2 0x23e00981d9022a 0x23c0ec8c0f06e9 0x14e024803100a6))) (q (q (w 0x2de408a8693039d 0xc4009805303f6 0x1240ec8925006a 0x12601a8049180a) (w 0x4540098a2716f1 0x139c029c03103f6 0xd4062800a811f 0x4540ec80131596)) (q (w 0x14c047803106ea 0xf4c390843680a7 0x1012047c367079e 0x24621b89cf06ce) (w 0x23e04780d3086d 0xe3401a805106f9 0x26e0188082812b 0x125c59c8087113d))))) (q (q (q (q (w 0x21e01880531c8a 0x100c20f84490121 0x73423888330a06 0x15cc02a8e890bb2) (w 0x124009856f0aea 0x227c04380951672 0xda2048c03100a6 0xe42ea8421011e)) (q (w 0x43c220847908e6 0x4c04a80870122 0x3a8c722804903b2 0xe60188053113e) (w 0x152043c23905e5 0x14c0188b390aea 0xda40698d8c80ab 0x43c071850508ea))) (q (q (w 0x126c649408f8026 0x26c2b18e888123 0xc459c80310ae6 0xedc1b7809a812b) (w 0x1b459c809507b2 0xc404883691556 0x2401c80530092 0x1542ec8505021e)) (q (w 0xc444f80e30026 0x14c0188ea300a6 0xc41a8aaa8123 0xc40248ea30026) (w 0x2ce202ac05300aa 0x20e02980310106 0x2a204ac56f1671 0x3a40d58eff0506)))) (q (q (q (w 0x1ac01c81d90106 0x3a8c01a80910016 0x1540188053113e 0x3bfc09d40558092) (w 0x3a8c0ec8f070362 0x126c01c8aab113e 0x244005806b0092 0x15444f8ea3006a)) (q (w 0x3a8c19f803100a6 0x14c72280530062 0xccc0d440398062 0xc7c01c404981d2) (w 0xc47518171066e 0x14e01c824f0072 0x14c005816d0091 0x391401c803503b2))) (q (q (w 0xf2a024c0311d46 0x38c64983690532 0x2c439816d021e 0x227c024806b00da) (w 0xd40188e451d46 0x10640e840498072 0x7ec5bc81150096 0xd401881d90026)) (q (w 0xdd201ac0390092 0x12401a8b4d0ad6 0xc60ec80310072 0x26fa01ac4c71df5) (w 0x3a40998e6318a2 0x1ac2ba88430036 0x42c01a800b1af2 0xd65ce880705fe)))))) (q (q (q (q (q (w 0x201c4bd8231195d 0x379401a8005010a 0x3a346a681f90ece 0xc40ec87e31d12) (w 0xd2a01ac33d000b 0x1401a81d904fe 0x1d1a01ac00505fa 0xd60788035006e)) (q (w 0x1d9c0fb81a10e51 0xd60ec8005006a 0x17642e68ef3102d 0x126009888e8073) (w 0x34ba025cd271135 0x4c30640538bb2 0x15600f805380a6 0x16cc1b0857b048d))) (q (q (w 0x1b7c3628605109e 0x134426a829f067a 0xe0422e84f90876 0x28e443688e90d8e) (w 0x57432586471426 0x1d9c02a87cd1126 0x41c01a883b13d2 0xbd43da8053102e)) (q (w 0x1ae41284870f06 0x11f424182b3109d 0x14c40b851500d6 0x1b9c2418dcc80d7) (w 0x1ac44d82070ece 0xbd43da8053102e 0x1ae41284870f06 0x135c1718a410ecd)))) (q (q (q (w 0xa340ae8e7d126e 0x1ac20880550f9a 0x205c0838035104a 0x1e0c17a87b500a6) (w 0x152c1e64055890e 0x120c504827f0ad2 0xbcc135891b0bc2 0xc8c12c82390c0e)) (q (w 0x18744d583110592 0x192c32782e30cf2 0x1e6c52789370c92 0x4bc1a080351076) (w 0x1e0c0298817020e 0x1ed43e6828d090e 0x3642035c05505ea 0x5240a587670422))) (q (q (w 0x1f34243878300d6 0x38fc194808680d7 0x187436389ab0592 0x192432586470cf2) (w 0x1d9c0a58dd11cd2 0x1e6c03584d109ca 0x4bc1a080351076 0x1e0c0298817020e)) (q (w 0x1f341468055090e 0x2fa02ac2f50f6a 0x309c27e8381002e 0x30bc0238107141e) (w 0x19c446386b5126e 0x152023c28d14de 0x134450b8053003e 0x1ae738884280ab))))) (q (q (q (q (w 0x201c0f485710e51 0x1ed40298817020e 0x154243878305ea 0x213c4478ca680ab) (w 0x20e02a87470922 0x174c4d9805f0995 0x15d442588430502 0x183440380090ade)) (q (w 0x231c770405f8a9a 0x12a043c3e9010b 0x260a025c60d0b9a 0x1b4c2d9867307ae) (w 0x1e0a048c4f90b4a 0x5240bc87cd0086 0x1f3204dc4c91346 0x1adc4dc86731a26))) (q (q (w 0xbac37286a10b66 0x1ed402a874701f6 0x2343c140a585ea 0x5243e689a90086) (w 0x26c0058231003e 0xd405284090992 0xcc42a6881700be 0x1543a3804b109e)) (q (w 0x169202fc2f50f6a 0x17c26884f9037e 0xbac04180350662 0x205c07d804b109e) (w 0x1ed402a87470a9a 0x24d2025c06b05ea 0x1ee477083dd07c2 0x329c3c1880700bf)))) (q (q (q (w 0x12c27684ef102e 0x1d1c17a87b5006a 0x19ac142404b80aa 0x32442d4822909f2) (w 0x1ae140801f1b36 0x15bc425805f0f06 0x1543a388170096 0x373c01a82f50f6a)) (q (w 0x14646b9404b8ade 0xe1c008824907aa 0x4dc1428e3f0bda 0x18ec33986c70dfe) (w 0x1a450386b711de 0x201a041c2eb01f6 0x213a025c0530096 0x329c2488013111e))) (q (q (w 0x12e02a87470096 0x1812029c4e5142d 0x1b4c2d9868f018e 0x93202ac4fd10ee) (w 0x1f3460a823d0a32 0xf0c14f86df162e 0x16d427e85b3070a 0x21b446385eb0bda)) (q (w 0x1a14344868d0316 0xd42bf84d11076 0x34ba04dc04b0fc6 0x32e41f485910a76) (w 0xd42bf884b00aa 0x1344139804b0fc6 0x26143f180c30646 0xd42f082bf0136))))))) (q (q (q (q (q (q (w 0xa3416440358096 0x130c4b185f480ab 0x26e305887f0b7a 0x15d47748ead09c1) (w 0x328423e81c50ade 0xf8c23f40a58026 0x2034208815d0142 0x96c75a40a19056)) (q (w 0x20aa053c60b04a2 0x5fc3ee40a996c2 0x2be00984f28157 0x225c6cb81311291) (w 0x18ec12040b98026 0x1b4c0ac868f0ca2 0x389205ecee11426 0x6c1b940c586d6))) (q (q (w 0x10c43c440c7815e 0x34ba069c7e9101a 0x158422f850d018a 0xbbc7938a2311de) (w 0x13942818056818b 0x3584191860509ba 0x21dc36985b30d1e 0xbbc06283e91dc2)) (q (w 0x181425d8b2081cb 0x16cc3478d610646 0xfa477088770da6 0x34c07282ef018a) (w 0x24f2062c2f509de 0x31407780f9013e 0x4c177857f01ba 0x2e406384ef01a6)))) (q (q (q (w 0xbb2062c2f5014a 0x313a072c2f503c6 0x1c1c22f85ed0a66 0xbbc11783050d6e) (w 0x20dc4008dc301f2 0x13bc07280c50efa 0x2e605280b9018e 0x2f40c583e91e4d)) (q (w 0x23bc79340c59a26 0x6943c6800e81cf 0x25c257815d0a22 0x10443598e5111d6) (w 0x3b841e18046812f 0x344c33888c702be 0x1e5441087ad0f8a 0x17c4064047812e))) (q (q (w 0x1ae204bc7bb0f12 0x1d4c3d1814b117e 0x2edc48d8339065a 0xbac4de87a90ede) (w 0x13bc04b85bb05c6 0x4c05c8019018e 0x3143e040eb814a 0x37440187910f52)) (q (w 0x64052857f0862 0x1f02062c0130b76 0x272207bc7a300be 0x15cc3da810f8502) (w 0x4563d48bb70f4a 0x5c770805d09f1 0x27fc0ac8639118e 0x10c40187910ce2))))) (q (q (q (q (w 0x17c52d8d13051a 0x16ec06280f7022a 0x6406384ef012e 0x3ac05280130172) (w 0x288c043868c818b 0x3bb2043c5610726 0x39e1b5838d01ce 0x384c0738e911a5d)) (q (w 0x182c043850d066a 0x15fc21880dd0f52 0x31c27780970b76 0x29400980b90032) (w 0x2cca08ac0c501d6 0x7c3eb41198026 0x31408a811900be 0x4c05c8019014a))) (q (q (w 0xf740428670818b 0x1dca042ca5b1a26 0x2143b880871d8e 0x1dbc3bb8903127e) (w 0x29404b80eb018a 0x31c27785bb0032 0x27fa062c0b90026 0x3ae52d828d07ce)) (q (w 0x191c3428aaf00c5 0xbac07587c707da 0x20dc3d78ea51002 0x13bc2dd80c50efa) (w 0x29405c8019018e 0xfc72240638026 0x18c0ec80370a7a 0x141c066846a807f)))) (q (q (q (w 0xd5c645818700c7 0xfc1ab40b98026 0x16cc2048870818b 0x1adc3838ebb138e) (w 0x31e17782a110d6 0x3b8436985ef12a1 0x15842838a2307d2 0x38a2075c2ef094e)) (q (w 0x3a62075c0eb125a 0x33410d804118a2 0x4c30580eb1a5e 0x4c03140cd814a) (w 0x4c6cb894900c7 0x2e406280e5019a 0x8cc42a40b9807e 0x2744150860b0a0e))) (q (q (w 0x2072062c013112e 0x3144a440cd81a6 0x1692062c0131b2e 0x1ab420d843b087a) (w 0x3aec22f801704ba 0x6ec477815902ae 0xfa454f8f2713da 0x1e443e08809017a)) (q (w 0x3e421880c71006 0x334177857f018a 0x12b427780e50caa 0xfc05280130172) (w 0x26dc3fc40b985ea 0x23b4325836b10da 0x31607c815d10c6 0x204406280630ef9)))))) (q (q (q (q (q (w 0x1f7441b82ef0026 0x370c752881f05ea 0x2e401f80a50f8e 0x25042988ea4818b) (w 0x2e4009803f018a 0x15bc32c8832818b 0x31475288011b86 0x370a05cc03f0172)) (q (w 0x7fc2778ea500c6 0x2e417a8e4501ca 0x141c5f34063807e 0x31628384a68173) (w 0x61c063c9111916 0x64400740cd807e 0x1f243e18771001f 0x20a069c7a30f1a))) (q (q (w 0x162a041ce9106d6 0x3963d484a70aea 0x20f404140eb976e 0x3ac0438e290042) (w 0x15fc00980190c16 0x3ec072819e8043 0x15fc00980190042 0x39c1bd4021814a)) (q (w 0x208c2d385071d22 0x1eb4702857501f6 0x29430580210ffe 0x2e440098019007e) (w 0x390a010c0cd00c6 0x13e404886c70812 0x28a42d440838026 0x3ec041408789a2)))) (q (q (q (w 0x3340108b8b010e 0x6401f80a51722 0x932010c01300c6 0xd8436f857b0a2e) (w 0x13e420584d5053e 0x23a4363838108ba 0x191c35c8a1310da 0x1dbc431815d0c96)) (q (w 0xbc43d887ad0f46 0x21b46b2409185d6 0x218c0ae864b02aa 0x13e40088480819b) (w 0x19cc3638137058e 0x1adc47781590c76 0x467768a39163a 0x246a05cc60b0171))) (q (q (w 0x1ea42ba87b30a7e 0xb8c17589bd176e 0x1152072c063007e 0x13e46b289c7070e) (w 0x18ec36386ff026e 0x3bb450386b711de 0x43c17640e781f6 0x39c1b580b91c52)) (q (w 0x456009801901f6 0x4543ed810f1c09 0x29406380e501d6 0x31e0108063007e) (w 0x1db436383b309f1 0x1e2443189e90c8e 0x17b2072c82b0fa6 0xa0443683e9141a))))) (q (q (q (q (w 0x218c0ae864b1426 0x1e8c3d2876f035e 0x285c3b940eb8f5a 0x6404880d3019a) (w 0x1f6a066c4d10026 0x20c26880cd142e 0x16ec072809101d6 0x18c00c803f014a)) (q (w 0x24606380210026 0x39b45c5806b171d 0x840638091030e 0x4c0318019014a) (w 0x246283846280d7 0x1f6a063c1530cd1 0x7c3f440cd803e 0x18c59940d38026))) (q (q (w 0x396010806b0026 0x1f7c3cf800f0ee5 0xc1c00f82eb0f1e 0x2b1c213400f8026) (w 0x3c71482ed0502 0xbac073836b0172 0x29406980e501f6 0x4c0318019007e)) (q (w 0x2e3a007c02100d6 0x1ac009800f003e 0x1ac01080cd0042 0x8a40f5400f8026) (w 0x1adc33982850b4e 0x370c05c836b00d2 0x4c00c80fb0043 0x1a675287af05d6)))) (q (q (q (w 0x1ae557885b07d9 0x2940078069106d 0x1e92007c063007e 0x643d4843101b2) (w 0x1a627786550026 0xdac05c851d1009 0x64c27c40cd85d6 0x18ec36381350166)) (q (w 0x4435b88ef0ca2 0xbac7768a39126a 0x5c05f86a08023 0x293c5a288ef02b2) (w 0xe041e18a9f0d36 0x2ce17580bd07d2 0x3dc0598a17171d 0x33404184d11cda))) (q (q (w 0x12b440187910022 0x25c175865500be 0x3c27785bb00d2 0xfc00980630032) (w 0x168c58b40b3814a 0x33404184d10166 0xbac40187910022 0x195404b806900be)) (q (w 0x12b400c803f014a 0x4c00784ef0b76 0x1fc1b4405f80c6 0x1e427187250846) (w 0x20cc1b58417126a 0x370c2b785070172 0x20043be82eb1d4a 0x16ec02f88370f5e)))))))) (q (q (q (q (q (q (q (w 0xfc052800f09de 0x3e00980630032 0x294010405f806e 0x4c00c80fb007e) (w 0x27402f883705d6 0xeb2010c063001e 0x842778e4500a6 0x17c752800f007e)) (q (w 0x1cc5e68710801f 0x35a40dd89d3045e 0x2942b78749022e 0xb543a180130e7e) (w 0x3c39e8733001e 0x6ec1f084fc8043 0x117201fcd690f72 0x21b430e88e90952))) (q (q (w 0xfc010873480a7 0x1ccc009873f014a 0x3c16a87430e7a 0x45a010c00f0e72) (w 0x16ec077873317fa 0x3c39e801305aa 0x15bc3a48561116e 0x8400787390e7a)) (q (w 0x17e2ba87448043 0x1cf42ba801b0e89 0x129c283805e80c7 0x1cf4277856f0e92) (w 0x86007802100c6 0x288c34683e91655 0x43c3a4405f8726 0x1cf400780210ade)))) (q (q (q (w 0x1cf40078583001e 0x258c643400f801e 0x182c58c85c50976 0x2a1a010c00f0026) (w 0xbe42de8921052e 0xe6c1b440698c16 0xbe465e85f30846 0x182c41f85bd0476)) (q (w 0x124a041c00f0026 0x3aa204bc0130c16 0x111c26184a512c6 0x182c2de809b10fe) (w 0x2ba04dc00f0026 0x2bb479d40b38366 0x2fe4dd83048173 0xa2423482e70589))) (q (q (w 0x102402085ad0bea 0x182c30e88e908ba 0x33600785bd014a 0xbe454489671bb9) (w 0x4c007860b045e 0x2b4405c8cec81a7 0x2e6007860b0a72 0x55c62980170791)) (q (w 0x24dc05e8a5b02b2 0x1f5c4008de905ce 0x15bc14688030f22 0x6cc06e8bb70a4a) (w 0x397205ec89701f2 0x14e405c8ced0a1a 0x29430580d3017a 0x2cc0108013001e))))) (q (q (q (q (w 0x2e620b8b408043 0x38a4697800f0a16 0x37da010c0b30042 0x10432584b91452) (w 0x3a942f980cd0862 0x24e40418aa9171e 0x6cc007860b0b7a 0x225c07c80210166)) (q (w 0x84059809b0026 0x38a42e5800e8107 0x2cc01080831a5e 0x3c06d89028043) (w 0x129a041c0210036 0x34bc04dce2909de 0x20c2858021127a 0x4c03480188107))) (q (q (w 0x1a400740bd801e 0xd1c139895680d3 0x3342238689094a 0x17cc07d82e70082) (w 0x2e3c7368b8b19da 0x182c2de89391552 0x1a400780bd0026 0x2c1420e40418106)) (q (w 0x1a65b685bd0026 0x1a43bf82b1190d 0x3c2de80130c16 0x24f46978e2909de) (w 0x8604180210082 0x3c72284431d49 0x2812020c021006e 0x370a034c7e50162)))) (q (q (q (w 0x860108041006e 0xde009860b1559 0x16ea010c021001e 0x3c00980ef19de) (w 0xfc06987348083 0x15bc3a485390082 0x1cfc39c800f014a 0x1cf403187330026)) (q (w 0x843e887430042 0x160a020c0210b0e 0x1cf400780411272 0xdc01085870042) (w 0x524573400f801e 0x1982010c251036e 0x1061158037842a 0x1432031cce9001d))) (q (q (w 0x318c623888d00ce 0x8bc00d84f300cf 0x20e3058013001e 0x4c305822f00cd) (w 0x120c18a4067801e 0x2a244b3812a814b 0x182c117800f111a 0x182c6318c470a1a)) (q (w 0x2f6117800f0026 0x2e240a48ba11a21 0xdc2066c7a904a2 0x85418c8227064a) (w 0x194411081bb020a 0x55c0ac86d30d1e 0x1c5c1fa868309fa 0x1ea43c587b1097e)))))) (q (q (q (q (q (w 0x115c25d80d681a7 0x3c07682b50552 0x28c3d540d9884a 0x3b406c81410286) (w 0x392448683690016 0x34c141807f15c2 0x11a40098019001e 0x3343d1880b01de)) (q (w 0x2e2c3d287a9176e 0x13cc3dd87af11fa 0x4c05e80190036 0x1f0401f87bc8147) (w 0x1d6a066c1071c76 0x5240cb8d1b029e 0x38fc28682730646 0x2abc1a38343036e))) (q (q (w 0x14c344864b0d96 0x41c01f880d1d72 0x117a069c0130032 0x192c5ac88e907ba) (w 0x1f5c5c780210f72 0x41c05280d30fd2 0x4c05e80190146 0x1cbc2b681e881a7)) (q (w 0x20342b78853020e 0x3a5419740d98906 0x36e58080e90016 0x243426f820f06d2) (w 0x364141807f15c2 0x6642b7876d10a6 0xe9c24187e9101a 0x6c279800f08fa)))) (q (q (q (w 0x34c066828d020e 0x28c00980bd0032 0x2d6404983c881b3 0x5c0ab8159068e) (w 0x283c51a86890d96 0x203475c87fd00a6 0x64083803f0f22 0x10b45ac4093851a)) (q (w 0x1fa43eb80dd8f72 0x34c06680d90126 0x6405181070036 0x2aba066c013017a) (w 0xe4a010c02110b6 0x1f1c689818b0d0a 0x3a942b788330042 0x20dc3ee880110be))) (q (q (w 0x640518107019a 0x244a010c013017a 0x1a9c5f88d2b0946 0x8bc5e48bfd1a16) (w 0x3ab2051c00f05f6 0x15bc40587cf08fa 0x1e8c3e087bd020e 0x1eda066c0130032)) (q (w 0x170c73640d39d5a 0x3aac73640a7814e 0x2c4476680d98a1a 0x4c00780a70942) (w 0x34a051c0a3019a 0x1a438d40a788d2 0x1ee427e83e907ea 0x15240538107007e))))) (q (q (q (q (w 0x4c05183db0ade 0x1a623e8062807f 0x29e509867502e5 0x2c44066c5631349) (w 0x15944d240d3801e 0xfdc0368abc81cb 0xebc06980a707d2 0x1d6c2508b0100d2)) (q (w 0xf6c083828d0332 0x4c27980631622 0x128406c800f0036 0xfc3eb87a900c6) (w 0x13cc00780a3017a 0xfe010801b0026 0x1284588844f0199 0x20cc29c80639d5a))) (q (q (w 0xfc4008ea50ade 0x17a010c00f0042 0x120c481893f052a 0x3c243b780130ef2) (w 0x24fc3b9878904ce 0x18a01fc01b1206 0x240c3be803f128e 0x6c0078021127e)) (q (w 0x225c4998d548043 0x2a201fc00f0026 0x23a46dd88e900a6 0x17e022882680a7) (w 0x18e2a785551d91 0x137c570806f0015 0x3c0f681390162 0x4c59c856f09e6)))) (q (q (q (w 0x6c010889f1d46 0x2f9c23e80da80d3 0x5bc21284cd00c6 0xdec580800b06d2) (w 0x1fc26f8ae1121a 0x1a442f88330506 0x20c2b7809d020e 0x3c3058b3909e6)) (q (w 0x3a8c009862903b2 0x8400d8b6f113e 0x1a600d80210b6e 0x4e429c88c10af9) (w 0x2304588406f801e 0x15bc03788331d5a 0x8444f800f1672 0x2f9a034c0690036))) (q (q (w 0x2dbc78480ef0906 0xaac03181fd01ae 0x5bc212832f099a 0x2c04005836901c6) (w 0x274570890d06f6 0x19c141807f09be 0x76430584f31206 0x227c75180130c52)) (q (w 0x6c03480210efa 0x6c034893f001e 0x4c01f80188037 0x359c446800e8043) (w 0x31dc2628b88807f 0x2ed2031c50b0f96 0xbb464584830126 0x359c0108063007e))))))) (q (q (q (q (q (q (w 0x142c00981b309e6 0x8600d8dc30036 0x8201fc10700a9 0x4c0d984f30172) (w 0x6c714801b0a16 0x15600d829c8043 0x6c02a84ef1279 0x8600d8e290042)) (q (w 0x1562418e471c71 0x1e24784857f0f09 0x41c70140638ee6 0x8400d8d2e80cf) (w 0x142c04d8d308043 0x6c69780210036 0x1f4a00dc01b1b86 0x3a010c1070142))) (q (q (w 0x1be00d80698b1a 0x1ba041cc1b001d 0x4c0598083003e 0x33a43c4406f8036) (w 0x104457c847d0906 0x1df43bd87710e9e 0x1bc00982f50032 0x121c007801b1836)) (q (w 0x1632037c00f0036 0x3c00d806f1836 0x7c007801b16e2 0xb6a00dc01b0026) (w 0x182c11782f7052e 0x35f2037c01b001e 0x6c00783010b7a 0x1e8c3e187d28137)))) (q (q (q (w 0x28e33980be8143 0x3c72053c01b0189 0x16a456a8f23064e 0x2e3c5c58d2b030e) (w 0x1bc0098897014e 0x3a9420484e28153 0x2dd447786bb0396 0x200440f87c70d0a)) (q (w 0x225c00d80a916a6 0x2bc037802f0026 0x29c2b980048153 0x3a940b1852c8163) (w 0x2de47a382830162 0x2bc05481d9073e 0x3d2c3c840a9801e 0x91434783470486))) (q (q (w 0x2b5417486d3064a 0x61c5c58d2b09f2 0x29c268837f171e 0x15e428a8a290066) (w 0x4c44b802f0152 0x1be057801b00de 0x169c0f585ff1189 0x6c00780130116)) (q (w 0x2a4037808b9d4a 0xec078406f815e 0x2bc045806f0152 0x1bf4302403b8152) (w 0x1be00d89610b46 0xec736801b0a0e 0x3c0898a848077 0x11244df408b8036))))) (q (q (q (q (w 0x2a843bf8e9309d6 0x2f32053c01b0b46 0x2de47a38089046a 0x2bc045800f03b2) (w 0x29e01d80a68117 0x6c05385a300c9 0x194284806e80cb 0xee01d8e290076)) (q (w 0x3c01d8487015d 0x10cc4df8a948077 0xa1c044897b0012 0x282c1e285211922) (w 0xc0449c809b093e 0x3c00d84ff0b7a 0x19601d80af0026 0x22c13988db05d9))) (q (q (w 0x150419184d1009e 0x142410b8c1101ca 0x128424f8b1110fa 0x13fc180806f005e) (w 0x194057800f012e 0xbe00d803b0b7a 0x370a027c2830611 0x1bb2017c065005e)) (q (w 0x13fc4df82b708ca 0xc0c0418f47069e 0xec017820b0342 0xbe007801b015e) (w 0x168c28382a5162d 0x6c0098463066a 0x6c130403b805e 0x6c04d846080cb)))) (q (q (q (w 0xee01d802f0026 0x369415b8bbf080d 0x9c418d85ad0016 0x5dc0e481c70382) (w 0x9545c9825104b6 0x182c231829b0a12 0x2bc00d800f0026 0x346a017c02f0076)) (q (w 0x10bc0058ba70506 0x182c28384e31ace 0x16b201dc02f0036 0x168c2818c170846) (w 0x6c305859111f6 0x22c290806e8117 0xec03f82831922 0x39b4017800f0002))) (q (q (w 0x3c01780010076 0x24e404d8e6c8003 0x13a000c01b0002 0x1394514403b9052) (w 0xbc000801b00df 0x158414189508003 0x6c037805680ff 0x19943d44057805e)) (q (w 0x158401d406f820e 0x203201dc02f0036 0x38a2045cc8f1c7e 0xee00080570076) (w 0x128458885651175 0xc0400d800f1246 0x34ba02bc02f001e 0x272a000c0010076)))))) (q (q (q (q (q (w 0x30fc005810d1caa 0x4c30582a10642 0x3e017800f0036 0x1e7c01dc17500c9) (w 0x401784ef0036 0x24600d809080cb 0x10242d9829b1305 0x1adc383845d0bd6)) (q (w 0x61c08382e90146 0x6c05280651716 0x24400780130032 0x6c32a40658002) (w 0xbc032809789de 0x19600080911d4a 0x19400d809b0751 0x3c76e40658002))) (q (q (w 0xbb2048c0650002 0x1941f6864f0fce 0x400780190122 0x2460328d2f0026) (w 0x1c1c22e825f0bd5 0x1ac05185090d6e 0x1ea475c8483020e 0x182c04887d7101a)) (q (w 0x4c03280190036 0xbc04b8001001e 0x34bc02b80651b86 0xec751400f80ca) (w 0x401784ef001e 0x4034802e8003 0x40098083003e 0x3e6b288408003)))) (q (q (q (w 0x2a6a009c0010cb5 0x46c583401b8002 0x4842448058803f 0x191c46384f907de) (w 0xe4c342868d1aa6 0x15cc3e6878d0f92 0x1f1c3de87d30f46 0x20dc5628186805f)) (q (w 0xcc24d88348077 0xc9c3a188970ec2 0x1ebc03b804302b6 0x40ae84a7158a) (w 0x102403d889c80af 0x27dc1ea84750746 0x225c23e848d0072 0xd407780fd0206))) (q (q (w 0xba42698a35126e 0x20ec5c581db051a 0x15cc02b8ea50f36 0x2e3a01ac00102ba) (w 0xec01a87dd158a 0xbe00d802f02ba 0xd614182f713b1 0x12dc1f283e30379)) (q (w 0xd404e810718fa 0x1c45b7841102ba 0xc4314889f1c8a 0x1f32017c1b3005e) (w 0xd60178573018a 0x314752808703b5 0xd601a815d005e 0xd406280051061))))) (q (q (q (q (w 0xca002c573005e 0x3604114875f0722 0x344c60a82c101de 0xe4c342818b0cee) (w 0x43d682e9051a 0xbe41587c50036 0x31201ac1b31d01 0x1f6c7438035005e)) (q (w 0x7c6f54005800a 0xbe000860c803f 0xa3449b8051112d 0x1f0458d87a91d72) (w 0x89a01ac0050366 0x8541b88221064a 0x6c01a40398632 0xee0008330806b))) (q (q (w 0xd600080350661 0x1401a81b31671 0x123413c8884800b 0xd603c868306b2) (w 0x23c21b844d0311 0x83c2ec8475106a 0xaec0d840578002 0x21cc2b2806d0c12)) (q (w 0xd4395820f00ae 0x76c26884d309aa 0x225419280ef112e 0x54449b87490646) (w 0xa2c02d80771cda 0x5740d987b71e1a 0xd62b780051e1e 0xd641fe8075054d)))) (q (q (q (w 0x2aac02b871f04fa 0x11f424680ef106a 0x1cf41918f23112e 0x1dc022857f146a) (w 0x1ea475c828d0086 0x20244018791101a 0x14940ae81b3006a 0x388c00080050036)) (q (w 0xd60028e05000a 0xd400281b308a1 0xd40d9809480af 0x1794068403580ae) (w 0x19c44989370c92 0x1401a890480af 0x112c5f240058076 0xe5c1d283690d4a))) (q (q (w 0x9cc01ac00116be 0x1a344638da280b3 0x1f1c38c83f50726 0x6c3e087d30f46) (w 0x29947358aa080b7 0xe4a032c72f0d0e 0x13943a98cc71196 0xc8c193860709a2)) (q (w 0x26b401940698ac2 0x13ea035c3e9198e 0x1ae560806b0f0e 0xba403b81b50589) (w 0x231c03584bf051a 0x1a1434686470316 0x1942b08069068a 0x1b62728aa080d7))))))))) (q (q (q (q (q (q (q (q (w 0x200439280791e5e 0x16c00d81b300d6 0x2d7c2b0898104e6 0x23ec550405b800a) (w 0x16c00285611502 0x32341668b3480b7 0x16c292406b8002 0x17641bc83fa80e3)) (q (w 0x29bc077889715ca 0x62c43682311a26 0x323434286890016 0x6cc0ef834709ca) (w 0x229203dc00100fa 0x167437a8673046e 0x85436c86610446 0x1024005800d06ba))) (q (q (w 0x30b46e484e5191a 0x6cc0a4815902ae 0x403e879d0a8e 0x2b945c1852e801b) (w 0x1764005823106f2 0x225c07784e5191a 0x1dc49b8a35112a 0x1edc786807b001a)) (q (w 0x3c3c002807d0516 0x6c2b780010a2a 0x1cf2006c07100b6 0xbbc690800b18c6) (w 0x7c44b407b85c6 0x1ea00fc80d0906 0x8bc00f857f1226 0x7e2ed880d1012)))) (q (q (q (w 0xe442728d9300d5 0x8a4077875b15ca 0x19dc60a8d130582 0x1ae000828d0316) (w 0x19b437789a10181 0x1974354822301be 0x3c8c30a84e50d22 0x30c13b827b0646)) (q (w 0x12240358685068e 0x1142bf889708fa 0x7c3d48eb9051a 0x20244018791101a) (w 0x151c2568515001a 0x388c038805b000a 0x284a006c03b00b6 0x41c529814907a2))) (q (q (w 0x1e9402888970906 0x1f743f4800503c6 0x16e000800d0fae 0xd8c23a842b0015) (w 0x42ec88731aa2 0x120c08380dc80d7 0x1e94055806b112e 0x16c1d783b103c6)) (q (w 0x1f743f480050366 0x1432c800d0fae 0x3600687d71b96 0x20cc02dc0ad1541) (w 0x6cc0f68b390ade 0x1b4751406b801a 0x372c002800d0366 0x24a006c06b0fae))))) (q (q (q (q (w 0x225c5c58ea5074e 0x2ae447d406b8366 0x342868d2b00d6 0x34736801b000a) (w 0x38fc045885280d7 0x6cc77b806a80e3 0xe244fe406b800a 0x143455c800116be)) (q (w 0x225c241809280f7 0x6c5c5807b0366 0x39b40c38ea51a56 0x16dc035800d000a) (w 0x345c7800d0366 0xb2c002c0010662 0x2fbc65f805880d7 0x45c25880c91e46))) (q (q (w 0x92c0d98dc31916 0x142c30685dd130e 0x2ed40368001000a 0x34bc03580050f96) (w 0x32fc74a4059800a 0xe5c4c085030982 0x3cd42b087ab006a 0x1ae00287ca806b)) (q (w 0x1946e18069099d 0x6cc01a82730506 0x9a402c8a25057e 0x92c2b08557094e) (w 0x1ac002850b130e 0x1428584a700da 0xa8a01ac0051a5e 0x19dc04c40598cba)))) (q (q (q (w 0x1471440658316 0x141764035806a 0x1d401c4035806a 0x29ec14b82e08073) (w 0x2712036c0010bae 0xe54000856115d2 0x2a8203ac5d50852 0x3ae2001cd2f0006)) (q (w 0x39d203dc2e91dba 0x21dc36985b30d1e 0x1ec51183e916b2 0x158400188970906) (w 0x1c5a001cd2f1b86 0x414347878b0072 0x1b4c289810701fe 0x2d6443b8a13142a))) (q (q (w 0xe62418a2307d2 0x1401a80130005 0x15402280c68007 0x6cc71a8a3b112e) (w 0x1464d80351916 0xc0b0806b02ba 0x1401a8c8b0026 0xe40a4817a8007)) (q (w 0x1d444b806f0906 0x370c02780690686 0x4c03d85611052 0x140358c8b1a5e) (w 0x38a400080350006 0xe00282ed000a 0xc0f680051b85 0x2bfa001c00505da)))))) (q (q (q (q (q (w 0x230c44b40058002 0xe60008b7e806b 0x1562b08a251301 0xb2411c821d0081) (w 0x1061468d1302ae 0x741e1829f15b1 0x13f427c840d0702 0x1ae43a800f08be)) (q (w 0x20c2037c2f50f5d 0x16542f340758096 0x164411485330592 0x1b1c5ac83e91922) (w 0x192c323886d0c3a 0x120c0838b4510ea 0x37c402e84fc80f7 0x5c1098639118e))) (q (q (w 0xb2400883230ce2 0x8a439e80b50a8a 0x9b413782070496 0x1cc40187911856) (w 0x12c241807b0ae6 0x56414681870366 0x2e2c08382810a6a 0x3a946958e6d05ea)) (q (w 0x43c5db4011895a 0x8e4035404b85ea 0x187447486c7007e 0x27fc325864710da) (w 0x1761468107168a 0xf2433888c71c81 0x1060ab81590082 0x5400b8e730591)))) (q (q (q (w 0x1cf42b883f6802b 0x202402080431426 0x540d981290f22 0x41c146851500ba) (w 0x148c4f88a52802b 0x14d4137826d0292 0x408382810c1a 0x5c00a8910802f)) (q (w 0x5628a805d00e6 0xa0410386dd0a69 0x120c406856f10a6 0x12c08380150e9a) (w 0x13f2008c8970022 0x38ec3dc8107085a 0xbd400887c10f46 0x9643294011912e))) (q (q (w 0xd6c0ac804d0622 0x7411c822b0cbe 0x3c01f845f043a 0x19e4436861d11d2) (w 0x27fc324864b0826 0xa340838b4510ea 0x1d0c1718b02801f 0x1e45d98a0f0e4a)) (q (w 0x200441b8e2307ce 0x1d82007c107001e 0x14d40a5874d040e 0x41c0078e230502) (w 0x443e3889700de 0x401d88c30a2a 0x1d041758046801f 0xf7c0ae8483040e))))) (q (q (q (q (w 0xbd414085351bda 0x362c5624011820e 0x2e2c3d48bb70f5a 0x19c01a401585ea) (w 0x40078e05002a 0xd42418020802f 0x40078015002e 0x4401a40178a4a)) (q (w 0x400b800f002a 0x230c1aa80a08023 0x5c14080111a56 0x400781b305ea) (w 0x82008c0010662 0xd40ae828d00ae 0x3c17a87af103e 0x443e380010022))) (q (q (w 0x3e0008aff0076 0x7641a9827f0335 0x15bc2b8873c8023 0x2b84724800b01aa) (w 0x39b407081e704fe 0x5600781b31c46 0x1ad44ae84f516c1 0x18a4008826b05c6)) (q (w 0x57417a809d0062 0xbd404e81070366 0x9fc70280310c52 0x542928e2301c2) (w 0x7645cf4011801e 0xcc4008800f002b 0x46714800f8002 0x2da00bc00f1a5d)))) (q (q (q (w 0x440d984b1067a 0x190a00ec00f002e 0x14d408388970092 0x3c0088281002e) (w 0x92c1f94021803a 0x41c05b8323004e 0x8430685d5112e 0x5c00782f5003a)) (q (w 0x5e00080110502 0x5c3d982f5175d 0x4200bc00f05ea 0x152008c017002a) (w 0x2dc02786a50b3e 0x158441482810c1a 0x3c3e540158002 0x2424651400f8022))) (q (q (w 0x26d465181110016 0x2e7c7144011895a 0x44b78e60802f 0x860448b98803b) (w 0x240a013c00114f9 0x30cc3084035801e 0x9e00081d1004e 0xfe68982e31981)) (q (w 0xf2008c5510021 0x10241fb84c90ae2 0x614008845d09fa 0x1ad4463807109a2) (w 0x9c077803f0ce2 0x183446188970a4a 0x400b8aff006a 0xec426540119c46))))))) (q (q (q (q (q (q (w 0x26000800902fa 0x68a008cb9f0021 0x2be451e875b09a2 0x15bc3c8880d0906) (w 0x33a013c41100c2 0x3bc1fb818d1dca 0x234619802103a6 0x4702800b0462)) (q (w 0x7429385b88043 0x240c70280270042 0x183428a8547001e 0x230c57f8525112e) (w 0x4400b8e230002 0x465cf8e6d173e 0x129c2cf833b0efd 0x56000860d002a))) (q (q (w 0x5400080110b25 0xcc469740158022 0x4400a80178002 0x417a8eee8023) (w 0x5617a800f0ede 0x3cb433f40118022 0x7639e80b501f6 0x1d240cf82eb0109)) (q (w 0x1b2c436801d0ade 0x328448884fd0d8e 0x149457f88c3112e 0xfdc10582f51c52) (w 0x40088035041a 0xec714401d9c46 0x86087801d803a 0x40ea40279a5e)))) (q (q (q (w 0xf600081d6806b 0x74a01fc00103a1 0x461a40418002 0x11e0008af48087) (w 0x3352024c0011889 0x46bc404b8002 0x15e0008e0a809f 0x339202ec0010191)) (q (w 0x472740678002 0x1be0008e6e80d7 0x10d2038c0011ae1 0x451340738002) (w 0x1ee00085ae80f3 0x3222041c001168d 0x45c040858002 0x22e0008a7a810f))) (q (q (w 0xaf2047c0010385 0x444040918002 0x25600082b88127 0x24fa000c001023d) (w 0x2d22007c00f0042 0x19c433988c71a7a 0xb8c6958deb182a 0x3244114833b1236)) (q (w 0x82c01d85730502 0x8403a8011001e 0x3e00e8d27004e 0x74007810f1d49) (w 0x3c45cf8e22801f 0x3e00781d90342 0x141a008c10b007d 0x5200ec5011b7a))))) (q (q (q (q (w 0x3d4017400f801e 0x3c001893c802b 0x31fc43084fc8043 0x321401a8203040a) (w 0x1a14363834704e6 0xfe00782ec804f 0x19dc18580691b85 0x92c1c9807f0d0a)) (q (w 0xbc2ef8031130e 0xfc28584a7057e 0x322c3e5828d1c52 0x120c6ae8b5880d3) (w 0x1a344638dc300eb 0x158401f82e90726 0x38a401785d50032 0x42034c2bf00d2))) (q (q (w 0x1fe005801182ca 0xb5404180431b62 0xfc6e181d903fe 0x847148ac700d2) (w 0x2de201fcc8b057e 0x20c00580118022 0x1fa034c1d90086 0x10c005407f8086)) (q (w 0x144c28785988087 0x142c05c803e812f 0x142c71484a71c52 0x20e10480828133) (w 0xfe01f80990125 0x1e243be848300c5 0x207c02f882a80c7 0x23c101807e80bf)))) (q (q (q (w 0x266028803e80ff 0x3cb4005807b033d 0x11443b86c700fa 0x2444174848316b2) (w 0x5ac00083f71c46 0x3415f890500c6 0xf204dc00f007e 0xd24046814901de)) (q (w 0x22543b4800b00ee 0x2444174804500fa 0x18c004809b1c46 0xafc2928019120a) (w 0x1de007803f001a 0x2c0a48065004d 0x388c044804f0002 0x6030891105d2))) (q (q (w 0x29b4192836d0485 0x21b4061834716c6 0x1b1c365868f11de 0x41fb8b590da6) (w 0x120c022879d1012 0x1454711891105d2 0x1dc02f8063051a 0x342928019120a)) (q (w 0x615f803f001e 0x244424180450329 0x17c20880011c46 0x3c00c890500ee) (w 0x240a000c099057e 0x9e007803f001a 0x9c00780231c45 0x1d2000c03f0002)))))) (q (q (q (q (q (w 0x8e2b083931192 0x8c013c0510031 0xafc3c488d90047 0x11602d877d0ee6) (w 0x198c06f82251a9d 0x11202dc2150cc2 0x4007803f001a 0x8e15f8022801b)) (q (w 0x1f1c3e987bd087e 0x4007803f057e 0x13447a0877e808b 0x14400c8aa1067e) (w 0x1fc4de405f857e 0x17e3f482bf00be 0x8f4026803701bd 0x40460a85ed0646))) (q (q (w 0x188c436877f0212 0x1b2c2d98f2d0ce6 0x13e42d286d30d8e 0x64550848309a2) (w 0xa3428a82bf00a2 0x42c06b40378f1e 0x242ad800b097a 0x52410f824b00f6)) (q (w 0xaac15b830d0616 0x1622004c00f0646 0x22f44c388b31586 0x1f6c280853311f6) (w 0x16cc2cd85990bce 0x21b4004877f072e 0x1b1c36586230e06 0x120c26884f90da6)))) (q (q (q (w 0xbc02880191542 0xfc15f800f0ac2 0x17c01b89bd051a 0xfc15f87e90fba) (w 0x340228001001e 0x207c00e8a988013 0x6427284e90e06 0x1440118aa10d0a)) (q (w 0xde17482bf0726 0x134084810100b5 0x62c33b83270692 0x1a1400c87970ec2) (w 0xafc1c980510046 0xba414685150a8e 0x114000803f006e 0x188400e40238012))) (q (q (w 0x211c4158a9907d2 0xcc26884e509d2 0x145401789731542 0x1c0c02680f2803b) (w 0x1a1408481010cee 0xc9c14683430692 0x203456d8980806f 0x1cbc2b0883716be)) (q (w 0x29dc467892e809b 0x25f4041804d1056 0x25cc55084d1006e 0x1e8428a8547005e) (w 0x20dc00e876d064e 0xfc02280090046 0x2e72004c00d0002 0xdd4141807115c2))))) (q (q (q (q (w 0x760ec808500d2 0x745bc808303f5 0x401f800f0012 0xec01f4001801a) (w 0x239416340018002 0xfc00280008013 0xdd2006ce6d0003 0x2240ec8c410022)) (q (w 0x18404280428023 0x76472c872b03ea 0x40078b8e803b 0xde0008d2a8047) (w 0x40078003127d 0x10e0008d2e807f 0x231c5a48c2516b1 0x8a460a86710ce6))) (q (q (w 0xdc000800d1922 0x37a022c02305d2 0x8f41c283c300b2 0x25c2da84f916b2) (w 0x21b44638b49114a 0x1a34347818b0e06 0x9cc1a386850d12 0x145414683a7008a)) (q (w 0xdc0218ea505d2 0xafc01380010046 0x8e00081870086 0x4b4047808316f1) (w 0x32c4d4802b0016 0xc400880350082 0x3c01f802303b2 0x460068001057e)))) (q (q (q (w 0x460088001002d 0x171460a82e31af9 0x14e428680250452 0x3ec0048eec802f) (w 0x1d02004c7c70e6e 0x5c52d86711d16 0x159c24a80190012 0xc043c9844f12e2)) (q (w 0x35f423e838f05c6 0xdac2e28ad114c6 0x143401285290452 0x14e42e68001057e) (w 0x10c01d800d0022 0x1dba004c0150003 0x240a006c0010036 0x2eda008c00f0006))) (q (q (w 0x5600080110072 0x3c3f2823f0f49 0x45db40178002 0x7e2b7801e8047) (w 0x38a4093822f160d 0x7c71440258bba 0x5e0118017001e 0x7e2868f431c51)) (q (w 0x16e40058b091c51 0x5c42980610116 0x540118025003e 0x1e200bc0230072) (w 0x5c711401f8226 0x5c0098022802f 0x5e0008bb48027 0x7ea011c12300d9)))))))) (q (q (q (q (q (w 0x15c00f8071173a 0x13c005401f83b2 0x3c00f402580d6 0x4009809d0022) (w 0x3c2b78e828023 0x1d22008c0110026 0x2043b4808703e2 0x76402b800b004a)) (q (w 0x1f943c2801d00c2 0x27400780030022 0xb3a008c0010026 0xbec0338087008e) (w 0x2540fd401d8ba2 0x760ec8057003a 0x1bc0b382fb19cd 0x745bc83750096))) (q (q (w 0x2742e881d9001e 0x4c00880150002 0x3c001800c8003 0xe400b40038042) (w 0xe00180050006 0x2c01e8179094d 0x8b42858e490e1a 0xc044826f002e)) (q (w 0xf2006c0010506 0x95c4d9802f05ae 0xa0c00b800d04de 0x40018d590112) (w 0x1c341dc803c801b 0x261c134805504ca 0xc2b084a7117a 0x34004850b0002)))) (q (q (q (w 0x27a000cd2f0006 0x2c242dc800b023a 0x27a006c22f0006 0x342868f43024e) (w 0x600080030012 0x322c6e1802300b9 0xe0018001002e 0x24c00180010075)) (q (w 0xabc63540018002 0x2614c80008007 0x2006c29b0001 0x944000400f866a) (w 0x4e0c180008023 0x200ac1810001 0x5b4000401782e2 0x7e18d8000803b))) (q (q (w 0x2010c24f0001 0xc5c00040238626 0x9e61e8000804b 0x2015c88b0001) (w 0x3454000402f8092 0xd668880008063 0x201bcd9d0001 0x3b4400040399726)) (q (w 0xfe7698000807b 0x2020caaf0001 0x2ec00040439a82 0x11e5738000808b) (w 0x2024c9150001 0xb400040298052 0x12e0488000805b 0x34ba000cd6b0001))))) (q (q (q (w 0x142c01f404d8022 0x3c00f403f9c52 0x34bc026803f001a 0xed40178072801b) (w 0x865af8021001e 0x102017c5610079 0x293c25f403d85d2 0x12c006403f8372)) (q (w 0xe601c8e6c8083 0xe400880230005 0x14ec1bb4003808e 0x1b4c71f894a8073) (w 0x2e3c1748305126e 0x2e2c0c38295020e 0x12411880390066 0x305c004860309a2))) (w 0x14400c8021055e 0x442868003001a 0xc401182890082 0x13)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1286291),(1,1966234),(2,2040039),(4,74960116201152247143227424),(6,230),(7,189),(8,1925291),(9,14698111115),(10,14698111123),(11,10537361547),(12,14362787926),(13,1892535),(14,10537361555),(15,12617924778),(18,12684976283),(19,12617908394),(20,1058472915824156810),(21,15771943054),(22,15503450227),(23,16175161514),(25,16174874781),(26,120408335794331),(27,10537361542),(28,8892371099300230643847),(29,1892466),(30,11806974619611361108000),(31,86444911365854993513177114),(32,193),(33,8043627186336402997391),(34,129208119599239),(35,1392794),(36,11476811910),(37,1892545),(40,1892567),(41,69955653855569445169670854628402978838),(195,16644915320),(646,15705333875),(724,1053962170041901149),(803,3383583),(1103,105563720646689),(1154,16107700288),(1160,16644964472),(1171,3416411),(1175,12765664863547799822362),(1183,15704768542),(1225,11843354666614263267366),(1319,10551929453568162258970),(1355,96768433021074),(1392,127005405356167),(1401,1855518784363036704),(1426,1117012560395837527),(1477,15704965174),(1479,15705047104),(1487,16174817440),(1499,16107618358),(1801,132505849626812),(1846,1966314),(1873,105563720744993),(1874,1917024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456618 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0xa0c57080010091 0x7645cf8ea3113e 0x11c001800d0012 0x39b2000c00d0076) (w 0xe470940038022 0x3400a80490462 0x442868001004a 0x24bc59240098006)) (q (w 0x19243258053124e 0xe2010ca4f020e 0x7401980490462 0x16a40104023801a) (w 0x12c00c8b8b1d4a 0x3402880230292 0x4008850d0006 0x26008893f0012))) (q (q (w 0x741418ae10091 0x7645cf8ea3113e 0x400680030012 0x2a001c00d0076) (w 0x260008013002a 0xd4005c04b050d 0x3400180450002 0x264c01e40098012)) (q (w 0x8a45db8911120a 0x7c02182890056 0xdc004804b001e 0x2600680010006) (w 0x1c022800b152d 0xc000800d0012 0xc01780079cda 0x2e00780268013)))) (q (q (q (w 0x61c32382e915e5 0x2e3c49f803f1716 0x14413982830032 0x40a4804b0016) (w 0x240068003000e 0x2a5c0148286800f 0x104006801d002e 0xc00080411d46)) (q (w 0x2a5a004ce6d000e 0x227c7518283003a 0x1c0ec8009173e 0x3400d80030002) (w 0xea000c00d000a 0x800d005a 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  intro h55 h59 h87 h90 h95 h97 h103 h112 h125 h126 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456618 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4105 u103 103) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,Z797,Z2053,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z328,(R u87 Z1217 87),Z2228,Z3602⟩,⟨Z528,(R u90 Z1436 90),Z2488,Z3860⟩,⟨Z663,(R u34 Z1800 34),(R Z2885 u64 64),Z3975⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4125,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 (R u1 Z838 1) 18),Z2094,Z3337⟩,⟨Z391,Z1274,Z2269,Z3651⟩,⟨Z554,(R (R Z1499 u95 95) u125 125),Z2624,Z3907⟩,⟨Z702,Z1852,Z2941,Z4013⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4149,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z982 18),(R u34 Z2132 34),Z3452⟩,⟨(R u1 Z426 1),(R Z1362 u31 31),Z2311,Z3739⟩,⟨Z614,Z1606,(R (R Z2696 u84 84) u114 114),Z3930⟩,⟨Z754,(R u34 Z1912 34),(R u126 (R u90 Z2998 90) 126),(R Z4053 u103 103)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1093 18),(R (R Z2196 u47 47) u59 59),Z3505⟩,⟨(R (R Z484 u2 2) u26 26),(R Z1393 u95 95),(R u126 Z2363 126),Z3820⟩,⟨Z638,(R u34 (R Z1729 u2 2) 34),(R u126 Z2781 126),(R Z3952 u112 112)⟩,⟨Z781,(R u55 Z1968 55),Z3071,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4110 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,Z808,Z2064,(R u126 (R Z3228 u125 125) 126)⟩,⟨(R u87 Z334 87),Z1235,Z2235,Z3616⟩,⟨Z532,Z1453,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3866⟩,⟨Z667,(R u34 Z1814 34),Z2904,Z3979⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4130,(R u65 Z127 65),(R u65 Z127 65)⟩,Z917,Z2102,Z3384⟩,⟨Z403,(R u90 (R u82 Z1316 82) 90),(R Z2274 u112 112),Z3697⟩,⟨Z558,Z1508,(R Z2641 u119 119),Z3913⟩,⟨Z718,Z1867,(R Z2959 u125 125),(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4156,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z986 18),(R u98 Z2148 98),Z3462⟩,⟨(R u65 Z441 65),(R (R Z1367 u31 31) u59 59),(R Z2325 u125 125),Z3759⟩,⟨Z618,Z1649,(R u55 Z2712 55),Z3936⟩,⟨Z765,(R u98 Z1932 98),(R u126 (R u90 Z3010 90) 126),Z4057⟩⟩,⟨⟨Z262,(R u87 Z1167 87),Z2204,Z3560⟩,⟨(R u90 Z497 90),Z1401,(R u126 Z2375 126),Z3829⟩,⟨Z647,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2802 u86 86) u114 114),Z3957⟩,⟨Z785,Z2011,(R (R Z3093 u59 59) u64 64),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4115 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,Z815,Z2076,Z3318⟩,⟨Z353,(R Z1260 u26 26),Z2242,Z3620⟩,⟨Z543,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3895⟩,⟨Z671,(R u98 Z1828 98),(R (R Z2910 u119 119) u128 128),(R Z3993 u103 103)⟩⟩,⟨⟨⟨Z139,(R Z4136 u112 112),Z139,Z139⟩,(R u87 Z962 87),(R Z2111 u97 97),Z3412⟩,⟨(R u1 Z408 1),(R u90 (R u82 Z1325 82) 90),(R (R Z2297 u47 47) u61 61),Z3718⟩,⟨Z575,(R u126 Z1530 126),(R Z2646 u119 119),Z3918⟩,⟨Z723,Z1898,(R Z2964 u125 125),Z4042⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4162,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u87 Z1064 87),(R u98 Z2157 98),Z3467⟩,⟨(R u65 Z449 65),Z1377,Z2329,Z3763⟩,⟨Z626,(R (R Z1656 u95 95) u128 128),Z2733,Z3941⟩,⟨(R Z773 u95 95),(R u98 Z1943 98),(R u127 Z3051 127),Z4062⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R (R u87 Z1181 87) u95 95) u119 119),Z2217,Z3578⟩,⟨Z513,Z1414,(R u127 Z2427 127),Z3837⟩,⟨Z652,Z1764,(R u63 (R u55 Z2817 55) 63),Z3965⟩,⟨Z789,Z2018,(R Z3118 u128 128),(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4120,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z827 u112 112),Z2088,Z3327⟩,⟨Z378,(R u90 Z1267 90),Z2257,Z3639⟩,⟨Z547,Z1490,(R u55 Z2601 55),Z3902⟩,⟨Z692,(R u98 Z1838 98),(R (R Z2934 u59 59) u61 61),Z4005⟩⟩,⟨⟨⟨Z185,Z4141,Z185,Z185⟩,(R u18 Z972 18),(R u34 Z2119 34),Z3437⟩,⟨(R u1 Z417 1),(R u90 (R u82 Z1332 82) 90),Z2303,Z3730⟩,⟨Z599,(R u90 Z1538 90),Z2678,Z3925⟩,⟨(R (R Z748 u31 31) u47 47),Z1905,(R (R Z2991 u26 26) u62 62),Z4047⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1081 18),Z2170,Z3495⟩,⟨Z459,(R Z1388 u95 95),Z2342,Z3774⟩,⟨Z632,(R u34 (R u1 Z1666 1) 34),(R (R Z2748 u119 119) u125 125),Z3947⟩,⟨Z777,Z1955,(R u127 Z3061 127),Z4068⟩⟩,⟨⟨Z309,Z1199,Z2221,Z3591⟩,⟨Z519,(R u90 Z1424 90),(R (R Z2458 u47 47) u64 64),Z3848⟩,⟨Z657,Z1792,Z2859,Z3970⟩,⟨Z793,Z2026,(R Z3123 u128 128),Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4106 u103 103),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z804,Z2056,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨(R u87 Z329 87),(R u87 Z1218 87),Z2229,Z3613⟩,⟨Z529,Z1439,Z2499,Z3861⟩,⟨Z664,(R u34 Z1810 34),Z2897,Z3976⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4127,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 (R u1 Z840 1) 18),Z2096,Z3339⟩,⟨Z397,Z1277,(R Z2270 u112 112),Z3661⟩,⟨Z555,Z1500,Z2629,Z3908⟩,⟨Z705,Z1854,Z2942,Z4034⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4153,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z983 18),(R u34 Z2135 34),Z3456⟩,⟨(R u65 Z434 65),(R (R Z1363 u31 31) u59 59),Z2315,Z3741⟩,⟨Z615,(R (R Z1629 u31 31) u64 64),(R (R Z2697 u84 84) u114 114),(R Z3931 u112 112)⟩,⟨Z757,(R u34 Z1916 34),(R u126 Z3003 126),Z4054⟩⟩,⟨⟨(R u65 Z238 65),(R u87 Z1156 87),Z2197,Z3524⟩,⟨Z486,Z1394,Z2364,Z3823⟩,⟨Z643,(R u98 Z1735 98),Z2782,Z3953⟩,⟨Z782,(R u55 Z1970 55),Z3086,Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z4111 u103 103),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z809,Z2065,(R u127 Z3258 127)⟩,⟨(R u87 Z340 87),Z1247,Z2236,Z3617⟩,⟨Z539,(R (R Z1469 u31 31) u61 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3868⟩,⟨Z668,(R u34 Z1815 34),(R (R Z2906 u119 119) u128 128),Z3983⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4131,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z940 u23 23),Z2103,Z3385⟩,⟨Z404,(R u90 (R u82 Z1319 82) 90),(R Z2275 u112 112),Z3703⟩,⟨Z560,(R (R Z1525 u26 26) u62 62),(R Z2642 u119 119),Z3914⟩,⟨Z719,Z1872,(R Z2960 u125 125),Z4039⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4158,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1023,(R u98 Z2151 98),Z3463⟩,⟨(R u65 Z443 65),Z1370,(R Z2326 u125 125),Z3760⟩,⟨Z621,(R Z1653 u95 95),(R u55 Z2713 55),Z3937⟩,⟨Z768,(R u98 Z1936 98),(R u127 Z3045 127),Z4059⟩⟩,⟨⟨Z275,(R (R (R u87 Z1177 87) u95 95) u119 119),Z2205,Z3572⟩,⟨Z498,Z1404,(R Z2377 u112 112),Z3830⟩,⟨Z648,Z1746,(R u63 (R u55 Z2808 55) 63),Z3958⟩,⟨Z786,Z2013,(R (R Z3094 u59 59) u64 64),(R Z4079 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4116,(R u1 Z99 1),(R u1 Z99 1)⟩,Z817,Z2080,Z3319⟩,⟨Z363,(R u90 Z1262 90),Z2247,Z3632⟩,⟨Z544,Z1478,(R u34 (R u18 Z2561 18) 34),Z3896⟩,⟨Z678,(R u98 Z1829 98),Z2912,Z3995⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4137 u112 112),(R Z165 u2 2),(R Z165 u2 2)⟩,Z963,(R Z2112 u97 97),Z3417⟩,⟨(R u1 Z411 1),(R u90 (R u82 Z1328 82) 90),(R (R Z2299 u47 47) u61 61),Z3719⟩,⟨Z581,(R u90 Z1532 90),Z2647,Z3919⟩,⟨Z724,(R (R Z1900 u97 97) u103 103),Z2965,Z4044⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4163,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u87 Z1065 87),(R u98 Z2160 98),Z3488⟩,⟨(R u65 Z450 65),Z1381,Z2330,Z3764⟩,⟨Z627,(R (R Z1657 u95 95) u128 128),Z2736,Z3944⟩,⟨(R Z774 u95 95),(R u98 Z1944 98),(R u127 Z3055 127),Z4063⟩⟩,⟨⟨Z300,Z1182,Z2218,Z3579⟩,⟨Z515,(R Z1420 u26 26),(R (R Z2430 u103 103) u112 112),Z3840⟩,⟨Z653,Z1769,(R u63 (R u55 Z2820 55) 63),Z3966⟩,⟨Z790,Z2019,(R Z3119 u128 128),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4121,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z829 u112 112),Z2089,Z3328⟩,⟨Z379,(R u90 Z1268 90),Z2258,Z3641⟩,⟨Z548,(R (R Z1495 u95 95) u125 125),Z2604,Z3903⟩,⟨Z694,(R u98 Z1839 98),(R (R Z2935 u59 59) u61 61),Z4007⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4143,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R u18 Z973 18),(R u34 Z2122 34),Z3439⟩,⟨(R u1 Z420 1),(R u90 (R u82 Z1334 82) 90),Z2306,Z3733⟩,⟨Z606,(R u126 (R u90 Z1539 90) 126),Z2679,Z3926⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1906 34),(R u126 Z2992 126),Z4048⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1082 18),(R (R Z2191 u47 47) u59 59),Z3496⟩,⟨Z460,(R Z1389 u95 95),Z2344,Z3793⟩,⟨Z633,(R u34 (R u1 Z1668 1) 34),(R (R Z2750 u119 119) u125 125),(R Z3949 u103 103)⟩,⟨Z778,(R u55 Z1961 55),(R u127 Z3062 127),Z4069⟩⟩,⟨⟨Z315,Z1200,Z2222,Z3593⟩,⟨Z522,Z1430,(R (R Z2459 u47 47) u64 64),Z3849⟩,⟨Z658,(R (R Z1794 u97 97) u103 103),(R u55 Z2865 55),Z3971⟩,⟨Z794,Z2029,(R u126 Z3220 126),Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4108 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,Z805,(R (R Z2058 u103 103) u112 112),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨Z331,Z1228,Z2230,Z3614⟩,⟨Z530,(R Z1445 u84 84),Z2511,Z3863⟩,⟨Z665,(R u34 Z1811 34),Z2898,Z3977⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4128,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z890 18),Z2097,Z3341⟩,⟨Z400,Z1280,(R Z2271 u112 112),Z3670⟩,⟨Z556,Z1502,Z2630,(R Z3909 u112 112)⟩,⟨Z706,Z1860,Z2953,Z4035⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4154,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z984 18),(R u34 Z2137 34),Z3458⟩,⟨(R u65 Z437 65),(R (R Z1364 u31 31) u59 59),Z2317,Z3756⟩,⟨Z616,(R (R Z1630 u31 31) u64 64),(R (R Z2699 u84 84) u114 114),Z3934⟩,⟨Z759,(R u34 Z1918 34),(R u126 (R u90 Z3004 90) 126),Z4055⟩⟩,⟨⟨(R u65 Z239 65),(R u87 Z1158 87),Z2200,Z3525⟩,⟨(R u90 Z488 90),Z1399,(R u126 Z2365 126),Z3824⟩,⟨Z645,(R u98 Z1736 98),(R u126 Z2787 126),Z3955⟩,⟨Z783,(R u55 Z1974 55),Z3087,Z4075⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4112 u103 103),Z88,Z88⟩,Z811,Z2067,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨(R u87 Z343 87),Z1248,Z2240,Z3618⟩,⟨Z541,(R (R Z1470 u31 31) u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3875⟩,⟨Z669,(R u98 Z1826 98),(R (R Z2907 u119 119) u128 128),Z3985⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4133 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u87 Z960 87),Z2106,Z3395⟩,⟨Z405,(R u90 (R u82 Z1322 82) 90),Z2276,Z3706⟩,⟨Z562,(R u90 Z1527 90),(R Z2643 u119 119),Z3915⟩,⟨Z720,Z1875,(R Z2961 u125 125),Z4040⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4159,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1046 u23 23),(R u98 Z2152 98),Z3464⟩,⟨(R u65 Z446 65),Z1371,(R Z2327 u125 125),Z3761⟩,⟨Z622,(R (R Z1654 u95 95) u128 128),(R u55 Z2716 55),Z3938⟩,⟨(R Z771 u95 95),(R u98 Z1937 98),(R u127 Z3049 127),Z4060⟩⟩,⟨⟨Z288,(R (R (R u87 Z1179 87) u95 95) u119 119),Z2209,Z3574⟩,⟨(R u90 Z501 90),Z1412,(R u127 Z2420 127),Z3833⟩,⟨Z650,Z1751,(R u63 (R u55 Z2811 55) 63),Z3959⟩,⟨Z787,Z2015,(R (R Z3096 u59 59) u64 64),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4118,(R u1 Z100 1),(R u1 Z100 1)⟩,Z820,Z2083,Z3321⟩,⟨Z369,(R u90 Z1264 90),Z2252,Z3633⟩,⟨Z545,Z1479,Z2594,Z3897⟩,⟨Z679,(R u98 Z1836 98),Z2922,Z3997⟩⟩,⟨⟨⟨Z172,(R Z4138 u112 112),Z172,Z172⟩,(R (R Z967 u81 81) u84 84),(R Z2114 u97 97),Z3418⟩,⟨(R u1 Z414 1),(R u90 (R u82 Z1329 82) 90),(R (R Z2300 u47 47) u61 61),Z3722⟩,⟨Z588,(R u126 (R u90 Z1533 90) 126),Z2670,Z3923⟩,⟨Z735,(R (R Z1901 u97 97) u103 103),Z2968,Z4045⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4165,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1069,(R u98 Z2161 98),Z3489⟩,⟨(R u65 Z452 65),Z1382,Z2331,Z3765⟩,⟨Z628,(R Z1658 u128 128),Z2745,Z3945⟩,⟨(R Z775 u95 95),(R u98 Z1948 98),(R u127 Z3056 127),Z4065⟩⟩,⟨⟨Z302,Z1196,Z2219,Z3582⟩,⟨Z516,(R u90 Z1421 90),Z2448,Z3841⟩,⟨Z654,Z1780,(R u63 (R u55 Z2823 55) 63),Z3967⟩,⟨Z791,Z2020,(R Z3120 u128 128),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4122,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 (R u1 Z833 1) 18),Z2091,Z3333⟩,⟨Z383,(R u90 Z1271 90),Z2259,Z3642⟩,⟨Z550,(R (R Z1496 u95 95) u125 125),(R u55 Z2613 55),Z3904⟩,⟨Z695,(R u98 Z1840 98),(R (R Z2938 u59 59) u61 61),Z4009⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4145,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R u18 Z974 18),(R u34 Z2125 34),Z3445⟩,⟨(R u1 Z423 1),(R u90 Z1337 90),Z2307,Z3735⟩,⟨Z612,(R u126 Z1542 126),Z2681,(R Z3928 u103 103)⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1910 34),(R u90 Z2995 90),Z4050⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1087 18),(R (R Z2193 u47 47) u59 59),Z3498⟩,⟨Z472,(R Z1390 u95 95),(R u126 Z2361 126),Z3794⟩,⟨Z634,(R u34 (R u1 Z1669 1) 34),(R (R Z2752 u119 119) u125 125),Z3950⟩,⟨Z779,(R u55 Z1964 55),(R u127 Z3063 127),(R Z4070 u112 112)⟩⟩,⟨⟨Z318,Z1202,Z2223,Z3595⟩,⟨Z524,(R u90 Z1432 90),(R (R Z2460 u47 47) u64 64),Z3854⟩,⟨Z659,(R (R Z1795 u97 97) u103 103),(R u55 Z2866 55),(R Z3972 u112 112)⟩,⟨Z795,Z2031,(R u126 Z3222 126),(R Z4103 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4109 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,Z806,(R (R Z2059 u103 103) u112 112),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨(R u87 Z332 87),(R (R Z1234 u84 84) u86 86),Z2233,Z3615⟩,⟨Z531,Z1447,Z2525,Z3864⟩,⟨Z666,(R u34 Z1812 34),Z2901,Z3978⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4129,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R u18 (R Z900 u2 2) 18) u26 26),Z2100,Z3351⟩,⟨Z401,(R Z1287 u81 81),(R Z2272 u112 112),Z3690⟩,⟨Z557,Z1503,Z2635,Z3912⟩,⟨Z713,Z1866,Z2958,Z4036⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4155,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z985 18),(R u98 Z2145 98),Z3460⟩,⟨(R u65 Z440 65),(R (R Z1366 u31 31) u59 59),(R Z2323 u125 125),Z3758⟩,⟨Z617,(R (R Z1631 u31 31) u64 64),Z2700,Z3935⟩,⟨Z763,(R u34 Z1923 34),(R u90 Z3007 90),(R Z4056 u112 112)⟩⟩,⟨⟨Z244,(R u87 Z1161 87),Z2201,Z3553⟩,⟨Z489,Z1400,(R u126 Z2374 126),Z3825⟩,⟨Z646,(R u98 Z1739 98),(R u126 Z2793 126),Z3956⟩,⟨Z784,(R u55 Z1977 55),(R (R Z3092 u59 59) u64 64),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4114,(R u1 Z89 1),(R u1 Z89 1)⟩,Z814,Z2070,Z3317⟩,⟨(R Z348 u103 103),Z1251,Z2241,Z3619⟩,⟨Z542,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨Z670,(R u98 Z1827 98),(R (R Z2909 u119 119) u128 128),Z3987⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4135 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u87 Z961 87),Z2109,Z3399⟩,⟨Z406,(R u90 (R u82 Z1323 82) 90),Z2285,Z3716⟩,⟨Z565,Z1529,(R Z2645 u119 119),Z3916⟩,⟨Z721,Z1886,(R Z2963 u125 125),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4160,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u87 Z1063 87),(R u98 Z2154 98),Z3465⟩,⟨(R u65 Z447 65),Z1375,(R Z2328 u125 125),Z3762⟩,⟨Z625,(R (R Z1655 u95 95) u128 128),Z2732,Z3940⟩,⟨Z772,(R u98 Z1942 98),(R u127 Z3050 127),Z4061⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R (R u87 Z1180 87) u95 95) u119 119),Z2214,Z3575⟩,⟨Z512,Z1413,(R u127 Z2424 127),Z3835⟩,⟨Z651,Z1763,(R u63 (R u55 Z2814 55) 63),Z3964⟩,⟨Z788,Z2016,Z3111,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4119,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z825 u112 112),Z2086,Z3325⟩,⟨Z377,(R u90 Z1265 90),Z2253,Z3637⟩,⟨Z546,Z1481,(R u55 Z2600 55),Z3901⟩,⟨Z681,(R u98 Z1837 98),(R (R Z2933 u59 59) u61 61),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z174,(R Z4139 u112 112),Z174,Z174⟩,(R u18 Z971 18),(R Z2115 u97 97),Z3432⟩,⟨(R u1 Z415 1),(R u90 (R u82 Z1331 82) 90),(R (R Z2302 u47 47) u61 61),Z3724⟩,⟨Z590,(R u126 Z1536 126),Z2671,Z3924⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1904 u97 97) u103 103),(R (R Z2990 u26 26) u62 62),Z4046⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1074 u81 81) u86 86),Z2166,Z3493⟩,⟨Z455,Z1387,Z2333,Z3773⟩,⟨Z630,(R u34 (R u1 Z1663 1) 34),(R (R Z2747 u119 119) u125 125),Z3946⟩,⟨(R Z776 u95 95),(R u98 Z1949 98),(R u127 Z3057 127),(R Z4067 u103 103)⟩⟩,⟨⟨Z305,Z1197,Z2220,Z3589⟩,⟨Z518,(R u90 Z1423 90),(R (R Z2456 u47 47) u64 64),Z3847⟩,⟨Z656,Z1782,(R u55 (R Z2829 u23 23) 55),(R Z3969 u103 103)⟩,⟨Z792,Z2021,(R Z3122 u128 128),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4124 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 (R u1 Z836 1) 18),Z2093,Z3335⟩,⟨Z384,Z1273,Z2265,Z3644⟩,⟨Z551,(R (R Z1497 u95 95) u125 125),Z2623,(R Z3906 u103 103)⟩,⟨Z701,(R u98 Z1841 98),Z2940,Z4011⟩⟩,⟨⟨⟨Z194,Z4147,Z194,Z194⟩,(R u18 Z981 18),(R u34 Z2131 34),Z3451⟩,⟨(R u1 Z424 1),Z1341,Z2309,Z3737⟩,⟨Z613,(R u126 (R u90 Z1545 90) 126),Z2690,Z3929⟩,⟨Z752,(R u34 Z1911 34),(R u126 Z2997 126),Z4051⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1088 18),(R (R Z2195 u47 47) u59 59),Z3500⟩,⟨(R (R Z483 u2 2) u26 26),(R Z1392 u95 95),Z2362,Z3799⟩,⟨Z637,(R u34 Z1719 34),Z2753,Z3951⟩,⟨Z780,Z1965,Z3068,Z4071⟩⟩,⟨⟨(R Z323 u23 23),(R u87 Z1216 87),Z2224,Z3596⟩,⟨Z525,(R u90 Z1433 90),(R Z2461 u64 64),Z3858⟩,⟨Z660,Z1799,(R u55 Z2869 55),Z3973⟩,⟨Z796,Z2034,(R u126 Z3223 126),(R Z4104 u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
