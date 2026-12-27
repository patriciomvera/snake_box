import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2394391 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 7046897705) (lf 1540278906820018198) (lf 3228021)) (node (lf 113809185431687) (lf 100617462112403) (lf 15571148998) (lf 136355548954736)) (node (lf 84023517546404981246148614) (lf 14228750536) (lf 66528305946681) (lf 84023517546404981246148614)) (node (lf 8117414155484147122316) (lf 43435743043599) (lf 3522871) (lf 8117414155484147122316))) (node (node (lf 13355901063) (lf 11678351531) (lf 66526426882121) (lf 3539327)) (node (lf 88520417992841) (lf 16443154581) (lf 136905372803241) (lf 88520417992841)) (node (lf 118209782145159) (lf 127008023044231) (lf 2007261) (lf 118209782145159)) (node (lf 18144022470681) (lf 5436465169) (lf 3342663) (lf 18144022470681))) (node (node (lf 11476787339) (lf 8707709976289488486540) (lf 6241804363) (lf 131951596797976)) (node (lf 1204243) (lf 66524279136309) (lf 132507057627309) (lf 1204243)) (node (lf 7969822190145161576596) (lf 15638143177) (lf 3350935) (lf 7969822190145161576596)) (node (lf 88521290481808) (lf 1728595) (lf 3490139) (lf 88521290481808))) (node (node (lf 25839664226311) (lf 62125695688721) (lf 6241853473) (lf 1490998)) (node (lf 810733705035423890) (lf 4093992987) (lf 132506722107568) (lf 810733705035423890)) (node (lf 221195) (lf 6241755211) (lf 3178789) (lf 221195)) (node (lf 10847144907794660253702) (lf 7852499029) (lf 3457387) (lf 10847144907794660253702)))) (node (node (node (lf 9799024774) (lf 15637749927) (lf 118211661586583) (lf 3252619)) (node (lf 96217938911371) (lf 7852171315) (lf 1908841) (lf 96217938911371)) (node (lf 87421443301511) (lf 56630687948871) (lf 13872528070709319761976) (lf 87421443301511)) (node (lf 1288047087694594070) (lf 1504245711217672206) (lf 3506491) (lf 1288047087694594070))) (node (node (lf 110511187435657) (lf 4094009387) (lf 8120901705) (lf 1179664)) (node (lf 88520417976457) (lf 1396146674501730326) (lf 1117024664621220008) (lf 88520417976457)) (node (lf 7896026205551422750854) (lf 5436416071) (lf 1810621) (lf 7896026205551422750854)) (node (lf 2214846489) (lf 5436416017) (lf 3457359) (lf 2214846489))) (node (node (lf 13624500363) (lf 1360113478899417102) (lf 190221686292554) (lf 113260167282716)) (node (lf 12013707411) (lf 11511025036863824265240) (lf 62129722695729) (lf 12013707411)) (node (lf 1269787) (lf 1663051) (lf 3547567) (lf 1269787)) (node (lf 1417385) (lf 712787) (lf 3440993) (lf 1417385))) (node (node (lf 25840603750411) (lf 132503030849705) (lf 1585317652275527712) (lf 131953610063926)) (node (lf 17044108140563) (lf 172627352436762) (lf 203417436569650) (lf 17044108140563)) (node (lf 86871888846986) (lf 7315628109) (lf 3309861) (lf 86871888846986)) (node (lf 127005875314855) (lf 14295916693) (lf 3244397) (lf 127005875314855)))) (node (node (node (lf 4764852231) (lf 15637881001) (lf 118761685827734) (lf 3219847)) (node (lf 113810124955783) (lf 12416622771) (lf 13282196222757367775272) (lf 113810124955783)) (node (lf 118207768879239) (lf 118211393167559) (lf 136904835801273) (lf 118207768879239)) (node (lf 88521357615255) (lf 936862535504150670) (lf 3309885) (lf 88521357615255))) (node (node (lf 1812062219) (lf 7315365933) (lf 119311441764505) (lf 131951059927056)) (node (lf 114909770817673) (lf 828762948696850582) (lf 199018852991018) (lf 114909770817673)) (node (lf 119307280507029) (lf 7047094345) (lf 1056889) (lf 119307280507029)) (node (lf 2214797329) (lf 132505178595529) (lf 3424599) (lf 2214797329))) (node (node (lf 112709673787531) (lf 97318524477583) (lf 1810525) (lf 100066161770526)) (node (lf 14161207443) (lf 136901614297257) (lf 13577380161131920359472) (lf 14161207443)) (node (lf 1946378251) (lf 5302214667) (lf 3277079) (lf 1946378251)) (node (lf 1368103) (lf 14363033811) (lf 3408231) (lf 1368103))) (node (node (lf 43432789794823) (lf 797232803100295312) (lf 843875) (lf 1884262)) (node (lf 47832447000599) (lf 4094009373) (lf 8121131093) (lf 47832447000599)) (node (lf 33537319477275) (lf 13758980237) (lf 3408175) (lf 33537319477275)) (node (lf 127005875298439) (lf 14832803989) (lf 3375473) (lf 127005875298439)))) (node (node (node (lf 10134610055) (lf 368683) (lf 66526426882133) (lf 3408255)) (node (lf 7600842271574514024582) (lf 12685090997) (lf 132506789404841) (lf 7600842271574514024582)) (node (lf 118209782145171) (lf 118210990497927) (lf 1121530463204868280) (lf 118209782145171)) (node (lf 87971601793166) (lf 1712209) (lf 3227973) (lf 87971601793166))) (node (node (lf 9597722763) (lf 12685025453) (lf 136903762026649) (lf 1245208)) (node (lf 7674638247921714299016) (lf 101167352037526) (lf 7584194605) (lf 7674638247921714299016)) (node (lf 119309428072601) (lf 13490512009) (lf 3227907) (lf 119309428072601)) (node (lf 88521357598865) (lf 132505178546321) (lf 3359067) (lf 88521357598865))) (node (node (lf 112711552966797) (lf 96768768655502) (lf 14832803997) (lf 126454441230366)) (node (lf 7748434236364146507923) (lf 833265998702641304) (lf 132506789224625) (lf 7748434236364146507923)) (node (lf 2080595979) (lf 13691871370) (lf 3473695) (lf 2080595979)) (node (lf 56628540203047) (lf 1744981) (lf 3539303) (lf 56628540203047))) (node (node (lf 87420906365067) (lf 434227) (lf 1612345848116297766) (lf 126457662455886)) (node (lf 30238650327047) (lf 178126521466952) (lf 16712114357) (lf 30238650327047)) (node (lf 6936696433977169445004) (lf 15906611405) (lf 3408183) (lf 6936696433977169445004)) (node (lf 1035927981531652230) (lf 48934106488855) (lf 3391859) (lf 1035927981531652230))))) (node (node (node (node (lf 1138823) (lf 11879653543) (lf 119311441748167) (lf 3277173)) (node (lf 96217938927759) (lf 12081062034) (lf 15571148966) (lf 96217938927759)) (node (lf 87421443301523) (lf 1630279) (lf 66527500640313) (lf 87421443301523)) (node (lf 8117414157133615890572) (lf 1504246261309063238) (lf 3211577) (lf 8117414157133615890572))) (node (node (lf 13356032135) (lf 11544125578) (lf 66526426882073) (lf 83572547584016)) (node (lf 97316511015049) (lf 1499191) (lf 132506789159081) (lf 97316511015049)) (node (lf 6715326495144419672198) (lf 963883583378350214) (lf 2007229) (lf 6715326495144419672198)) (node (lf 18144022470673) (lf 62127843434513) (lf 3359055) (lf 18144022470673))) (node (node (lf 13624270987) (lf 1433647) (lf 6241804315) (lf 136349643374616)) (node (lf 5570224147) (lf 31339772715033) (lf 15906480301) (lf 5570224147)) (node (lf 7969822186296669536392) (lf 14564270217) (lf 3449251) (lf 7969822186296669536392)) (node (lf 88521156264080) (lf 5839167571) (lf 3539291) (lf 88521156264080))) (node (node (lf 25840603766799) (lf 97318524526737) (lf 8657805393) (lf 113261912113206)) (node (lf 954862087250813074) (lf 3422904347) (lf 1085497268139327664) (lf 954862087250813074)) (node (lf 87421711769747) (lf 7315497035) (lf 3195173) (lf 87421711769747)) (node (lf 100617059377319) (lf 14564368595) (lf 3506539) (lf 100617059377319)))) (node (node (node (lf 1105927) (lf 12416589993) (lf 118761685926086) (lf 3375481)) (node (lf 113810124955787) (lf 4094107701) (lf 66528037642343) (lf 113810124955787)) (node (lf 100615985504407) (lf 56630151012359) (lf 136905641238745) (lf 100615985504407)) (node (lf 1288047087694594062) (lf 114912858300559) (lf 3522875) (lf 1288047087694594062))) (node (node (lf 900812294115631238) (lf 7315234859) (lf 5973286937) (lf 113259361976336)) (node (lf 114908697043081) (lf 1396146124410372118) (lf 7315677259) (lf 114908697043081)) (node (lf 1253401) (lf 5973286983) (lf 134156258083004) (lf 1253401)) (node (lf 2214846481) (lf 7583965201) (lf 3490127) (lf 2214846481))) (node (node (lf 7453250302387237781643) (lf 1360113478899384334) (lf 190221686292506) (lf 117658213859356)) (node (lf 14161191059) (lf 101717107974297) (lf 13577380161132188991568) (lf 14161191059)) (node (lf 2080612379) (lf 5302231115) (lf 3383707) (lf 2080612379)) (node (lf 1482921) (lf 5839151123) (lf 3490145) (lf 1482921))) (node (node (lf 43432789794827) (lf 132503030849681) (lf 1585337443753328672) (lf 136351656640566)) (node (lf 17044108140551) (lf 172626681348122) (lf 203417436438578) (lf 17044108140551)) (node (lf 85772310036618) (lf 14027432139) (lf 3326245) (lf 85772310036618)) (node (lf 100617059360903) (lf 14832836821) (lf 3309933) (lf 100617059360903)))) (node (node (node (lf 4764917767) (lf 15637749897) (lf 118211594469526) (lf 3416479)) (node (lf 113811198697607) (lf 12685058227) (lf 13282196226605859799080) (lf 113811198697607)) (node (lf 118209782161559) (lf 127007486189767) (lf 136905574121688) (lf 118209782161559)) (node (lf 720663361889681550) (lf 114363102478478) (lf 3350935) (lf 720663361889681550))) (node (node (lf 5033287691) (lf 11879686315) (lf 136903762043081) (lf 85772107743256)) (node (lf 114910844690577) (lf 101167352135846) (lf 199018181902378) (lf 114910844690577)) (node (lf 101715631349911) (lf 14027399367) (lf 1056881) (lf 101715631349911)) (node (lf 10625473221738958618640) (lf 114912858284177) (lf 3473751) (lf 10625473221738958618640))) (node (node (lf 95118293082253) (lf 792729753094504590) (lf 761941) (lf 1294366)) (node (lf 12013756563) (lf 136901614297241) (lf 132507057856721) (lf 12013756563)) (node (lf 237595) (lf 5302214667) (lf 3359007) (lf 237595)) (node (lf 30239724216359) (lf 117661972979858) (lf 3424615) (lf 30239724216359))) (node (node (lf 43433863536647) (lf 1080961229026328744) (lf 1892455) (lf 1966192)) (node (lf 30238650327059) (lf 1423171020843745308) (lf 8121131061) (lf 30238650327059)) (node (lf 51129505521691) (lf 14832771277) (lf 3457327) (lf 51129505521691)) (node (lf 819750800968704134) (lf 16443416725) (lf 3482023) (lf 819750800968704134)))) (node (node (node (lf 11208351879) (lf 385067) (lf 5973401673) (lf 3441023)) (node (lf 1187857) (lf 12416622741) (lf 136904835915977) (lf 1187857)) (node (lf 100615985488007) (lf 127008023109831) (lf 136904768684216) (lf 100615985488007)) (node (lf 87971601760398) (lf 5436465229) (lf 3293509) (lf 87971601760398))) (node (node (lf 10403029131) (lf 11879686285) (lf 136903761928345) (lf 113259898847256)) (node (lf 7674638256168252850316) (lf 100617260679318) (lf 1639371844329504812) (lf 7674638256168252850316)) (node (lf 119309428007049) (lf 14564335817) (lf 3260675) (lf 119309428007049)) (node (lf 88521223381137) (lf 1080978823360118984) (lf 3391835) (lf 88521223381137))) (node (node (lf 918820095555379338) (lf 96218677297294) (lf 14832738461) (lf 136350046027806)) (node (lf 86321931657363) (lf 1116994424628740264) (lf 132506990739664) (lf 86321931657363)) (node (lf 2080595979) (lf 13826089098) (lf 3490079) (lf 2080595979)) (node (lf 56628003266567) (lf 5973385299) (lf 3309929) (lf 56628003266567))) (node (node (lf 96216999387275) (lf 3557187603) (lf 1612345848116068390) (lf 131955220676686)) (node (lf 47830836371463) (lf 1679561) (lf 136905641074869) (lf 47830836371463)) (node (lf 8117288054694580748428) (lf 8707854109071898132620) (lf 3424567) (lf 8117288054694580748428)) (node (lf 3825541159) (lf 1540279456911474758) (lf 3424627) (lf 3825541159))))) (node (node (node (node (lf 1204359) (lf 12416524455) (lf 119311441748119) (lf 3309941)) (node (lf 113810124972175) (lf 1482805) (lf 127558852591782) (lf 113810124972175)) (node (lf 100615582834835) (lf 56630151028807) (lf 13872528070710125199448) (lf 100615582834835)) (node (lf 1302559) (lf 1504246261309063182) (lf 3391803) (lf 1302559))) (node (node (lf 84122371432583) (lf 11678343306) (lf 8120901717) (lf 85771570872336)) (node (lf 114908697059465) (lf 1396146674501828646) (lf 1080992019110232232) (lf 114908697059465)) (node (lf 7895918115861830975622) (lf 1035941177416278150) (lf 1941725) (lf 7895918115861830975622)) (node (lf 2214846493) (lf 7583965261) (lf 3408207) (lf 2214846493))) (node (node (lf 11476885643) (lf 25841409253391) (lf 6241738779) (lf 86871887822876)) (node (lf 10134659219) (lf 66524279136297) (lf 131957301805228) (lf 10134659219)) (node (lf 7969822190145161576584) (lf 15638012041) (lf 3482023) (lf 7969822190145161576584)) (node (lf 368681) (lf 696403) (lf 3318163) (lf 368681))) (node (node (lf 43432789811215) (lf 132503030849709) (lf 5973352481) (lf 117659958689846)) (node (lf 954862087519248530) (lf 172627352502314) (lf 7852417075) (lf 954862087519248530)) (node (lf 87421711769739) (lf 6241787981) (lf 3227941) (lf 87421711769739)) (node (lf 127005338443943) (lf 14832804051) (lf 3539307) (lf 127005338443943)))) (node (node (node (lf 1543626759) (lf 11879653513) (lf 118761685926038) (lf 3449251)) (node (lf 113811198697611) (lf 7852204085) (lf 62129454243881) (lf 113811198697611)) (node (lf 118208171548823) (lf 12027736546106405347334) (lf 136905641238713) (lf 118208171548823)) (node (lf 1288047087694561294) (lf 114912858267791) (lf 3178813) (lf 1288047087694561294))) (node (node (lf 900812294652502150) (lf 4094042157) (lf 8120901657) (lf 117657408552976)) (node (lf 114910844559501) (lf 101717107957927) (lf 199018853187658) (lf 114910844559501)) (node (lf 84122774184073) (lf 7047028807) (lf 3129472) (lf 84122774184073)) (node (lf 2214830105) (lf 132505178595533) (lf 3359063) (lf 2214830105))) (node (node (lf 86321394720907) (lf 1360112928808026126) (lf 190221686226970) (lf 126454307012636)) (node (lf 10403111059) (lf 136901614297269) (lf 13577380161132188991536) (lf 10403111059)) (node (lf 2080612379) (lf 630859) (lf 3162383) (lf 2080612379)) (node (lf 1482925) (lf 679955) (lf 3514795) (lf 1482925))) (node (node (lf 43433863536651) (lf 132503030833297) (lf 1585337443753263136) (lf 1687630)) (node (lf 30238650343447) (lf 1548349) (lf 203416228479026) (lf 30238650343447)) (node (lf 86871821664394) (lf 14832738507) (lf 3309863) (lf 86871821664394)) (node (lf 127005875364007) (lf 16443449557) (lf 3342701) (lf 127005875364007)))) (node (node (node (lf 4765048839) (lf 8560118009301034123400) (lf 1777753) (lf 3359103)) (node (lf 113811198828687) (lf 12148170901) (lf 136905372803303) (lf 113811198828687)) (node (lf 100615985488019) (lf 113812943986823) (lf 136905574121656) (lf 100615985488019)) (node (lf 720663361889681550) (lf 114363102445710) (lf 3547567) (lf 720663361889681550))) (node (node (lf 5033385995) (lf 12684992683) (lf 119311441666201) (lf 86871619387416)) (node (lf 6493974569610265067656) (lf 101167352135830) (lf 1941613) (lf 6493974569610265067656)) (node (lf 119307280507017) (lf 14564270279) (lf 3162371) (lf 119307280507017)) (node (lf 88521357631641) (lf 132505178595473) (lf 3490135) (lf 88521357631641))) (node (node (lf 112710479126669) (lf 96768768688294) (lf 761933) (lf 113260301500446)) (node (lf 14161240211) (lf 136901614280857) (lf 132507057856689) (lf 14161240211)) (node (lf 2080595987) (lf 614411) (lf 3408159) (lf 2080595987)) (node (lf 56628003282983) (lf 14228807826) (lf 3457383) (lf 56628003282983))) (node (node (lf 43433863667727) (lf 1080961228892078224) (lf 57731273252903) (lf 2031736)) (node (lf 47830836371475) (lf 12685058205) (lf 1675405039931916340) (lf 47830836371475)) (node (lf 51131384602653) (lf 15906513101) (lf 3506479) (lf 51131384602653)) (node (lf 1035923583082487942) (lf 9003002018649834406036) (lf 3506545) (lf 1035923583082487942)))) (node (node (node (lf 13355835527) (lf 352267) (lf 8120901719) (lf 3473791)) (node (lf 79724190736521) (lf 16443187381) (lf 136904835915945) (lf 79724190736521)) (node (lf 118208171532423) (lf 118211393151111) (lf 1121530463204868280) (lf 118208171532423)) (node (lf 87421510402190) (lf 5436465225) (lf 3342661) (lf 87421510402190))) (node (node (lf 13624254603) (lf 15906250925) (lf 977398781112287384) (lf 117657945423896)) (node (lf 7674638256168252850312) (lf 1515577) (lf 16175177933) (lf 7674638256168252850312)) (node (lf 6789122479188201341064) (lf 15638077641) (lf 3293443) (lf 6789122479188201341064)) (node (lf 88521290514584) (lf 941365585509941392) (lf 3440987) (lf 88521290514584))) (node (node (lf 918828891648401546) (lf 1450033) (lf 121510263619740) (lf 100067235512366)) (node (lf 99516339658901) (lf 1116994424494424216) (lf 132506990739632) (lf 99516339658901)) (node (lf 253979) (lf 1679437) (lf 3522847) (lf 253979)) (node (lf 56628540137479) (lf 7852433491) (lf 3391851) (lf 56628540137479))) (node (node (lf 113809185431691) (lf 450611) (lf 1612345298024710182) (lf 136353267253326)) (node (lf 47832447049751) (lf 1745097) (lf 136355885252788) (lf 47832447049751)) (node (lf 8117414157133615939732) (lf 1695823) (lf 3473719) (lf 8117414157133615939732)) (node (lf 3825606697) (lf 1540279456911474710) (lf 3506547) (lf 3825606697))))) (node (node (node (node (lf 1204363) (lf 11342766217) (lf 119311441649815) (lf 3342709)) (node (lf 113811198713999) (lf 4094074931) (lf 15503769766) (lf 113811198713999)) (node (lf 118207768879251) (lf 56630687899719) (lf 13872528070710125068344) (lf 118207768879251)) (node (lf 17044242358287) (lf 1504246261309030414) (lf 3440955) (lf 17044242358287))) (node (node (lf 92919001391241) (lf 1417261) (lf 5973385241) (lf 86871082516496)) (node (lf 114909770817679) (lf 1396146674501828630) (lf 1117020816129196200) (lf 114909770817679)) (node (lf 7896026202252887867526) (lf 1035945575462789254) (lf 1941693) (lf 7896026202252887867526)) (node (lf 18144022437905) (lf 7583965257) (lf 3440975) (lf 18144022437905))) (node (node (lf 13624369291) (lf 1360113478899417126) (lf 5570650139) (lf 1277980)) (node (lf 10403094675) (lf 66524279136281) (lf 1974385) (lf 10403094675)) (node (lf 7969822190145161560200) (lf 8560262142083443769480) (lf 3514795) (lf 7969822190145161560200)) (node (lf 160532187676712) (lf 5704933395) (lf 3375457) (lf 160532187676712))) (node (node (lf 43433863553039) (lf 97318524493969) (lf 1585337443753328720) (lf 126456051843126)) (node (lf 1237015) (lf 172627352502298) (lf 203417436569682) (lf 1237015)) (node (lf 86871888846994) (lf 7315529805) (lf 3260709) (lf 86871888846994)) (node (lf 100616656707719) (lf 16443416787) (lf 3178861) (lf 100616656707719)))) (node (node (node (lf 2617368583) (lf 15637815465) (lf 972895731106496662) (lf 3187075)) (node (lf 96217938911367) (lf 7852236853) (lf 66527500754985) (lf 96217938911367)) (node (lf 100615582834823) (lf 12027736550504451858438) (lf 136905641107641) (lf 100615582834823)) (node (lf 1288046537603203086) (lf 114363102478534) (lf 3244349) (lf 1288046537603203086))) (node (node (lf 1138699) (lf 7315267629) (lf 136903762043093) (lf 126453501706256)) (node (lf 97317584773257) (lf 101717107859607) (lf 199018853187626) (lf 97317584773257)) (node (lf 101715094462613) (lf 5973352521) (lf 8658034801) (lf 101715094462613)) (node (lf 2214830097) (lf 114912858316945) (lf 3408215) (lf 2214830097))) (node (node (lf 95117487743115) (lf 97318524510351) (lf 190221015138330) (lf 136349911810076)) (node (lf 12013723795) (lf 101717107875993) (lf 13577380161132188794928) (lf 12013723795)) (node (lf 1946378259) (lf 647243) (lf 3244303) (lf 1946378259)) (node (lf 12081004712) (lf 118211795902611) (lf 3539297) (lf 12081004712))) (node (node (lf 25840603750407) (lf 132503030800529) (lf 1585337443484827680) (lf 1753174)) (node (lf 47830836387863) (lf 4094074909) (lf 2007157) (lf 47830836387863)) (node (lf 1286173) (lf 15906480331) (lf 3326247) (lf 1286173)) (node (lf 127005338427527) (lf 14564368533) (lf 3285391) (lf 127005338427527)))) (node (node (node (lf 13355786375) (lf 1400875) (lf 5973401685) (lf 3383707)) (node (lf 7600842263877932630150) (lf 16443154611) (lf 132506789404873) (lf 7600842263877932630150)) (node (lf 118208171532435) (lf 127008023060679) (lf 136905573990584) (lf 118208171532435)) (node (lf 87971601793174) (lf 113813011087502) (lf 3178821) (lf 87971601793174))) (node (node (lf 5033517067) (lf 15906218155) (lf 136903762043033) (lf 100065759117336)) (node (lf 7674566190327676371080) (lf 828762948696850582) (lf 7584194637) (lf 7674566190327676371080)) (node (lf 119307280490633) (lf 15638012103) (lf 3187075) (lf 119307280490633)) (node (lf 88521357631633) (lf 132505178579089) (lf 3539287) (lf 88521357631633))) (node (node (lf 112711552868493) (lf 96768768688270) (lf 761885) (lf 117658348077086)) (node (lf 14161436819) (lf 136901614182553) (lf 132507057660081) (lf 14161436819)) (node (lf 2080595987) (lf 113813212455051) (lf 3440927) (lf 2080595987)) (node (lf 30239724199943) (lf 14363025554) (lf 3506535) (lf 30239724199943))) (node (node (lf 81605370723237347941498886) (lf 1466419) (lf 1612345848116297798) (lf 117661569302606)) (node (lf 47832446984211) (lf 12684992669) (lf 16712114389) (lf 47832446984211)) (node (lf 121506572230805) (lf 14027432077) (lf 3522863) (lf 121506572230805)) (node (lf 1035927981128999046) (lf 48934106587159) (lf 3359091) (lf 1035927981128999046)))) (node (node (node (lf 11208417415) (lf 96218878664843) (lf 5973401625) (lf 3506559)) (node (lf 97316511015053) (lf 16443220149) (lf 136905372803273) (lf 97316511015053)) (node (lf 118209782210711) (lf 127007486173319) (lf 2007277) (lf 118209782210711)) (node (lf 1318945) (lf 7583965263) (lf 3162439) (lf 1318945))) (node (node (lf 10403045515) (lf 15906349229) (lf 1117012018828214424) (lf 126454038577176)) (node (lf 7674638256168252833928) (lf 31339772813337) (lf 16175177901) (lf 7674638256168252833928)) (node (lf 7969714099905612644488) (lf 14027399305) (lf 3326211) (lf 7969714099905612644488)) (node (lf 88521290514576) (lf 1080978823225868432) (lf 3473755) (lf 88521290514576))) (node (node (lf 1171471) (lf 62125695688745) (lf 6241853521) (lf 1425454)) (node (lf 117108525703317) (lf 4094058539) (lf 132506990543024) (lf 117108525703317)) (node (lf 221203) (lf 5436448843) (lf 3244321) (lf 221203)) (node (lf 10846928735012546469894) (lf 6241853525) (lf 3441003) (lf 10846928735012546469894))) (node (node (lf 87420906365063) (lf 417811) (lf 128108608413863) (lf 136353804124246)) (node (lf 47832446984199) (lf 1745101) (lf 2039929) (lf 47832446984199)) (node (lf 8117414157133615939724) (lf 44535523139599) (lf 3506487) (lf 8117414157133615939724)) (node (lf 7046832169) (lf 1540279456911376406) (lf 3178869) (lf 7046832169))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0e31482610cbd 0xe4a342c33b0601 0x154a343c3970666 0x10b432045538c2e) (w 0x5740c446418d02 0x1a2621a83008d03 0x171a2e4c60d0b91 0x185429645538aa6)) (q (w 0x185c2e3454b8a96 0x1a3630b86148d17 0x11bc347c52d0b8e 0x1a4e2a285d48d23) (w 0x18c317469588fa 0x1a36346860a8d2f 0x12a234cc2bd0569 0x641ca469b8412))) (q (q (w 0x1a7e1b586848d3b 0x185c2f846a1872a 0xebc1d983008d47 0x1a9e2a4855c8d4b) (w 0x14b2354c1d9048d 0x152431046ab8c3e 0x15622aec55d0a5a 0xe52356c5730be6)) (q (w 0x39c15a46af8606 0xeac0d8846e8d63 0x1ad608884108d67 0xe5a35bc15d0315) (w 0x86c12446a18d42 0x1aee08f819c8d73 0x137235ec357071d 0x104235fc4e106ea)))) (q (q (q (w 0xc02360c3330676 0x1b0e1998325075a 0x1372362c6ad0315 0xf8c34f46c7892a) (w 0x1b2e0f684828d93 0x197c3308671092a 0x146a366c6750ce6 0x4340cd46cf886e)) (q (w 0x1b4e04a81988da3 0x197632e80950cc5 0x16a236ac5cd0b95 0x17342d545a98be6) (w 0x15ea2bac5750b57 0x185c2dc45438a86 0x16222dcc5c70af7 0x184c2c245898a8e))) (q (q (w 0x16262c485c08b0b 0x14b236bc31b071d 0x10c4344461b8c36 0x1b662a285728d13) (w 0x59e0b4800702cd 0x16c20b4c5470afd 0x1b762ab86db8c1a 0x185c2d646df87fe)) (q (w 0x1b862a185568b5b 0x14b42b985f30c39 0x15da371c24b0ae7 0x1b6c2d345778a92) (w 0x1b9e0f682ba8dcb 0x1996332841d0cd5 0x145a2adc5470ab5 0x172c23646e9886e))))) (q (q (q (q (w 0x25412b45478a8e 0x1bb62cb82f88dd7 0x15060e385410ad5 0x65a2b5c0890331) (w 0x22c00446ef8206 0x1bce044819c8de3 0x67237ac6f10cd9 0x184c2dd46f7812a)) (q (w 0x112c2d7c5af0df3 0x1bf62d485588df7 0x50a37fc5310ce9 0x2341ca4701820e) (w 0x1c1636f818c8e07 0x96a383c60d0b4d 0xc9c024870983da 0x1c2e04683950726))) (q (q (w 0x602386c48b08f5 0x1032387c45b05ee 0x1c4e2188711879e 0x137c26e833d094d) (w 0x1c5e14b82828e2b 0x63230fc5cd0c3d 0xd0427047198aba 0xbfc1df471b8676)) (q (w 0xc7c1ca471d85fa 0x1c8630685fa8e3f 0x185c2fb45878b0e 0x185e25a84dc8bef) (w 0x1c8e08681b5032d 0xd1a392c20b04e1 0x182c28443478422 0x47408b80088e4f)))) (q (q (q (w 0x1cae30785348e53 0x1cb60e380010ac2 0x9322fcc6130bf1 0x14d4000472f8436) (w 0xccc19345358a6e 0x1cc601083948a6f 0x14de1cb85370725 0xc02399c2330445)) (q (w 0x15242c547358762 0x162e0ec847c8a93 0x15f239bc0910335 0x1a8c2d145458a8a) (w 0x1a8e13e84ec8b47 0x178239cc3ed09f9 0x8e412b473b8be6 0x80c12b473d846a))) (q (q (w 0x15162a285d48e7f 0x12c22eac27d05cd 0x184c2ee47418436 0x70a3a1c5790bbb) (w 0xec41ca4745876a 0x131626b84c48e8f 0x17ee2fd860d0bbd 0x12ca3a4c4e7095a)) (q (w 0x1524172474b8bf6 0x1d3e24b84da8e9b 0x136a3a8c1d90549 0xb1c33a4753896a) (w 0x183630685d28eab 0x6623abc31b072d 0x8c2094759808a 0xfac180475b803e)))))) (q (q (q (q (q (w 0x1d7e04a83928ebb 0x1bd633680910de9 0x129a364c6c90821 0x1d8626d84df041e) (w 0xaea3b1c31d0825 0xf94180476584ee 0x1da623886708ecf 0x144c28b82110949)) (q (w 0x82c107851a8ed7 0x96412d821f04ea 0x1dbe39d84b08edb 0x7d23b8c095072d) (w 0x1dce15d82b5040a 0x4540cb877581a6 0x439585968eef 0x1e40cc459785f2))) (q (q (w 0x1de619a83228e57 0x17d23bdc3ab08dd 0x1a2435a45f58b9a 0x144c10885168d6b) (w 0x104c19a840c8efb 0x1e0607781888eff 0x15523c1c2810569 0x1a3428346138c26)) (q (w 0x1a3c23545078a5a 0x1a3e37c86188d1b 0x165a3c2c52d0892 0x12121a5c34b06a2) (w 0x13b21a8c33d0666 0xfd2242c4b305c6 0xb23c3c409080e 0x138200bc0170672)))) (q (q (q (w 0x184c2dd4789892a 0xf2c1e185968b77 0x17842f985be8787 0x17861a784b30892) (w 0x794004821f039d 0x52c0c441ef83de 0x184e18d84128be7 0xe4a39fc73f04b5)) (q (w 0x17f23c5c047007e 0x1e362e084e70b9a 0x172a3c7c1b90335 0x5a42da45cb8bea) (w 0x16c42e4846a82d3 0x17261cf84ca8b63 0x6222fac4570d19 0x126424146df8dbe))) (q (q (w 0xe74237479183d2 0x1e5610181f48f27 0x187e296861f0b69 0xae230cc6190a59) (w 0xbe23cbc1e7059e 0x134c289459d8b3a 0x185434584668f33 0x16d62e685b48c2b)) (q (w 0xbac345c5490c41 0x16542c0479b8a5a 0x14b415386210b03 0x1e7607882c70b2b) (w 0x1e7e20580210819 0x1e861c9801d071d 0x102a3d1c5810555 0xc9a3d2c79f064a))))) (q (q (q (q (w 0x7d23d3c38f0f42 0x1ea615982b5003e 0x6223d5c60d08ed 0x122c23b47ad81fa) (w 0x1ec610582b88f5f 0x146a3d9c0d10569 0x1ed624e8483040a 0x12743dbc1e90905)) (q (w 0x16662cc82f88f73 0x120424180230645 0x120434d84868f77 0x1ef624a85128d37) (w 0xbaa3dfc01b0729 0x82425247c182ba 0x1f160ae844c8f87 0x102c2098113087d))) (q (q (w 0xbe62cd82f88f8f 0x17022cdc6150a59 0x1a2c29645c18b9a 0x185624484768b9b) (w 0x602345c0fd054d 0x173417347c980ba 0x173638385d285cf 0x174e296868f0895)) (q (w 0x102a347c3090705 0x125426d47078636 0x1f3618183868f97 0x1c3a389c1070e25) (w 0x43c3cb470f80b2 0x1ace29986b28f2f 0x1db23bdc5330ef5 0x14f4000476d8112)))) (q (q (q (w 0x14fe29f80008a7b 0x229cc5390001 0x15840e340018a76 0x15862b181c68a77) (w 0x71a2b1c565038d 0x15a40e345658ace 0x159e310852c838f 0x167a296c61d0a59)) (q (w 0x183c2a645698c1e 0x158630885608a9b 0x14e22cfc6090c01 0x18242b145398c12) (w 0x166630485988ac7 0x1592000c5ef0001 0x171429e45658bde 0xbe62e282f88a7b))) (q (q (w 0x14fa2b7c5930add 0xdd4262453f8b26 0x164e001870a898b 0x137a2e2c34f0d1d) (w 0x3443b945ef86f2 0x12f43b04601800a 0x183e37e818a8c13 0x10c1ac46118712)) (q (w 0x18861ca838f0c3b 0x1a3e07d80f50a7d 0x5aa385c6f90c31 0x5343c047cf800a) (w 0x1f4e2ee84ac8fa3 0x6223eac1130819 0x175a3ebc6ab0ab6 0x11dc22487d98b82))))))) (q (q (q (q (q (q (w 0xe523edc34f0612 0x1f760218003064e 0xff23efc7a706b2 0x6c00447e181e2) (w 0x1f9617c85da8fc7 0xfec256873b0b65 0xf241a7830908e2 0x1fa602180088fcf)) (q (w 0x50a3f5c07f0335 0x168418647ed8056 0xf0420645a18a7e 0x180606b86008fdf) (w 0x1c842de47f187aa 0x1e363c684488fe7 0x60c0bf80c701c5 0x1fde00e84128feb))) (q (q (w 0x1e123fcc48909b5 0x441874785869e 0x1fee086840c861f 0x1ff622c845b0601) (w 0x113a2f6c5410bd9 0x3441ea47ff890a 0x1202400c4110816 0x1c429f4497892e)) (q (w 0x1d4e244875280e3 0x200e19b833309b5 0x201626f833d09b9 0xc3e1c2830f0705) (w 0xe0a403c4bd0601 0x14fa404c36506c2 0xe1c1c18033001a 0x203618184109017)))) (q (q (q (w 0xd861b483610959 0x203e24383370905 0x136a3fcc7f908ed 0xc8420848118732) (w 0x205608380089027 0xfea40bc0d30569 0xccc40048198612 0xc5c400481b85fa)) (q (w 0x314072481d85fa 0x181a40fc145028e 0x47440945418a82 0x151e2a386aa9043) (w 0x7ca411c05f0331 0x209624184810046 0xaec15c82910505 0x46c414c1f1104f))) (q (q (w 0xc5c21984109057 0xaf420a8516905b 0x104402f87cc905f 0x127c18047cd833a) (w 0x10cc21783009063 0x20d624d84809067 0x20de24083350f75 0x20e621d84390601)) (q (w 0x1a161f583730d09 0x20ee27c82cd0a29 0x20f630d872109cd 0x144a41fc4890901) (w 0xb4428d484189ee 0x211611982709087 0xbd4423c2f7039d 0x39c0a481929093))))) (q (q (q (q (w 0xf2440c419380be 0x21360a481969097 0x186a30fc61f1095 0xe6426f484f8e42) (w 0x214e3da882490a3 0x120242ac2d30a2d 0xcd43d348578636 0x11c423b4859871e)) (q (w 0x104242ec30310b7 0x1daa34ec31d0d3a 0xc0242fc2fd09ee 0x1f4004486187ce) (w 0x128424a81f490c7 0x13b414484f490cb 0x13dc180428989ce 0x1f8620f87e090cf))) (q (q (w 0x1b5c34e87e90729 0x4c18647e98636 0x1042186c3fd07f6 0x1c1c18d87e901a2) (w 0xbf418888008fd3 0x21a602083928623 0x63222ec2fd08b9 0xd241c9486b81fa)) (q (w 0x21be00d81f290db 0x1132438c36d0eb9 0xe4a439c6ab0b82 0xdbc26d487580be) (w 0x21de1d684950dae 0xe5239ac3ad0e69 0x187618d86d70c3a 0x21e61cb80470331)))) (q (q (q (w 0x12ca3b3c36d0ecd 0xf8c1ea487b843a 0x354066861290fb 0x22061b5835890ff) (w 0x1a6a441c2af0a2d 0x146a442c4810682 0x20d2443c49d05ae 0x80c0f943138626)) (q (w 0x77e24681de906b 0xeac3bd85cb09a1 0x172e1e483fc891b 0x65a444c3c907f5) (w 0x1624174488b822a 0xbec19a86208b13 0x223e285852a911b 0x178a448c4f90a2d))) (q (q (w 0x152417448938b56 0xc041bc84da912b 0x15162a28476912f 0x136a44cc4950901) (w 0x42c0cd489b8a16 0x1761b8805c913b 0x221b8c1530895 0x228600f889f81a2)) (q (w 0x22451c31d0821 0x11400448a582c6 0x10441f186a0914f 0x2292454c763063a) (w 0x56429f48ab82ca 0xd9c25d48ad82aa 0x6c1288834915f 0x22c6176852a906b)))))) (q (q (q (q (q (w 0xe5a459c26504ad 0x7dc12d48b5811a 0xf2437d48b78e7e 0x1ccc12d46fb9112) (w 0x8dc111473384b2 0x1c1607787049173 0x120a45dc26b04b1 0x2541ca48bd83ca)) (q (w 0x113c2d783fa917f 0x5fc06381829183 0x231610481f69187 0x137a463c1e504a9) (w 0x74412d48c98472 0x1fe634987f89197 0x23362ef860d08f1 0x228620588a10821))) (q (q (w 0x233e0e482650e29 0x1042466c1d11199 0x33c00448d190fa 0x7dc0e4822291a7) (w 0x22dc0228733116e 0x2206440839491ab 0x11439948d78ee2 0x1b241ca48d984b6)) (q (w 0xc743b187710d93 0x236e19a83248ee3 0xae246ec413081a 0x4743b848df83da) (w 0x12445b4771812a 0x23861ca83930636 0x21e2471c4d90a25 0x8240f948798116)))) (q (q (q (w 0x10420f9c481090e 0xc7618e876307c6 0x121a472c117032d 0xce409f48e78636) (w 0x7ce18d81f291d3 0x72c10282830569 0x1cb2475c82703ea 0xf52476c1db03aa)) (q (w 0xc763b1831d000a 0x13aa3b1c27d09d5 0x15dc12344eb8bf2 0x23c613e82a491df) (w 0xc6c3ab86c90c25 0xf8c20186a08c27 0x103400e88da8807 0x6c41346c98826))) (q (q (w 0x105440648db91d6 0x6c00e8486901b 0x23d606b840c91e7 0x46c47bc1150011) (w 0xc003812691f3 0x23f647c819c91f7 0xae4159811b11a5 0xc5618a874691ff)) (q (w 0x1d923a3c4950905 0xdb41ac476583a2 0x240e19b83269203 0xc9a482c241039d) (w 0x127c26d4907866a 0x242e1d184d09213 0x18a2486c0fd07f9 0x197a487c6530356))))) (q (q (q (q (w 0xe7c1c247518ea2 0x172629985c89223 0x194a3a6c74d0acd 0x66a489c66d00ea) (w 0x245e0848915811e 0x95c12a803f0fc5 0x24661f283d48fc7 0x246e044808f0011)) (q (w 0x19ba191c80f0645 0x95248ec6710612 0x1faa48fc20b040a 0xc8c24349218372) (w 0x248e06982ba8647 0x19ea492c4bf119d 0xa0a33dc3a10756 0x14415492781ae))) (q (q (w 0x24a60f588269057 0xe12495c34f0705 0x58c472492d869e 0x1e403f800891cb) (w 0x24c600e819c925f 0x24c2499c0970339 0x16c42e54931823a 0x24d623886668b63)) (q (w 0x24de00c801f04b1 0x11b249cc2ff0779 0x104111493b873e 0x72448f893d84b2) (w 0x73a48fc20b040a 0x4fa49fc26d04de 0x1b941c149418052 0x82c270438387f6)))) (q (q (q (w 0x213c27443fb8942 0x149426d484f88e2 0x14ac14c85149287 0xd3c226494589f2) (w 0x25261dc8300928f 0xc924a5c5cd08ed 0x25361ea8801000a 0x144410883410951)) (q (w 0x254610d84ae929f 0x5b24a9c49d0905 0xdb43104955808e 0x11a24abc7a7064e) (w 0x107c22b87d10aa6 0x1ff417b852a8aa7 0x11c434a852c8fa3 0x21ce0a988728d2b))) (q (q (w 0x190e20e841f0c85 0x222a31ec42d0c79 0x249a491c1151246 0x136412b4927852e) (w 0x19fa4acc33d094a 0x19da31ec6430c7a 0xaca321c63b083e 0x3542064677852e)) (q (w 0x102c19b87a48cff 0x2576020825492b7 0xae415980cf0505 0x195e089865692bf) (w 0x962470c08d11c1 0x25641ca495d92ba 0xd6434349619206 0x146c31e496385f6)))))))) (q (q (q (q (q (q (q (w 0xd140a34965882a 0x10f24b3c4a70682 0x13124b4c2fb05fe 0x35448c44c5847a) (w 0x17601e805c9233 0x24824b5c3b11211 0xcec40d49218212 0x223619d888c9037)) (q (w 0x238249dc5331275 0x6842a948e18006 0xc4621983108aa7 0x258246bc09511ad) (w 0x19c1c349618e7e 0x1da4b6c3090742 0x1fda4b7c5390a9e 0x11c423c47f78032))) (q (q (w 0x1f3e00187ce92e3 0x11fe011847f1189 0x25ce31283a10c91 0x22e24bac0491171) (w 0x96245cc25512ba 0x7d24bbc05f03a2 0x13724bcc283000a 0xc94208497b8a4e)) (q (w 0x25fe00c82b892fb 0x222a49ec93d04a9 0x258c193498182c6 0x14da46bc8d71307) (w 0xd2446049858092 0x191a4c3c3930606 0x1143f14989835a 0x120c40784a89317)))) (q (q (q (w 0x15842c182c88953 0x45440b888a8593 0x160e0b281988ac3 0xc5240bc10b032d) (w 0x7ac00443158122 0xa7c28a498d91fe 0x24c0468008853f 0x264614082b2931f)) (q (w 0x264e28a82970569 0x6724cac11b104d 0xd3c2274997822a 0x266e1a784b29333) (w 0x10324cec1c30335 0xd14016499f87ce 0x268e04380b89343 0x1406681f50561))) (q (q (w 0x269608982b48563 0x90232bc6570c69 0x3ac29f405b80b6 0x1f561e087d481d7) (w 0xae24d3c26b04ad 0xfac28b49a98042 0x6c4bf49ab89ee 0x26b608c82b492ff)) (q (w 0xa9a4d7c11f11bd 0x16ac1c449b184fa 0x17ec27449b38d56 0x17ee13e847112a2) (w 0xa924dac4951049 0x11c40ec89510e86 0xf743f2474384fa 0xcb40ff849306c6))))) (q (q (q (q (w 0x11f425984ed09d2 0x86c3a1824708f2 0x1cec34986d908e2 0xa942bc85f90afa) (w 0x2572249c1d904fa 0x16a2bcc00903ee 0x14c42a3405b844a 0x6bc0d686228afb)) (q (w 0x1f9629886908e87 0x19160a9815d0c89 0x1ab612486ad0d6d 0x15d612485750709) (w 0x159a356c0630d59 0xed427048ef91de 0x26e627c86fe936f 0xaa3b1c3c90ec5))) (q (q (w 0x31c09f833f014a 0x296081819b032e 0x10602080391209 0x9ca482c6830ce5) (w 0x83605d80b7041a 0xe1a139c083134d 0x18c0c549bb8612 0x86c35649bd82ba)) (q (w 0x1e4e21487928d5b 0x26fe0f8810f0571 0x1bba4e0c04d02f1 0x20438f46ef82c6) (w 0x21b602f886c8e3f 0x12ba4e1c0830331 0x23412b44af8e76 0x271e0b2872a938b)))) (q (q (q (w 0x14524e4c5810549 0x7944a949cb892a 0x225644a856683cb 0x1bda30bc4890c2d) (w 0x74412949538292 0x273607c853484a7 0x23124e7c0db0251 0x115c1b849d18036)) (q (w 0xf761ee84f493a7 0x17524eac2f10a75 0x151a2e7c5cf0a92 0xde418049d788ae) (w 0xa921bcc4df0e36 0x2732152c2c503a6 0x86c3a649cd81e6 0x276627b87348e9b))) (q (q (w 0xf7627483dd09d9 0x14f21a8c3510e9d 0x12423a7c06f00d2 0x8c426784cd0662) (w 0xfac1bc422d845a 0x138426088308663 0xedc4a4437989be 0xb92260c3790923)) (q (w 0x24dc46944cd8436 0x7b446f82b312ba 0x20c623884ec899f 0x145a458c4511161) (w 0x20ec27c84a50682 0x1ede10887b6926f 0x13f22f6c5ed0975 0x146a4a4c18307e6)))))) (q (q (q (q (q (w 0x10ee169849b0876 0x276e30c85dd0965 0xa6415949dd88e2 0x1d435b49df8526) (w 0x1d061a7874093c3 0x26da4f1c1e312bd 0x8e436349b78932 0xd1401549e5847e)) (q (w 0x18ac1cf863093cf 0xe8431746318cf6 0x27a603287188cf7 0x13824f5c41f0c71) (w 0x27b61da84a104de 0x73a3aac7550c71 0xb5428b49ef85a2 0xfdc22549f189f2))) (q (q (w 0x12fc26f49f38b82 0x1b8e0ec86e293eb 0x22224fbc2031049 0x27cc3eb49f98606) (w 0x18a24f9c68d0d56 0xef24fdc66d00ce 0x14d42f349fd86e6 0x27ce0ae89f293ff)) (q (w 0x257a500c15d0fad 0x125428d4a0383d2 0x1be41af844c940b 0x281e22a86190a8e) (w 0x5ea504c05302fd 0xbdc5044a0b80aa 0xdec46189549413 0x283e06f817a941b)))) (q (q (q (w 0xc92508c0dd0279 0x12244084a138006 0x26de13789b69023 0x50409e83430ff9) (w 0x285e02680b6942b 0xb9a506ca0d02fd 0xe743484a1984fa 0xf242764a1b8836)) (q (w 0x17c05d4a1d84fa 0x114c2ce4a1f84ba 0x14f2511c4551443 0x1722512c15f02c2) (w 0x191a2e4c303107e 0x161c175483f834a 0x86c3e04a2789da 0x28a622b86468f83))) (q (q (w 0x56c515c355089d 0x28be11981ce945b 0x17ca518c1d912e1 0x11c44a845f3834a) (w 0x28d60d486389467 0x19f251bc2f5039d 0x224233ec63b085a 0x6c43124891859a)) (q (w 0x1902312c7430c66 0x11ac236867d073e 0x6ac0d886348c83 0x189c0d486228cfb) (w 0x277c4af41a98cfa 0x19f61cf86908c4f 0x187436b836f09bd 0x221440e869a8e87))))) (q (q (q (q (w 0x8c47548858636 0x280a51cc601104e 0xf9c4004a038396 0x104251dc31b0e0e) (w 0x152c3934a3d8636 0x104c19a843e8e4f 0x122c393443f881a 0x29062ae86b6947f)) (q (w 0x267e39c899f09f9 0x1de601084070ef1 0x1e0a521c5b50b95 0x1e2c0044783820a) (w 0xeac13084d0948b 0x8c0fa4a478916 0x1ea44bc895e9493 0x986130848c8f53))) (q (q (w 0x50a246c6c50491 0x7c447f46c587d2 0x46c3f549798012 0x24bc08f819a9497) (w 0x25c43f8008925f 0xcfc0164a4d807e 0x66a19fc0b50176 0x293608f8197149a)) (q (w 0x2682527c08b0339 0x90c48249a18426 0x271e0db89c6920b 0x291a4c9c2cd1325) (w 0x34c1584a478a5e 0x29600280a48563 0x15e20e2c1c50459 0x14c43c9422d8392)))) (q (q (q (w 0x130613684c08af3 0x24e23c9c3a11375 0x74468493985fa 0x8dc0e74a518fee) (w 0x25264a4852a846f 0x22411c8230d71 0x66c01f856112fe 0x25e24bfc11f032e)) (q (w 0x46c39b49798ac2 0x290e52186aa94a7 0x12a252ac1530c99 0x72c4f14a5783da) (w 0x1fbe20a87ee93c7 0x296618181d10e19 0xc0c276876508f9 0x11f620684110782))) (q (q (w 0x115c49d85b9128d 0x74439945b982a6 0x6ae0d5877a8ecb 0x11f252dc3030f5d) (w 0xe7c4dd447d88e2 0x28d651a865294bb 0x2f405c804d0379 0x297e10381f4837b)) (q (w 0x932530c1b10c51 0x6dc4454a639226 0x21c4c1839494cb 0x11f6089847c94cf) (w 0x209a3c7c0830f1d 0x28a2534c2bb01ae 0x19bc00485b1138e 0x16c6073811f022a))))))) (q (q (q (q (q (q (w 0x18a2535c0830385 0x19c424582610b62 0x98608f863d0cbe 0x39c2d8ca010ca5) (w 0x16c2130c26114db 0x98607382610216 0x14fc510c3a71441 0x10b4074846f08d6)) (q (w 0x29c63fe8a0894df 0x29ce05b820d0052 0x986003826111d5 0x44c53ac5cb0cdd) (w 0x283c1804a7781ce 0x29cc1d983af0ffa 0x2442507c04d00fa 0x283c489866d069e))) (q (q (w 0x28d432981a50c8e 0x16ac52386290e56 0x19c42a586ab0be2 0x18e2507c19f0cbe) (w 0x205c3958a7394c2 0x283c1304a79833e 0x214514864084c3 0x291c31481b914ca)) (q (w 0x222c2a585c70be2 0x2432f8115033a 0x27cc510846e8c83 0x42a88101083a) (w 0x1bc0348a6f0a7e 0x281c2e3855b0d6e 0x574500854b0d56 0xa8c32086530003)))) (q (q (q (w 0x1be00480c10cbe 0x1ff45048a3702f9 0x5e2080c0270052 0xb3c0e7805305ee) (w 0x36c080813d0596 0x194c08281a50c8e 0x67c4458a35121e 0x984338800900de)) (q (w 0x36c0dd813c80df 0x19b442e839084c3 0x122c3f2867d0732 0x132a1c8c61b0c1a) (w 0x113c225845f0956 0xf0423b84ab8916 0x44c208840d0606 0x1074216866f0c72))) (q (q (w 0x17043068391082a 0x152c355861b0be2 0x11c01f86710916 0x58c32345518292) (w 0x30400084570ca6 0x103433740018d1a 0x4320c415083a 0x154400480cd01aa)) (q (w 0x18e2000c65f0546 0x66c323810b035a 0xfc0cf8165035b 0x16d453b88ea8aa3) (w 0x1f54225485d8d56 0x105420e84610cde 0x28d435585c110ba 0x40a480070aa2))))) (q (q (q (q (w 0x1f561e489d288c3 0x58c4bf86470cde 0x98401382b090bb 0x67c42e8a3502ce) (w 0x20fc32942b1819a 0x291c158862890bb 0x1c9c2f885c1057a 0x354320854b0d56)) (q (w 0x42308009019a 0x632f86710916 0x2e63ca8a5f0171 0x6339800100dd) (w 0x42c31e8a430cdd 0x2240ce86bb01ce 0x1534376406f8002 0x1dec03b83a708a6))) (q (q (w 0x171c33e87e50d1a 0x12ac52d42b18a96 0x190433783c10822 0x281c1588415083a) (w 0x1adc0ae80e7001a 0x156c2a585f11402 0x186c30686ab0b82 0xac601786710ca6)) (q (w 0x39c08986810c69 0x1bc12182b0874f 0xe44338406f8002 0x191c38589d28723) (w 0x19bc08f86410782 0x11c0b28391083a 0x1f5c32b4391807e 0xe44158446181ce)))) (q (q (q (w 0x1be03780010486 0xe5418187650e19 0xe643368629010e 0x171c3f2867d0ef6) (w 0xac630d860d0a96 0x19042088a5914d1 0x105420e866f0232 0x186c30680090562)) (q (w 0x1be03780010ce2 0x67c39589c110b9 0xac61418293052a 0x1ac41c8c41d0b95) (w 0x107451f82bd0562 0x67c2b5890f0cde 0x28fa255c6ab0b6a 0x74415e847b101a))) (q (q (w 0x122c1588827056a 0x73a2a6c61b0c1a 0x104431ac43514e2 0x7440f1847b0606) (w 0x44c42e890f033e 0x44c2a6463d946a 0x15ac4878a350956 0x12ae0048671033e)) (q (w 0x28fc15e810104c1 0x153606d866f083a 0x4143c1863d0571 0x195e0cf888b146a) (w 0x28fc31e8a690c81 0x153432b82bd0596 0x243c245861b0c1a 0x222c51a810510ba)))))) (q (q (q (q (q (w 0x42558671033e 0x39c1c844ab80de 0x153633786ab0b6a 0xa4c14a8a150305) (w 0x1c0cf82b50506 0xaf42a6885d146a 0x1536337841d147e 0xf0431ec9990cd9)) (q (w 0x11ec1818413072e 0x44c15e82b903a2 0x94c23d4657946a 0x1044268830304ba) (w 0x195c51f841508ca 0x1704306854d0226 0x152c355861b0be2 0x15443388a350916))) (q (q (w 0x11c01d803f008a 0x1a6451f42538292 0x33406a86410ce2 0x12ac129800901a6) (w 0x1da000c06f0002 0x16742a78a1b0752 0x3407a853f0a72 0x6000867280df)) (q (w 0x1bda03bc0890d75 0x1fbc2254253822a 0x39c35585c10d1a 0x433a44658fae) (w 0x222404586ae8003 0x187c2da83990c92 0x192c20e86ab0fca 0x205a255c4570c9a)))) (q (q (q (w 0xf8c4be4539836a 0x288a1f1c3d505fa 0x2224235853f060e 0x10742e580fb01ea) (w 0x1b542da86710cde 0x3d418385968a9b 0x153e2e5888901f6 0x269a324c04910d1)) (q (w 0x11f431c464b80f6 0xf24418447d8ce2 0x195e34a86708c9b 0xc0c1a486f5072d) (w 0x86c4ee86530cda 0x19c42a6884b1112 0x10742da802f000e 0x153632f86ab0cde))) (q (q (w 0x153e425854f0ca9 0x16c6073811f0b61 0x1adc259886d0cd9 0x194c10d847113c2) (w 0x1c2d888ea8d33 0xe9e08f83a68b63 0x1a644de83b50c51 0x16c42a646998ca6)) (q (w 0xf8e1f188dc8a9b 0x1a542a783030e05 0x1bc35b45b1805e 0x234324825a80df) (w 0xbc2d8854f03a2 0x115422986ab0b6a 0x19622d8c3990d1a 0x39c37985b100de))))) (q (q (q (q (w 0x16d422984550b96 0x1aac34687e50ab6 0x19bc20e8243005e 0xe54181865680df) (w 0xf8c413808d03a2 0x1c3f2839914da 0x11f203bc06f00ee 0x1c8403b8415085a)) (q (w 0x1534037861b0c1a 0x50c16581ce80df 0x192c12b802b04ca 0x194c37a86ba80ef) (w 0x1536304830088fb 0x27722d8c0e70b95 0x1bb429a821b06aa 0x172c44480130652))) (q (q (w 0x16d42d888eb0182 0x11ac22a84530d56 0x197c2a585c708de 0x28b432a45b18cde) (w 0x18261e4884b0a9e 0x113a32ac9f90c41 0x14d4186816106a6 0x4c19486ed0ad2)) (q (w 0xf2406085cb1112 0x16d433785b10012 0x11bc03786ab0b82 0x171c235845508a6) (w 0x1c4c2a640c18a96 0x12fc29387c88b63 0x10fc0e182ff0ec2 0x23f444580850b62)))) (q (q (q (w 0x1a64338443f8232 0x2374064888d087e 0x4643008773081a 0x1aac2ad80c10012) (w 0x403786190bba 0x11bc1cc846b08a2 0x30632f854b0b8e 0xe9c2088a390c81)) (q (w 0x105420e842d0cde 0x306355855b0182 0x1d821d3c2530cd9 0x18841c782fb06de) (w 0x187c1d3860886df 0x2224181836f0ce2 0x114c22a80090732 0x1a3434885b50b82))) (q (q (w 0x19bc20e80010d56 0x1d921d3c06f0182 0xc0c35b869500be 0x94e129836f0ca6) (w 0xf041a784850c79 0x11c412988dd0cda 0x1aac2e0855b0232 0x18642ee861b0e42)) (q (w 0x2434883990ce2 0x1bc06083a70002 0x94e0e886568183 0x19042088a690606) (w 0x2408c80c1082a 0x14aa037c06f074e 0x30614182970526 0x23aa06bc0d70f65))))))))) (q (q (q (q (q (q (q (q (w 0x247433642978c02 0x10fe39a838e874f 0x5aa2d8c5f50c8d 0xf8a255c06f0956) (w 0xe64255811f0f16 0x1bc0b5868d0d22 0x12ac0b280088957 0xd3c33c44ab80de)) (q (w 0x153e1e4854f089e 0x52433784530a6e 0x5b401f802f12aa 0x1aac2e085b500de) (w 0x12ac346869106ca 0xe4c53683e28beb 0x1bc0b6803f12aa 0x17d425586910732))) (q (q (w 0xfa403b81c28957 0x78c343864b0336 0xfc022816507aa 0x209c1f188eb008e) (w 0x105408f80090c82 0x14aa03bc41d0cde 0x1f8c0e784c505ea 0x209c47581e3124a)) (q (w 0xf543c583e7008a 0x118432083e31232 0x1074337842d0292 0x12ac03b816d02ce) (w 0x16c203bc00100de 0x33406a864102c6 0x19520f1c06f00ee 0x11861b7832705f6)))) (q (q (q (w 0x12ae338861f0cd9 0x11841e48a2b0a9d 0x1aac2e085b508a6 0x1a3434883650732) (w 0x78c06a86410292 0x40378077019a 0x94c15d41e38cde 0x33420980d30606)) (q (w 0x1bc03b80d503c6 0x11c01f853680df 0x78e519867080ef 0x94e07383910cdd) (w 0xc9a230c41d0cdd 0x1f41b780b70672 0x217402684ab076a 0x94c0cb819f121e))) (q (q (w 0x1074037819f0002 0x2430d86db0cde 0xc9c19a88e884a7 0x107425583b506de) (w 0x2174337810501b6 0x94c4458a35121e 0x94e037819f0002 0x67c4458a790011)) (q (w 0x153e49f890e898b 0x153c16582b1056d 0xed403e80bb0172 0x67c00483e3009a) (w 0x28d4089885d121e 0xb3c31a40b9898a 0x404130813f0596 0x2e4080c0db0226))))) (q (q (q (q (w 0x28d4487885d04a6 0x1bc0cf8001098a 0x23e43ba80088173 0x94e05c806f0aa2) (w 0xcd419c80c7027d 0x1dc1b78009064e 0x107425580e7076a 0x28d40cf866f0722)) (q (w 0x31e30d86db121e 0x241f183b50f15 0x1dd451a8113121e 0x94c51a80c70226) (w 0x2e603780010172 0x19b4063c4711335 0xed430c85dd04a7 0x13403d82170176))) (q (q (w 0x19c442e819f0c96 0x299a130c90f04d6 0x19bc23084ab076a 0x24487819f0202) (w 0x984262885d146a 0x403780b9098a 0x191c0d786288203 0x58c0cd808304c3)) (q (w 0x67c2a88009019a 0xade4c580088563 0x1b0c09d80870179 0x104c20688dd0e26) (w 0xc9a167c26b135a 0xed41ca80bd0052 0x67c33784ab010e 0xb3c487826b146a)))) (q (q (q (w 0x34c06680d50c82 0x28d4487826b056e 0x1bc0cf81010562 0x19d4037c0010172) (w 0x24e04987328173 0x14528410183d6 0xade07181808563 0x239a167c3370649)) (q (w 0x280a19bc31b1142 0x24bc52643398f6e 0x12ae2c385d48723 0x131636b836d0c39) (w 0xd622a7c11d0fd5 0x42439b45518006 0x161e24a88368213 0xe5a2d8c1d111e1))) (q (q (w 0x2440ce45f586b2 0x18763aa86608c13 0x104231ac8b909bd 0x112a325c01d0032) (w 0x1a042dd865582ba 0x104432583248d0f 0x119234cc11f0d76 0x684329446582ba)) (q (w 0x251a0d0c6470c72 0x15cc12646af8b76 0xdcc2f7457383b2 0x5742c486548bdf) (w 0x1c0e25088428b13 0x24ba395c2d31349 0xc6435a47659302 0x18742ca86608d6b)))))) (q (q (q (q (q (w 0x5ac50984108eeb 0x4fa34cc699023e 0x11723d9c0db020e 0x14cc339445d85f6) (w 0x1abe357818a8f6f 0x1f261f283eb0f49 0x1f8e0cb8a6b0339 0x1fae3d287c91299)) (q (w 0x26a23f7c5b507fd 0x69c38248318046 0xc244a583888e0b 0x21a60d386289087) (w 0x255c3d380031201 0x1b7636e840090db 0x95a445c01b03ed 0x632474c25513a2))) (q (q (w 0x64158490180ca 0x24be026817a8563 0x167249fc4f70f79 0x15d2213c4270856) (w 0x1fc2215c34f0436 0x10343b383e50ebe 0x19dc28b4767823e 0xa044d64677859a)) (q (w 0x1c4608c87108fe3 0x228a4a5c67712bd 0x1f0c28d48a38242 0x145c24f886092ab) (w 0x1d41c348618a36 0xe6c22a846c92af 0x223e342888e8737 0x278a4bec0e90a7d)))) (q (q (q (w 0x1c092498b8416 0x12fc46441258006 0x1f2c11e8788934b 0x1430088dc9353) (w 0x14c420e859a8c03 0x2b605681828b37 0x22ca2aec55d031d 0x1f450b49ad8112)) (q (w 0x270610d879a937b 0x81418083ed0a29 0x127624e84830626 0xe5a4e8c1a70c71) (w 0x1fcc22748819102 0x1b9442547f389da 0x7b424346e59376 0xefe05983be93c3))) (q (q (w 0x63a2e9c3c90ba5 0xb0c2f646dd8dba 0x16d444449f9857e 0x28261e4844e9407) (w 0x39c07e82b50cc1 0x12ae2558762941f 0x1f6a2ddc5bb089d 0x27fc25d4a1388e2)) (q (w 0x17742fc87fe93ff 0xd3c23885a50df2 0x50c06580e48fff 0x3960e187fb021a) (w 0x45c38780cb0819 0x73a50ac163039e 0xf5420681910e1e 0x3940da8a1501c6))))) (q (q (q (q (w 0x2406d870081c7 0x70402c837b06ae 0x1a7429080e3037e 0x2912071c9b9039e) (w 0x39622d817f1186 0x243c31486ad0ca5 0x99432f825d0323 0x1e2c1ab804a8d5b)) (q (w 0x1c061be80090dea 0x198424989f90bf5 0x19c431c87010ac2 0x17ee113835d098e) (w 0x8ec072881f0d5a 0x8cc32f80e3134a 0xc0401581cf04ca 0x135427789b90d3a))) (q (q (w 0x145c39a849f0942 0x38e27f851b140a 0x12fc28989b9039d 0x1ab64b5849f01cb) (w 0x1834380c85b0ce1 0x217432986b70aae 0x116c02f80950606 0x238429587331002)) (q (w 0x73c166829903ee 0x122443b869d0e4a 0xc0425e84db0a1a 0x38c39a820b0d5a) (w 0x1be44e9481f8dfe 0x1fec2b883c10c8e 0x6443b382d90d72 0x197c1b6839300be)))) (q (q (q (w 0x1f444d282650a56 0x21dc12e881f039a 0xc0425e84db0a1a 0x38c39a820b0d5a) (w 0x127c40340e38dfe 0x1cd407184e109be 0x382071c7b70dfe 0x10341fa812f018a)) (q (w 0x19c42498660818b 0x197c2048a3901c3 0x197a097c38d04ae 0x444116849381c2) (w 0x8b60e782bd05b2 0x194c22b821b0b11 0xabc12a865f0c8e 0x4bc208822d023e))) (q (q (w 0x14a406283c1079e 0x1f444d28239046a 0xbb414c81cf097e 0x1df427f84c705fa) (w 0x24fc27b8517057a 0x31607187b70dfe 0x240fb895d0925 0x134c0e7869d059a)) (q (w 0xf9429584bf09aa 0x144c27f84c7079e 0x13dc28b82bd0efa 0x4be3db86ff127e) (w 0x198423885451361 0xaf428984890ce2 0x155a116c0e70a2e 0x191c2f984710f56))))))) (q (q (q (q (q (q (w 0x1f440b3867108fa 0xb3408f81cf097e 0x39c181822d0e22 0x314097840d0816) (w 0x144c3be85170912 0x1edc37f84f7127e 0x3161be80e305fa 0x14ac4d287f1039d)) (q (w 0x21d435b40e38f6e 0xb0c2a0422d86da 0x8a414583c509ea 0xbac27684e91362) (w 0x16142fc85430baa 0x11c413e85550aae 0x1984076815d0d02 0x1fdc469447d8ca6))) (q (q (w 0x1a8420986bd0566 0x11dc23c830303a2 0x1a0406086b08a53 0x14a42ec86a7045a) (w 0x9940e787f107aa 0x194c0c884710cbe 0x1284288848904ba 0x21dc33884db08fa)) (q (w 0x1edc217873509be 0x243c21b86391066 0x9c2116c4ff018a 0x38c060447d934a) (w 0x25fc15a81c308b6 0x136c28585110942 0x10dc21788330e6a 0x672060c7b7023e)))) (q (q (q (w 0x22fc04a88d5080e 0x13942fd40e38ee2 0x137c11d821b05d6 0x1be422587b7097a) (w 0x65c2b881490b0a 0xe3c02f84070d72 0x11441b683930f42 0x1f444d281c30a56)) (q (w 0x38c32f884504e2 0x142c28884a10182 0x137c26d822d04ba 0x20cc39a84bd10ee) (w 0x10cc21b842f09fe 0x30637f80c50f6e 0x31626c88410e69 0x38e11986490445))) (q (q (w 0x1bfc07180c50f6d 0x11a416989ea818b 0x15ec13e85c70cc2 0x6bc1e48371144e) (w 0x19c4323847102a6 0x114410b89ab0c52 0xc0468984845b 0x8b2110c2210446)) (q (w 0x19bc1d883990ffa 0x1edc39a893f0182 0x8d4295422d8dfe 0x8b41108233897e) (w 0x1edc39a84f7127e 0x1e9a116c6ff0182 0x192425e849f06b2 0x1edc3c484df09c2))))) (q (q (q (q (w 0x1bfc06080c5045a 0x8b616a81ce818b 0x86c0e882550cbd 0x152434982e908f2) (w 0x54c4e985c30b7e 0xdb632383c908e2 0x145c14c81cf0fa2 0x31426e84890942)) (q (w 0x24fc33880c10cde 0xeb418084f711c6 0x1e6417686ff0762 0xec41d6830109ee) (w 0x364004444b8dfe 0xabc156808d02ce 0x95c37588e90036 0x171c23440d984aa))) (q (q (w 0xdc431c857b083e 0x191c16983c9035e 0x36432f80e10c52 0x11443fe83e507e2) (w 0xaf43cc85130a56 0x13fc471844b0a2e 0x19bc1cc84c7018a 0xc0449f84f70182)) (q (w 0x31637f83b1075a 0x138425e849f0fbd 0x73a06cc4df0f12 0x14aa1f8c9a50532) (w 0x125426a850d10da 0x144a225c0d9093e 0x39426d44699372 0xfec06083f10896)))) (q (q (q (w 0x146a072c6ff018a 0x1d2c50e44e589aa 0x1ea410d866108e2 0x13e40e782650cbe) (w 0xd2433786710a2e 0x1f2c26d87a70942 0x36407284e512d6 0x1edc37f80c1018a)) (q (w 0xaf448f8492818b 0x26e416a851c81cb 0x1bfc1fd83f08927 0x139644680c487f7) (w 0x272c39282510905 0x26a425e830107da 0xe4c06c84950f96 0x31427286ff0f4e))) (q (q (w 0x90c366450d8182 0x131c16689b511e2 0x147615e847309fe 0x73c25f89e50a55) (w 0x7442db85810a3a 0xc0c24e84831112 0x105424a89cb1132 0xeb434280c10cde)) (q (w 0x1276062873507da 0x8e426e848906d9 0x8cc29587d105da 0x30433784e5097e) (w 0x147633880c507da 0xbb417a822106d9 0x134c26c81cf0a56 0x19bc28a84890942)))))) (q (q (q (q (q (w 0x82c4bd436d8ce2 0x7da269c299039e 0x95c0e7801b059a 0x73a00dc91f1172) (w 0x197c07082d1059a 0x14ac26b82210036 0xdb415e851109a6 0x1a1427f84c70a3a)) (q (w 0x143424e873507da 0x1edc37f80c1018a 0x128423e852a8037 0x12f406c84db0a16) (w 0x88606280c1075a 0xd643ee872506d9 0x88418083ed0182 0x31400d84e510e2))) (q (q (w 0xbdc0e784a112f6 0x1dc01e818105ea 0xfbc1ac80030182 0x21c412182210602) (w 0xdb6062801b09ca 0x191c2a981990ca5 0x1f741cc836d0386 0x18e4001804300ee)) (q (w 0x1edc110883906b2 0x6c43880c10cde 0x1bfc12184e5018a 0x230401089528443) (w 0x105445f8303120e 0x194c507868686db 0x191c1b68457035e 0x144417a82930792)))) (q (q (q (w 0x12f44dc89450a56 0x9941348359039e 0x19bc1a480d90fba 0x6c43886290182) (w 0x88432f84e5018a 0x5ec32342938f6e 0x18e432981c10aa6 0x11f641d81ce86db)) (q (w 0x1cfc4ac89ad116e 0x12401e807706da 0xfbc21c83590006 0xe6434f83ad0716) (w 0x30433787b70526 0x1394062801b10e2 0xf637f82210cbe 0xf240cc86451181))) (q (q (w 0x272c1fd81810386 0x11c1f683ef0606 0xc0441c86210086 0x21c425e805d06b2) (w 0x19bc24e87cb1352 0x105406086ff0f6e 0x6c1a484e5018a 0xed43db401b807a)) (q (w 0xaf4070403d8036 0x13fc3e58517059a 0x9ac32f86ff039e 0x137c26d820f04da) (w 0xf400d85250a42 0x14aa02ec7b7098e 0x73c4dc851707f6 0x1bfc4f684df04da))))) (q (q (q (q (w 0x1edc00d803d00ba 0xa6c09783f48183 0xc0428985170896 0x12f4293851f039e) (w 0x27b435680c1097e 0xf400d805d0dfe 0x1cec0f1405d8f6e 0x16cc32f883b104a)) (q (w 0x364444826b09aa 0x188441983030cde 0x12d425f84bd039e 0x27b402e8415007a) (w 0x3063db801b0dfe 0x20cc483855110b1 0xc0c35040c58c42 0x183435c847700be))) (q (q (w 0x4be2f285df0aee 0xd241bd809f0725 0x31417f812f0966 0x19c432f84710436) (w 0x1f2c12e826b0912 0x1bfc06084df09b6 0x1743db803d0036 0x10dc0d0848c813f)) (q (w 0x21432986450436 0x125432f890300be 0x10fc3d083930dfe 0x1ff426d825d04d6) (w 0x14941f5833110e2 0x1edc02e888d013e 0x19b400dc01b007a 0x12d43fc85b2807b)))) (q (q (q (w 0x11c418487e71096 0xb8c231894680bb 0x167c0e7828507ba 0x12ec32f85e904ca) (w 0x24ac4cd82190436 0x16ac2e085dd0bf2 0x13fc23b85d70ba2 0xf43db84c70dfe)) (q (w 0x9fc3f9409f88e2 0x8644ff40c1879a 0x22c44a3412f843a 0x15242e0818185d2) (w 0x4bc4cd85e50bc6 0x139a0f1c34f0182 0x177c2f0872107c2 0x4bc376899b078a))) (q (q (w 0x78c0b0815f0a6a 0x131c04f83050616 0x78e238803d0f6e 0x110c14483e10e91) (w 0x88625685df0e42 0x6060b0821d0301 0x1122060c15f0181 0x16741e2844f0442)) (q (w 0x604060853f0c0e 0x11e423b8015060a 0x178c2a4860d0b82 0x78c25685e50bbe) (w 0x136c244850b0942 0x20cc1ae84bd09be 0x1054238805d0cde 0xd3c37f84ff0f6e)))))))) (q (q (q (q (q (q (q (w 0x20da02ec671007a 0x12543e584bd1066 0x1edc37f801b00ba 0x60600d89fa80bb) (w 0xe640f1c42b0079 0x19c2110c05d04ba 0x1edc37f86c70dca 0x1d02149c399007a)) (q (w 0xd3c1c285a50bba 0xa4c25a8399007a 0x1bfc248842f0cde 0x1743db84150442) (w 0x14ac28586be8527 0xe1444984b285c7 0xf4238834f0436 0xef41ba86c70ce2))) (q (q (w 0x1bfc00d82210526 0x17419d83990f6e 0xc2444c86708443 0x10541e483830606) (w 0x1bfc217866f0732 0x1edc02e8491069e 0x8840c08293807a 0xc1613281ce8443)) (q (w 0x125436381e5128a 0x73a1aec7b70dfe 0x13641328269128a 0x11e21b6c7b70dfe) (w 0x17c0e883850b9a 0x8cc39e838384aa 0xe0e1c182568467 0x88c4cd88cd12b9)))) (q (q (q (w 0xd3c1198383042e 0x1374244850b08e2 0xd74338836d05c6 0x197c14983bd06ea) (w 0xe64342833b0442 0x1bfc3db803d00ba 0x25dc1c2405d8036 0x178c30685ab08f2)) (q (w 0xd3c238899b0bbe 0x88410b83828443 0x1982110c34f08e2 0xba2119c63901e2) (w 0xaaa115c2310456 0x256c289429384fa 0x214a174c7bd05c7 0x200c3d2849506ba))) (q (q (w 0x6c174851f0a42 0xba21aec05d0816 0xdd602e801b0a42 0x19bc206811f06b9) (w 0x1edc02e83c90dfe 0x1484289435d8782 0x6021c1c6ff00ba 0x144c27b842b0922)) (q (w 0xe6412e836d0cbe 0x1741c184db09ba 0xf421c1c6ff0f6e 0xf3c34c438b929a) (w 0xbdc32f866f01c2 0x13640e782210b8a 0xaf41f882990732 0xbfc27b88610a56))))) (q (q (q (q (w 0x17400d87ff0716 0x122427f835d098e 0x125433884a1093e 0x38637f87b70706) (w 0xe2a1e6c4f70715 0x127c24a80e107ca 0x1edc02e801b0706 0xc2c51240e18dfe)) (q (w 0x17043028477089e 0x177c2f184f50c1a 0xa1423884ad0e92 0xc040e7867107b2) (w 0x122424f84a1092a 0xd3c37f84ff0f6e 0x1d2427785128707 0x1bfc02e834f08e2))) (q (q (w 0xc0418b83d087b3 0xf64338893f0902 0x12d425f84bd0706 0xd743db805d01c2) (w 0x147c3de40e18dfe 0x9741cc842a862f 0x73c132865f0302 0x13e424a851b0416)) (q (w 0x1f2c24886c70f7a 0x17437f893f062e 0x1f4c2e843178f6e 0x1f6c1b28477013e) (w 0x1ffc33785c50612 0x136c26f848912b6 0xd3c1ae805d0036 0x38418b867108e2)))) (q (q (q (w 0x1714337409f8f6e 0x17400d895b0ffe 0x6040f143d18ce2 0x73c27b865f0982) (w 0x2514289825d06da 0x1edc02e83d109ba 0xd7404f83990dfe 0x146a04fc0e1062e)) (q (w 0x1bfc27f805d01ca 0x17404f84a10e06 0x1edc37f8317098e 0x284c2448512813f) (w 0xdd43c6866f09de 0xd3c238809f08a2 0xc5c338835d00ba 0x27e3db86ff01c2))) (q (q (w 0x11dc18482e90cdd 0x122427785df0c1a 0x11c41ec8749095a 0x19c404f84b5069e) (w 0x6c37f80e1062e 0x27e1ae87b700ba 0x38623b87d9089d 0x1002072c60f0709)) (q (w 0x1be436d844f030e 0xc242e285a50b4e 0x11c40704181869e 0xc241a7815d0792) (w 0x1e2427086710912 0x27c32986ff0f6e 0x19c41e4818081c3 0x3841cc8491127e)))))) (q (q (q (q (q (w 0x19432f862904d6 0x1edc02e865300ea 0x882070c6ff013e 0x24fc28986710912) (w 0x1741cc849109ee 0x6063db826b0dfe 0x12fc25e83c10705 0x138426f895b096a)) (q (w 0x1edc02e801b0f12 0x18a413581810dfe 0x19bc03a80650cbe 0x38404f87b70ca6) (w 0x51400f89ce81c3 0x9c3678215028e 0x1284381826f05ae 0x3844358660828f))) (q (q (w 0x27c329805d0e06 0xe220c0c6ff0f6e 0x15642d48187869e 0x19c407083090302) (w 0x17437f87b50cde 0x63437e83888303 0xc0c33080ed069e 0x13dc16b88010c72)) (q (w 0x3840c0877d0a36 0x128404f86530e06 0x60637f805d0f6e 0x243c42e81471469) (w 0x1bfc04f87b700ba 0x13720a3c181033e 0x6060e784bf04da 0x1bfc3db805d0926)))) (q (q (q (w 0x27c51a890f028e 0x85627b84c083c7 0x73a110c4bf0fa2 0x78c24f822113e2) (w 0x174487885d146a 0x51c37f809f0f6e 0x155423887d283c7 0x14ac1a786b7096a)) (q (w 0xb5e0e789b905ea 0x127c24a82210ce2 0x51c07086ff0f6e 0xba604f865303c6) (w 0x60418bc05d08d1 0x51c37f87b705d2 0xdb40c8865e8303 0x12fc26d84dd04ba))) (q (q (w 0x27c3db8317039e 0x6060c081470dfe 0x11c44ad88430cdd 0x12fc3e883cd069e) (w 0x1224070805d0036 0x60424a8671093e 0x19c416b86ff0f6e 0x1bfc3db8181092a)) (q (w 0x194c0f1814701c2 0xd84097401b813e 0xc2c06084ad0966 0x1abc30884710bba) (w 0xd3c35b815d0aaa 0x194c0f180e1098e 0x1edc24a8671013e 0x53432340c18dfe))))) (q (q (q (q (w 0xf24400866e828f 0x1743088303089e 0x51c0c585550df2 0x194c0f180e10036) (w 0x144c27b834f013e 0x6e06086ff00ba 0x17637f805d0a25 0x127c3fe81470d5d)) (q (w 0x38437f87b700ba 0x114404f865303c6 0x6e00d85210036 0xf202ec7990a55) (w 0xc4c180401b8036 0x19b439a87cb097a 0x147c289403d927e 0x12fc0e7409f89b6))) (q (q (w 0x73a060c09f0942 0x199a070c09f0942 0x194a0a3c47104fa 0x1a5c32c414d8d02) (w 0xc0c380418190b6 0x1b6435c805f072a 0x197c30d852d0c1a 0x97404f84890036)) (q (w 0x30407084df04ca 0x1f40d48a408183 0x2902070c01b00be 0x3840de81a90302) (w 0x1e2c3068a4f0ca6 0x1e1c1e780090c36 0x18841fa865f0606 0x6c292863501b2)))) (q (q (q (w 0xc0426a829b0912 0x12840fb849f097a 0x268427c8517059a 0x38604f80c113e2) (w 0x194c0d0801b08c9 0x238404a87328303 0xc0c306885a8323 0x2141ca861b0ce2)) (q (w 0x1ff40c0819104e2 0x38426f852b08a2 0x6c225869d03ee 0x27c40e684a10912) (w 0x13e428b8299059a 0x27e04f849f0182 0x27a060c3c90801 0x275c323409f807a))) (q (q (w 0x6c2a540e18036 0x243c1cc85468303 0x151a0c8c01b076a 0x13dc02e41a18036) (w 0x6f61d887350ffa 0x28a20c8c191013d 0xa643be81e3908e 0x11444ec805d0a2e)) (q (w 0x23ea0c8c09f0322 0x1dc52781990266 0x67c07041338006 0xe640e780a505ee) (w 0x78e0f181a0814b 0x4ce04586d10265 0x78c0cf81090012 0xe6414c82d9014a))))))) (q (q (q (q (q (q (w 0x16c09982d8814b 0xb54312405b839a 0x151c0cf805b039e 0x29402e81bd08a2) (w 0x144c28b877d09b2 0x6c12189d90f32 0x16e1d683b50732 0x11fc02ec0031101)) (q (w 0x144c26c8259118a 0x16c32f809513b2 0xabc3e8899c80b7 0x29604a8259039e) (w 0x8c084c0030be9 0x144ca413390ca 0x14dc3888008837b 0x1dc0cc41e386b2))) (q (q (w 0x23ac3e8811f0386 0x6f40f18007039e 0xb3428987030266 0x70a099c51705a6) (w 0x236c0e787770fa2 0x4cc045809111ee 0xec41da8735014a 0x13643cc8703075a)) (q (w 0x145c16982cd0a26 0x27c0c889d900b6 0x16e336803d807a 0x27e3dd83330901) (w 0x1002052c1a70e31 0x13ac30c41338b6a 0x63c1c0840083c7 0xed426f42d5889e)))) (q (q (q (w 0xb663b7852c85af 0xa7a174c49909c1 0x222c12a429f8532 0xeac236430b84ae) (w 0xcce1cf846e862f 0xe521aec5ab0d55 0xd3c16c436d906a 0xdd64e4856685b3)) (q (w 0x1d8a1c0c3c90c79 0x3f448689b10a02 0x1c8436d85c30b02 0x165a1c1c3c90b7a) (w 0x1f1406183db0066 0x342e08a0706e2 0x1f5c355855b0316 0x151c346832f0296))) (q (q (w 0xe163d786708297 0xe2620b841b0b39 0xc241d5c7ef0d55 0xe5419a88708763) (w 0x23cc38443cd8726 0xf6600d861887a3 0x1c521edc7a30acd 0x1e6a1f7c1c9097e)) (q (w 0x3b450043f184fa 0xfee0dd894087eb 0x4f40a083430eb9 0x50c05081408687) (w 0x2b605980ac8143 0x188a198c6850661 0xc240604401883e 0x18bc1d8862c8183))))) (q (q (q (q (w 0x10e600d86aa882f 0x145c21fc3e707a9 0x2d4487444b90fa 0x13c19f4463833e) (w 0xd3c072433f8006 0xe8e1d1838681cb 0x28141f6871b0879 0x3340cd43ed9396)) (q (w 0x1da066c0950da6 0x101c48340778006 0xe5c1b58394887b 0x7d452487be86d7) (w 0x243c47c873683eb 0x19ba232c19f0006 0x19c2234c6710c9a 0x11aa23fc01b109e))) (q (q (w 0x20cc01e448d883a 0x68c314403d86fa 0x1e0a0d1c6470ca6 0x58c53244938596) (w 0xc5e29983168933 0x1ba199c5330665 0xbec35a406f8a62 0xcfe0e4833e893b)) (q (w 0x1dda250c7dd0f4d 0xbf43e444b3800a 0x2e600d80b88983 0x1dd2269c09511ad) (w 0x8421e44d58036 0x1be27f806e887b 0x195a26bc52f147d 0x33c47a44e58036)))) (q (q (q (w 0x13ae166893689cf 0x180227ac5330cf9 0xf240f1450b8232 0x59c01d81828a1b) (w 0x7c207403b82da 0x231a0b3c321090e 0x2662207c8bd041e 0x80c3d8451d82ba)) (q (w 0x149e01f816c8a43 0x2172294c04306b5 0x52a297c19f02fe 0x7641ba414b88ae) (w 0x62a1bac63f0c6e 0x1a243d945338ab6 0xee01d817c8a83 0x292a182c2690609))) (q (q (w 0x160c0044545836e 0x11941be89810dea 0x6bc323890f033e 0x1a1444b44658c52) (w 0xe7c33643eb87d6 0xd140a1439f8ce6 0x3fc07b872c868b 0x99c0e74547858a)) (q (w 0x226c295454b84c6 0x26ec2d184d08aa3 0xa6c09f44d18916 0x1c2c1c0429b828a) (w 0x86c44a43818036 0xe5402183368aa7 0xb4c4df43378dae 0x172c2d783708aab)))))) (q (q (q (q (q (w 0x115c4b943718792 0x12b22abc68d0d22 0x11e21b3c35f06ce 0x18e2100c20103f6) (w 0x107434845599312 0x22dc011805c8ae3 0x1aa202ec09504b6 0x40c453457b8436)) (q (w 0x1e3c4e18273122e 0x6c48e89b28b07 0x80c4da4589869e 0x65a101c7470d8e) (w 0x84c4f3459f914a 0x18e421687e48427 0x1a422d2c675021a 0x22020d8c3a10362))) (q (q (w 0x12b22d3c0090102 0x1a4c39d84770ea6 0xd2400d84710a5a 0x16be33883b50f42) (w 0x18e4077841f07fd 0x1ebc33a82b905a6 0x1aac29685b50d26 0x19c42d7867308e2)) (q (w 0xc0c18f80230042 0x19bc004801b0b4e 0xc0c51486fa863f 0x248431c841f0292) (w 0xe6434843ff8cde 0x18e420f83ff072a 0x15144908609033e 0xc7c329811b14a6)))) (q (q (q (w 0x19bc00480810036 0x52413b89c08103 0xc7e08d86090576 0xb4c28b84fb0f51) (w 0x107431c86750f2e 0x11943488415083e 0xffe1cc801b0e6a 0xc7a27dc1010cbd)) (q (w 0x274438c431f8036 0x209c00d80e7021e 0x18e18f865300c6 0x23bc0fa83ff1209) (w 0x18c0e881f103ce 0x18a400d82430436 0x19bc040800909f6 0x206326865880c7))) (q (q (w 0x18a080c0030201 0x24a2031c003000a 0x6439841e7800a 0x18c090831c83e3) (w 0x7d61658a1080c7 0x19ca165c73506dd 0x12a18ec6290ef6 0x1e2c1ab80510c92)) (q (w 0x844254404b80fa 0x43c0f340518906 0x59403c81948423 0x239c26c836c863f) (w 0x22a21b6c31b10ae 0x239c0f9886f003e 0xdae1b5830086df 0xdaa18fc1b7063d))))) (q (q (q (q (w 0x20ac191436b8636 0x168c48543ff83da 0x8d44f288e889f7 0x114c1ce859c8b47) (w 0xe6c213868d0d22 0x113a2d3c6ab0daa 0x17040ab87d70186 0x5942b545af8d56)) (q (w 0x724104893c8b67 0xad616982b48413 0xb522dbc01b1129 0x27a16ac3cb01ea) (w 0x1b9a1e5c9a9092a 0x12444045bd8522 0x1244b145bf872e 0x109a193c3270a6e))) (q (q (w 0x844037442792fa 0x6360d3818c8423 0x1444f0838d09bd 0xe1a1c6c4cf03da) (w 0x19b429685a910a2 0x7b400d8051071a 0x133c02f89e10606 0x61c336438d8cbe)) (q (w 0x61e32f89e10606 0x194c33780ef0319 0x21c04a88e70c52 0x14b435385a9030e) (w 0xe3416986390ace 0x133c02f81ed0036 0x7b412788b90cbe 0x1de444841878cbe)))) (w 0x105433b418d93c2 0x634473866f0756 0x7b44f083030036 0xc6c0e70cbe)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9150666050926625734784),(11,109412682498185),(13,129),(29,66497856775239131735425170),(30,1121528812796502220),(32,71333560143779537324466315),(37,936862535705043083),(40,1117024664486879398),(45,136905372663886),(46,8486434619096563007647),(49,13893034119),(55,126456119214201),(56,15089792453708613804042),(59,1035945575932190859),(64,13651626529326620885022),(73,932341341274325127),(79,1044962121505972430),(80,65288783350142316842197135),(82,4722506108203465580558),(86,66498631664601462463430801),(92,136354878382214),(96,1540287703248658454),(98,9187514495932623872204),(99,199018517487658),(102,932341340871843987),(107,116010826260627),(108,9187564033879257505968),(112,10469638176),(113,114363102273707),(114,2951834853758357159950),(117,15089576277628300705802),(128,113811735830663),(132,932357286340444295),(146,963857191877664907),(151,4132561606654650630150),(153,1932092074401251350),(163,126456051818547),(165,70370891915293),(166,157240766234646),(179,1040450275608510599),(180,2810167),(192,413),(195,1040432130713313326),(198,9187518980838741172270),(200,9187564034978701623374),(201,720663353365815311),(208,6174670880),(209,86871888756769),(212,86871620321313),(213,1585329197147217937),(214,6752228994339719725089),(216,576509136116850705),(222,100616455315591),(226,911232676960712175905661231149),(227,222104838832168),(239,727942899128487870845396770822),(241,70376529477682),(242,136904701239465),(243,100617059221639),(247,8523206506205483950226),(248,114363102060679),(249,8523364149785366216838),(250,55315034689386229911437448),(256,1612345298024603689),(257,9187564045975428710574),(260,128104917229737),(262,594274089419844137426158207116),(264,1035928531354460281),(265,128102769434758),(266,1121531013564309649),(272,9187564026180326891665),(277,172630640795674),(278,1121498023584923801),(281,100065759387671),(283,130304208887976),(297,199025429897258),(304,10470162465),(313,1085463728873529489),(324,13726043988679308509266),(329,170427993604118),(331,8486452634044761030790),(333,7969808679346279465096),(335,136904768463029),(338,11437526291494759424041),(344,14429577351),(346,1121496924475826326),(347,4462655056206179551408873255616652),(356,2103172047373022330904),(357,9150670554528199860422),(359,1049465170840576134),(362,856757880894989667786865983507),(363,1085497266461343889),(364,70375992582186),(369,75264635318065312367788238),(371,70372771119130),(372,1085494517749383337),(380,222656742391880),(386,132503232192687),(389,8486322025807343861928),(390,846849518089030855946956030024),(391,827042477460455760500823244872),(392,136903627759817),(393,136904701501641),(394,1085481323139948679),(395,1585329197415661585),(398,1585399019894145056),(399,716158662482206859),(401,1040449175492542598),(403,69521130766659260983132294),(408,132505983983792),(409,1585329197147611168),(411,8523368657784785199302),(412,15503646889),(415,53199119357152700186869899),(417,66800678634040638034854036),(418,70427898891316682393043092),(419,65289669010057027776749704),(421,3099408829990284967942),(424,1085497268072161446),(430,2744448),(432,199018182058061),(435,199018181959757),(437,8523364152535823220878),(438,8892371093253319475377),(439,8523364149785366216872),(440,414379550068416534),(442,569507429804454082030734794776),(444,9187564032779745624237),(448,13825138714),(449,1562815596989964319),(450,13208904651218371756102),(452,224306345467980),(453,8486475167988299972808),(456,571993284664942018605995933830),(461,1585337442880823328),(463,16107814993),(465,12322933991431280402446),(467,126458200178759),(472,4722830402015615115286),(479,8855378519866314465441),(481,3210107309380807507974),(485,9187564043225508987053),(486,995414828620832910),(488,1040432130981970055),(492,416),(493,576490992228941846),(494,13726043988679308247090),(497,8486470661086043586694),(501,1085495068377948360),(502,75264524642103368145567896),(503,1117025214175510701),(504,70372435509274),(506,576490991020924953),(509,65289410557456870878118033),(511,8523359645636050149535),(512,684626314170916880),(513,977399330801049742),(519,127005338452137),(523,569517100915863111478911614992),(531,26901403531150036876476422),(533,360331404120547342),(540,428),(541,1121523314298642585),(542,126458401448087),(543,16443400338),(549,136903359135890),(558,14832705692),(560,14362288217),(561,6493965560761608634401),(562,113811735576609),(564,203425087930418),(574,1121523862846406824),(575,15435989042),(578,13652220971491749609499),(582,12987084355170455969824),(584,132505379938449),(585,100617461899411),(587,132506654941382),(588,824246153520504977),(590,118210990121095),(592,8486466158589753491595),(596,1117024664486740134),(597,522465389557768218),(599,233653469462570),(601,8486326528306452881555),(608,1035949424760234190),(610,1040453024387563727),(614,172627352502319),(616,2596448044912875701541385454092302),(617,69521130766646066038259846),(618,1116992773346967574),(619,544997684231733304),(626,15435612198),(627,118761685672083),(629,9187559539074045223080),(634,62128313196576),(637,101252260268172000826359825),(643,576527280542253112),(645,8486470661088258408595),(646,70376529518642),(654,190221015179295),(656,100617193595030),(659,86871821664399),(660,13826089103),(662,3473536),(663,8117414156033902870561),(665,1932061834408574990),(666,213856219643910),(667,8486466158039661658246),(668,824246153520562329),(669,213308745809960),(670,222652312666118),(671,224851335921670),(672,64987289796530653948436616),(673,3449143),(674,824246153520488583),(675,299607785746815195682787483658),(676,3547451),(677,98967926202513),(678,9150670554528199868616),(679,968361891486376071),(680,75264524664624667032158396),(681,70372771094554),(682,1121523313090437255),(683,7600761199083632918560),(684,10470228001),(685,3514655),(686,576477796478664718),(688,828762947488833683),(689,218256548134952),(690,220455571390504),(691,3539072),(692,3187015),(693,788217906391629963),(695,3350823),(696,576527278596030496),(697,4722830383870988599310),(698,24181431311148993462222862),(699,3547439),(700,1585333594590093344),(701,1360143716006101039),(702,66526628151328),(704,3547447),(705,8892118861434395500689),(706,3416379),(707,9187564043225710379214),(708,126458199138318),(709,13208332681418425950255),(713,64685206127272410331078795),(714,576491542320398358),(715,3099395317538511470598),(716,218258695880776),(717,66526628208720),(718,224306009833544),(719,5903674262249538666630),(720,30830486416546749686562822),(721,616566985941785177053134708909),(722,9150553421901130760224),(723,1837539022013202457),(724,3481935),(725,3514703),(726,3383639),(727,576501436381388819),(728,170435509944375),(729,788217906391654539),(730,3514711),(731,4026875930),(732,62127708831773),(733,157785422118938),(734,8523229028602338467990),(735,113812742430862),(736,3514715),(740,13577844031893807947847),(741,188022394642454),(743,194067829284890),(745,70374918905882),(750,3416427),(758,4132561606655254822952),(759,132505983885488),(763,3383667),(764,3416435),(774,3449191),(777,1040449725315334286),(778,1612416766616289350),(779,132502963200105),(780,3408000),(781,3440768),(782,136351656902713),(783,576517383058546767),(784,114363102494918),(787,103916198355110),(792,131955220938833),(798,190229336703002),(800,115458788237401),(801,963883580156223566),(802,10604478491),(804,114363102224523),(805,118761685377159),(806,203416564064306),(810,190221686292511),(814,6715330993791345016878),(818,1117010367546597430),(829,1035907085978181711),(831,972895727415115923),(832,157232310509590),(833,95667176218673),(834,14832836817),(836,119311441690777),(837,11437373169657520209951),(838,70374918914080),(839,1842020078430904330),(840,70374650413088),(841,3481959),(842,70375656964134),(845,1117024664487002310),(848,977397681265098894),(849,203416228479031),(850,116562259992721),(851,3547423),(853,3506304),(857,1585329197147168785),(860,166029477404686),(861,968374535870169230),(863,132506722082992),(864,118211527385238),(865,8892366588004559020166),(866,65289853522526062416937096),(867,1121528814205984944),(868,8486470663288824971407),(869,127558852468911),(870,540493534781161518),(871,1121523864993988761),(873,932341340871843994),(874,3514721),(876,3481903),(877,3449175),(878,26297162157915291007500302),(879,26599578080260235488083990),(880,2547999),(881,4722830383871055749134),(883,1040432131183337622),(884,1121530462063755417),(885,932341891634380959),(886,213310893555784),(887,720663362091032723),(888,932332543839166598),(889,788217356300238987),(890,87420973473870),(891,932341340804694166),(892,3416411),(898,26599578080259685329543182),(899,1040450275608510671),(900,1040432130981970062),(902,13208413754460270542886),(903,923333041904107668),(905,118211795427475),(907,16443138194),(908,576478346570022926),(910,131955691233424),(911,1040445877024596103),(912,3449203),(913,968361341596418201),(914,833263249520951440),(915,576527279736946744),(916,118208171532426),(917,1121514516997619865),(919,166029410222094),(921,96218408665226),(924,136355885293748),(925,3481963),(926,103915594293390),(928,199018853031983),(929,8892371093253386789040),(930,8892272009660383592600),(931,136905372786854),(934,70372771119151),(935,1823983689688825871),(936,11437765008663691845682),(938,136349642858551),(939,1040449725315760270),(940,770203507882049675),(941,118211594215559),(943,936862535503962271),(944,9150670557827942711496),(945,203417436479543),(946,7932924198398517813393),(948,1884259),(949,9187577558973267247304),(950,616566683083077915697698963595),(953,8486326530506415587462),(959,118211594494102),(960,10551929440923711389721),(962,70374918864975),(964,1121528813870252208),(967,788217356233130129),(968,132506654793897),(969,12322888959833657188366),(970,1035925232752582790),(974,4722911466257004249113),(975,118761685926023),(978,8486475169637500305608),(979,8486466158589753508040),(982,10551929453568162258970),(983,13208413754460270772294),(985,65289927079803932852248712),(986,136904701575337),(988,136904701305001),(990,1121530463808970968),(992,172626681389087),(993,1080992019110232231),(994,190221686226975),(995,74961333870937287085834423),(998,827009236169709322316370542671),(999,10470252679),(1000,1099008064873668765),(1002,23220379677),(1003,576478346570055702),(1008,1540278906819895321),(1009,6457076583911337951382),(1010,66526359715872),(1012,1040450275608494287),(1013,8486497688185728516296),(1014,4381495706021261461097490666356870),(1016,968375087236817043),(1018,544757697290793403921059741836),(1019,118211594018951),(1021,972895731106177177),(1022,14832697501),(1024,118761685942470),(1025,132506990485703),(1026,132506990485680),(1028,1504253408134668358),(1029,123624987840968476690931730),(1030,118207567044679),(1031,15503794342),(1032,132506989699153),(1033,1040450275608019079),(1034,968358042658750598),(1035,824246703410593945),(1036,12618036865563303231567),(1037,14430118089),(1038,127008090284233),(1040,1040450275608092807),(1041,11142554083882458021935),(1043,100616455241874),(1044,1040432129304051847),(1045,127005875232903),(1046,1121523315238314134),(1047,136905572950073),(1048,109413756493959),(1049,136903762043084),(1052,136903761952921),(1053,136904768413877),(1054,70376529608786),(1055,10469253151),(1060,12684951709),(1062,87971601760283),(1066,1121530462130856089),(1067,127558852731087),(1070,10604478497),(1071,1121528264047395029),(1073,932325396946477190),(1075,136905641001160),(1076,79167052046361),(1077,10551929453568162258958),(1079,819750800968704143),(1081,70374918799389),(1084,932353985255563403),(1085,199018181902347),(1086,14564352146),(1087,1040449725315375251),(1088,113812742193290),(1089,9187577545775973195927),(1090,1117024664487125199),(1091,1121523315305160857),(1092,188022394642502),(1094,14564319433),(1095,9187541526327085113532),(1096,136903694672053),(1102,824246703410585742),(1103,116008611299462),(1104,972895730300936330),(1105,972895730905047175),(1109,87421711769734),(1110,224852208476166),(1111,1639371844329545772),(1113,1085463729074946190),(1114,932356186829086859),(1115,8486322025257252274310),(1117,1085463728604979342),(1118,127558852403369),(1121,8117414157133615882380),(1124,1085497266528559277),(1125,96218677100583),(1127,9150670557827942441133),(1128,968389931650171026),(1132,96218408771726),(1133,8486326528305781686415),(1134,8486470663288824971398),(1135,1040432681274695830),(1136,7933036814229268979851),(1138,968361891486474387),(1139,127008023109798),(1141,8486326528305781686406),(1142,31131758528153741401669642),(1143,576487143736950822),(1144,170428060852262),(1148,100615985488010),(1149,963870386017198219),(1150,824246153319137418),(1151,828762947891486858),(1152,10551893412126692392977),(1154,131951059410991),(1156,1121528814205796553),(1158,12617969311018801094687),(1159,10604380193),(1160,1504264403250921486),(1161,113260301246479),(1162,788217906391597191),(1163,788217906391621767),(1164,14832787611),(1165,96217938935951),(1168,87421443252359),(1169,824250002012627091),(1170,1117025214175502509),(1171,16443400371),(1173,183623811194950),(1174,183623811194894),(1175,66496823744058005491163275),(1176,968383331963191431),(1177,510083890325488161882828259462),(1178,126456051818550),(1180,117112015798416),(1181,1585329197416046624),(1182,96768768704678),(1183,1121528813870317781),(1185,132506722214096),(1186,1121526065158389941),(1187,190221686267930),(1188,614089594226320047600206848140),(1189,1121515066820583590),(1191,131957033476281),(1192,199018853187631),(1194,75264487744112721684529319),(1195,12322785372643577421855),(1197,8597218685024632193230),(1198,96768768655499),(1199,101167352152230),(1200,576949579437753854169768378502),(1202,1044952773643403353),(1203,614088687900872197106937569428),(1204,119311374590104),(1205,1121528814205788361),(1206,12322888959833657434129),(1207,23575750664013640577925126),(1208,196819561537574),(1210,15906463915),(1212,8523224525001301680266),(1216,824246703410618515),(1217,69521130766659259036942470),(1219,515045625596326952285665640474),(1221,100617193644201),(1222,6789226074074862731402),(1223,113811198722191),(1224,828762948898177171),(1225,1121523862846480534),(1227,824246153319178382),(1231,1117027412192166038),(1233,62871780364736984255660168),(1235,1085463728873414798),(1236,1121528813870252205),(1239,8523364137141049614495),(1240,170428060852246),(1241,576504187979350030),(1242,9187564043223361241256),(1243,1085494517682217105),(1246,62871780292669494613074056),(1248,70372100005914),(1249,788217906391629969),(1250,932341891634380939),(1251,87421711687819),(1253,1121530463808970936),(1254,1751930493697449994),(1257,23220338717),(1258,1747430194014388253),(1259,70374113148957),(1260,1121531013564604623),(1261,70375321452586),(1262,70375656996906),(1263,103916131229862),(1264,127006882062511),(1265,101167352111273),(1266,1121528813870096557),(1268,4722722284834474082321),(1270,1121528812259319953),(1271,1121498024323219628),(1273,576511335677034527),(1274,132505111232685),(1275,8560329681782592356519),(1277,113259361722383),(1278,995410430440046736),(1280,70370891915286),(1281,235851150450758),(1282,1121528813870317752),(1283,70373911822362),(1284,190221350682650),(1285,66498483964537087903039633),(1286,4787193422950786419168146399404172),(1292,70372771160090),(1294,203416228519991),(1295,7674566190327541407759),(1298,27179311110),(1300,1278045),(1302,190221014786059),(1303,98967926169768),(1304,1612345848115945519),(1306,10604445729),(1307,103915392925853),(1309,1103508916796055759),(1310,1040450275608486038),(1312,70370891915278),(1317,824246703410520199),(1322,126454307012635),(1323,9150666051476381884584),(1326,12322934004626561294350),(1328,9663946777),(1329,11142761248908380553254),(1332,116010759012502),(1337,10201727009),(1338,188030850367510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394391,get4 s2394391 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394391 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243c0ae841d0dbd 0x239c3af866f0ca6 0x18e40d38900849f 0x1aec08986a70ca6) (w 0x93c33683230ace 0x12a413584d90c52 0x209c073818d0cea 0xc00380450092)) (q (w 0x61c12c8733145e 0x1b2c0f6801b0672 0x61e32f89e10606 0x63638c808710d1) (w 0x194c4f481130351 0x234044866d0646 0x39c1e887090036 0x103c254826b0c52))) (q (q (w 0x197c0f6818704aa 0x194c21187048113 0x41408a866f0c72 0x18a404480090232) (w 0xc0c33a84a904d6 0x103c0f6825513c2 0x61c384805f07a2 0x63432940898cbe)) (q (w 0x41408a83230c72 0x17c0f6801b0232 0x13ec1d1411981ce 0x1ec3368629031b) (w 0x1b3408c8009011a 0x6c151808909fe 0xc0c365848908e6 0x1c2402f83d113c2)))) (q (q (q (w 0x7b40c3825504ba 0x3bc05240898cbe 0x25447386530cde 0xb4c31c818d0cda) (w 0x98c33980510c52 0x1b9c14881cf060a 0x17c12e808911be 0x61c3848255081e)) (q (w 0x1b2c4f084890606 0x14632f81ed0036 0x13b2044c9050d71 0x14d42cc827b078e) (w 0x12ec2f685e70bd2 0x4411781ff0992 0x934477832d0066 0x1a4c2b3857712e2))) (q (q (w 0xd8c30c85f90a5a 0x24aa052c47113b6 0x115437640ef86ba 0x14c4237411988a6) (w 0x6361e4866e830f 0x120a0d3c9270819 0x14cc35541a993ee 0xb520ffc01b00ea)) (q (w 0xe14339422f82ae 0x9f412283da849f 0x11ba122c01b07e2 0x6c23542558036) (w 0xa4600d850884f7 0x132a16ac01b0a09 0x6c23643058036 0xd7600d8466865b))))) (q (q (q (q (w 0x1a321b1c01b0e31 0x6c2ca43858036 0xe8e00d879c871b 0x159a1d5c01b0a0d) (w 0x6c30d43c78036 0xf6e00d852c87a3 0x1f5a207c01b0f09 0x6c30f44238036)) (q (w 0x119e00d869088ab 0x1a52235c01b10e5 0x6c41e446d8036 0xb9e00d82e688df) (w 0x1d32254c01b1365 0x6c4eb44bb8036 0x71600d81c48997 0x23ba267c01b13b9))) (q (q (w 0x6c4f944fb8036 0x141e00d86e28a0b 0x2862284c01b140d 0x6c393452d8036) (w 0x600d80008a63 0x15ca299c01b1401 0x6c1cd45678036 0x15ce00d85d28737)) (q (w 0xfd21f8c01b07e1 0x6c1d843f58036 0x165600d89da8763 0x52a16cc01b05b1) (w 0x6c246414b8036 0x157600d855c891b 0x78a20bc01b082d 0x6c2ab41e38036)))) (q (q (q (w 0x134600d84d08aaf 0x27021bac01b06e9 0x6c52045998036 0x154e00d85528b87) (w 0x169a286c01b0a19 0x6c0d845a78036 0x16be00d85ae8363 0x2922b8c01b0ae1)) (q (w 0x6c07740a58036 0x8dc26f89548037 0x95c0f682ad0502 0xac05780b10142) (w 0x5040a18005040e 0x28606782ad0192 0x73c291851f0481 0x89415682810a2e))) (q (q (w 0xac05780a90142 0x140a08143040e 0xab406780c9000e 0x156c42e814c8057) (w 0x1f0432940a18872 0x44c21b81a68153 0x2be16986e90e56 0xa0c01580c90689)) (q (w 0xae16988910a36 0xf6a067c0950c25 0x94c33840ef8b52 0x69e22b864e829b) (w 0x1bca103c4150a31 0x2394130423782ca 0x67c0cd80831236 0x2402486ea84a7)))))) (q (q (q (q (q (w 0xe3212bc0950eae 0x11c4257428184fa 0xe2c3d242ad87b6 0x12d416c866c868b) (w 0x15dc35c42d9842e 0x78a257c65f078e 0x152413c84cd051e 0x5b40bf44cd878e)) (q (w 0x274c327416d9186 0x148e24589708a3f 0x8222e2c93d0cbd 0x72c2754209841e) (w 0x13ae36c83da841f 0x22242e6c5b50871 0x19bc20a84870606 0xd0410484a48ba3))) (q (q (w 0x11bc0a3850c8413 0xf2427784f912be 0xf443908468828f 0x24d42eac27d0ba7) (w 0xd561aa88ec8baf 0x25c44a884cf0972 0x199c10d827f04f2 0x175c50e84ed0cd2)) (q (w 0xf6c39d860d0792 0x257c33783d10e42 0x824252865f0396 0x51c28a84890682) (w 0x16620a3c66f0ba2 0x2041ba8139109a 0xaf413e890d01e2 0xff407383d10e42)))) (q (q (q (w 0x197c20a84390b6a 0x12e413f83548103 0x25c44a8864d099e 0x199c49a821b099a) (w 0x18341e480810cd2 0xf4439083db0e76 0x292078c65f0cde 0x24d410d895108ea)) (q (w 0xf6c39d80810cce 0x16d444480f10cbe 0x19bc20a83c90872 0x19742df805c8103) (w 0x165a078c6630486 0x1954516836107c2 0x11bc13f80f10ca2 0x24d422a864d060e))) (q (q (w 0xf4439085c10cce 0x4c18183db0e76 0x16d41e483fd1112 0x105404085d50872) (w 0x9dc23440138cde 0xff407380130576 0x10e41e885b50e42 0x120c33783c9082a)) (q (w 0x1aea009c147129e 0x5945144081810a 0x20c1c2819d0e66 0x1d44073862904a6) (w 0x18e413e89b10d66 0xaf421b84150cc2 0xf442a184390daa 0x2374040862881e3))))) (q (q (q (q (w 0x209c53486b301a6 0x6f408f86390576 0x1b5421b841501e2 0x19c400986730872) (w 0x3c626187d08103 0x1984078820f13dd 0x52c1fa83010c8e 0x10bc21986530c72)) (q (w 0x4c21b80810a1e 0x4c21b8081146a 0x198413e847e8103 0x19820a3c4ef01e3) (w 0x197c0dec6711462 0x82628a84890412 0x51c129c20f12bd 0xf4430682090102))) (q (q (w 0x6a040c08104a6 0x239c181866d073e 0x4e0098081090e 0x197c040c27d0b31) (w 0x8260a98572828f 0x2822129c5cd0b95 0x4dc05b42bb8066 0xd562e38254860f)) (q (w 0x24221bac3990b35 0x19c28343e1897e 0xfd612e82650cbe 0xee61dc826d09c5) (w 0x5e422881490ae5 0x8e411d82610a56 0x19bc25f880504da 0x9b426f43fd833e)))) (q (q (q (w 0xc043e88261076e 0x10ce25f81cd09fa 0xa041fb827d03c5 0xeae33786750756) (w 0x1374244841d0a61 0x19d425f826d0cde 0x13bc25f87d104c2 0x103c33c44758756)) (q (w 0x141c1a883c90596 0x5dc0cc805f10de 0x243c32f852b08a2 0x9b4132823904c2) (w 0x201440183fd04ba 0xeac277847505fa 0xa8c33784bf0392 0x250c2954177833e))) (q (q (w 0x1f4417b83410676 0xcee0e68739097e 0x1a240a083e90ff5 0x1564248810d033e) (w 0x98442e88c9076e 0x73416d82f7097e 0x20021a8c2a30392 0x11643fe83ab9006)) (q (w 0x8ec130833b1292 0x12fc0cf81cd04da 0x24020833e87fb 0x7240e687fb022e) (w 0x14c461803a822f 0x59c49c811710ba 0xfcc1f3899f1476 0x67c0e6852b0e72))))))) (q (q (q (q (q (q (w 0x59c08b840c867f 0xcc41f2826110ba 0xfbc219833f08b2 0x12fc1fe89f5100a) (w 0x5dc1a88117833e 0x6cc514837082cf 0x614095809b063e 0x5de0b281968137)) (q (w 0x157c0bb809b04c1 0xb0420e85630a8e 0x240178675058a 0x45c3378755044e) (w 0x11aa017c19f02ce 0x26e3238a29069e 0x19b4112824100a6 0x12fc13682d70b06))) (q (q (w 0x67c0b38755000e 0x1c3c1a1817c8367 0x6cc13080db02c6 0x67c0b38755057a) (w 0x14ac27784aa82fb 0xe842cd41b3897e 0x11443fe83150cda 0x163c51282f30366)) (q (w 0xb141608563038e 0x18a41308675035e 0x2c08b866f044e 0x5f4017892102ce) (w 0x902005c1670eaa 0x9b403c804f0eb2 0x1074129402f897e 0x2c0738675009f)))) (q (q (q (w 0x13a005c1170cde 0x19bc329867501fa 0xdd2005c00b022e 0x12fc33a88c91452) (w 0x2c1a8866f05ee 0x13e3ea86468017 0x9cc32f827d0975 0x8d417b82ed04c2)) (q (w 0x1faa08bc2f710ba 0x1174027866f0d12 0x13c10a852a809f 0xbc112824100ae) (w 0x1be442e819f0b06 0xb5c363855907b2 0x2c08b826104da 0x127c1dc402f897e))) (q (q (w 0x197a027c4bf0442 0x16640048167922e 0x230c0bf814902ca 0x143440d866e82fb) (w 0x5fe277849f09c6 0x19c40f1881d0319 0x144c277817f07ea 0x1ff441c849f00b6)) (q (w 0x298431c862908b6 0x12fc017804f04fa 0x8ec363417f8016 0x14ac27780f102fa) (w 0x298431c827d02fe 0x13c48784bf0546 0x67c0058117005e 0xbe1cc84668017))))) (q (q (q (q (w 0x12fc00584150aa2 0x45e40d8344809f 0x45c337827d0a19 0x9944da411786fa) (w 0x19ba0bec1c90d8e 0x242439083450ec6 0xdf40be811707a2 0x13bc27b804f00b6)) (q (w 0xbdc25f82a30a56 0x13c1f087fc809f 0xe6422881a0822f 0x13e027800b022e) (w 0x200c24b41178676 0x63625f87fd02ff 0x14cc3aa87fb0ca5 0x1034073827d071a))) (q (q (w 0x61c40882d4835f 0x182c2fe86d5083a 0x13bc00587630bee 0x12fc17b818d0a56) (w 0x61c0d7866e830f 0x13f41f381170016 0x634295804f039a 0x1d520c3c4bf05ee)) (q (w 0x14cc1c6865b0ff6 0x19ba0d7c40d01ce 0x61c13e81af0a1a 0x14ac27784fd07ce) (w 0x12fc00581cd031a 0x45e08b804f05ee 0xf1c2bb857b0ce1 0x24941f7865f04ba)))) (q (q (q (w 0x14aa027c04f022e 0x73427e83010bde 0x103208bc4bf100a 0x124434481878d8a) (w 0x2c41db828101ce 0x12fc0df826d09be 0x84c0c340b1809e 0xb6c05841879026)) (q (w 0x2c60e482a3039a 0xf5406582130285 0x4343fd8821030e 0x50c20a84668287) (w 0x61e26f84dd0732 0xb6c00584bf07de 0x6360e681c90546 0x1a143b084c50aad))) (q (q (w 0x1fb20d7c45d082a 0xf5406589191262 0x6bc3fd841107ca 0x63411c852b08ba) (w 0x2c40dc810d133e 0xb6c027800b097e 0x2c60e482a3039a 0x147a065ca290709)) (q (w 0x26c4065841d07ee 0xf1c1ec85810df2 0x2c4027800b0cde 0x269c0f782588163) (w 0x12440ff87130cbe 0xfbc26f866d014e 0x194c322826d05ae 0x29e25f81cd037e)))))) (q (q (q (q (q (w 0x105417685cf04a9 0x24e41cc8143022e 0x233c06784df09ba 0xb6c00584bf04ca) (w 0x4340e482a3039a 0x61c46740cb828e 0x73416d84bf04ca 0x10404b40cf8392)) (q (w 0x2954124836f04ba 0xf1c2b382ed0aee 0x33c32f821b0976 0x5240ce805f0562) (w 0x29c0dc810d0196 0x2c25f81c9039a 0x106151827d009e 0x75c053ca25038d))) (q (q (w 0x86c124872f03fa 0xaac0fd80a68197 0x17c030819d01ce 0x15dc2c086290196) (w 0x19141e3828b0372 0x9f42cc84bb0292 0x6842b881a680c3 0x197c13284df0732)) (q (w 0x2c4020866f00c2 0x13c00584bf044e 0x191c0a980808083 0x6a030c2650cbe) (w 0x74424380a78606 0x1604151861d11e2 0x19b2058c399078e 0xfbc26f80b10e8a)))) (q (q (q (w 0x10402784bf00c2 0x13c00580e08083 0x19142bb88228017 0x197c04083c70292) (w 0x2a030c25d04ca 0x12fc03084df0732 0x532005c041009e 0x1061be83db0e76)) (q (w 0x85c020888f00b5 0x5f40e4830b0b46 0x137426f82a30016 0x18345184041897e) (w 0x197c04083d114aa 0x13c26e84890082 0xa8c25f800b02fa 0x29540ec84fa8083))) (q (q (w 0x99432f80810436 0x5f4027804104ba 0x2e15184bf0016 0x10633689fb0b11) (w 0x137a027c3a506b9 0x14c2030c4bd075a 0x19d415e840b08c2 0x24244b384890682)) (q (w 0x12440bf880309b6 0x14940e583d50ffa 0x217451a80dd08b2 0x6f2058c90f033e) (w 0x269c1e8865f0c1a 0xb2c13580988197 0x136c48484890196 0x88c0bf8803100a))))) (q (q (q (q (w 0x1c24987fd0922 0x28d422c80b1000a 0x734292890f10ba 0x9b402980be8163) (w 0x9bc25184e08197 0xa405880cb039e 0x243c51a87fd0922 0x2c642e8459033e)) (q (w 0x23944e3854f0011 0x33e0a481788197 0x90c34189210011 0x50e1e4830c822f) (w 0x54e31984570411 0x28143de829d039d 0x1ba0bec26904ca 0x4840f3417f8202))) (q (q (w 0x61e431890e8243 0x239a0c6c0d107ad 0xe5a0d3c76b1106 0x101445180d110c6) (w 0x6ce2028800835f 0x17c32980e706c5 0x67c0bd81a2837f 0x6bc01f8039037e)) (q (w 0x240d983e507d2 0xe5c20288a301a2 0x1a040ae85ba8347 0x68c48783c10692) (w 0xf620d1c0e70ca6 0x228c44f41af8df2 0x217c05c41b3880a 0x1a941da81bf91ce)))) (q (q (q (w 0xabc20288a3072a 0x6ce0d981a300fa 0x6fe20288a3037d 0x72e3e185190171) (w 0x6fc0e581a71109 0xecc1f384051146 0x6cc1ca86a5076a 0x228c00481a300fa)) (q (w 0x68e0c680d1080a 0x24ba099c1330871 0x10240c641a78376 0x19d20d1c1a30367) (w 0x8408441bb8ae2 0xbfc0d181290032 0x96a084c0d107a6 0x11c435141298b7e))) (q (q (w 0x19641e887210782 0x2820dfc1a30ca2 0x2712050c71d034e 0x16fc02380a106da) (w 0x48c0f9898f116a 0xf9447388a1003e 0x6fc19b880107d2 0x10140d180d101ce)) (q (w 0x2712050c1090812 0x7cc1b6808d0b7e 0x2342df88b6837f 0x6fe45081bf03f2) (w 0x11c0d3885d0a65 0x6fc38e807d072e 0x228400f81230c42 0x34405081a301ce)))))))) (q (q (q (q (q (q (q (w 0x20041f283e905fe 0x48e08484050812 0x63a094c08d0251 0x156c330815d048a) (w 0x39c094865f0872 0x42409184090142 0x641cb40a18346 0x34405083590012)) (q (w 0x1014204880105fe 0x47c1eb40198212 0xd52050c01901a2 0x1692084c3990b5a) (w 0x10241ca839900b6 0x3441be86f5080a 0x4240f841238032 0x19bc093841f0fc2))) (q (q (w 0xf0431c86610246 0x227a084c0a101a2 0x112a091c019023a 0xaa415e861d01a2) (w 0x764338412781ce 0xf442a18661024e 0x49c45b865e824f 0x48c045811d0142)) (q (w 0xefc2b5408b8032 0x215c0f9833d04ae 0x284068808b0fd2 0x640918405023a) (w 0x48c02383570092 0x23ec1ac40478212 0xf4a045c0a1008e 0x344023808b05fe)))) (q (q (q (w 0x11c08683d6808f 0x16ca023c0d10032 0x1bc41cb408b836a 0x11c0d983d7023a) (w 0x1cba023c01901a2 0x8444040d180be 0x24600c889f0122 0x28447d840910f1)) (q (w 0x640488047033e 0x11c086818c808f 0x10c435040198032 0xbfc1ea4047880e) (w 0x28606e81788123 0x12ec29a82ef13a9 0x20413e8151029e 0x28f2084c1d303ae))) (q (q (w 0xad200cc7070032 0x8c46841238216 0x56c0c540238eb6 0x3a4075412780d6) (w 0xd8c0ab807081d3 0x169c09380e90312 0x1a9c3298639146a 0x13bc4174071878e)) (q (w 0x3a60f1838d04a6 0x22075c7690b29 0x12642a28129938e 0x56e1c0866e82a3) (w 0x1d9203fc07f0339 0x10b41c24179836e 0x1424c8932831b 0x45608a8163000e))))) (q (q (q (q (w 0x1b6039806d0a69 0x1ce143828f0a19 0xc40ab80110b41 0xd8c21181330836) (w 0x278a099c3c904a6 0x20242cb415785a2 0x12a4224844f0062 0xf2421084190696)) (q (w 0x63e20f82548063 0x273408c41a38742 0xe142ad839d024e 0x6a0d3c43908ce) (w 0x117c08c81b38656 0x72e4c8895e837f 0x62615386e10311 0x1dca077c0ef12ad))) (q (q (w 0x12d429541cd8486 0xe6412e80be83a7 0x1b9c15a800083df 0x6e4042819483e3) (w 0x7ce0cf88e4832b 0x9d20a5c1a50295 0x7240fb41a59316 0x7de29686608393)) (q (w 0x72c24481d112e1 0x203438641f98a36 0x1a4c1ed41fd89ae 0x20241c4421392e2) (w 0x3de07b83f91016 0x8560f680871175 0x18aa110c35310f5 0x24a112c083012a)))) (q (q (q (w 0x3340cd8009003e 0x245c2cf401f812a 0x152c17a80ac8127 0xbdc0c140ad90ba) (w 0x72439940cd80a6 0x74423641c98446 0x8d618484a8844f 0x3b616380ed0311)) (q (w 0x3b20c4c5bd11bd 0x10a42cb40ed84fa 0xcb41af8033078a 0x62c3e289d304f6) (w 0x115c2ad85c10daa 0x8ee13782e88067 0x1bb2120c42f127d 0x49c4e681a7084a))) (q (q (w 0x243a122c4390ab6 0x9414d424984c6 0x3340e742558222 0x39c15440cd81b6) (w 0x620fec1d903fa 0x2d2023c613008e 0x66a05ac0bd06ee 0x2f608e819f0562)) (q (w 0xd1a08ec7330cbd 0x14c18081cf0632 0x192c05b405380aa 0x2f4487819f004a) (w 0x28d212bc0bd146a 0x37c029426d817a 0x9412a8145027e 0x95c1368111121e)))))) (q (q (q (q (q (w 0x2f442e80bd033e 0x1404887f680a7 0x1540cf8025016e 0x14c487885d0d12) (w 0x14e05e8a35017a 0x28d212ac0bd121d 0x9605e8255004a 0x96412d820b145d)) (q (w 0x1e7c048830084ab 0x4fc06f8005093a 0x28d4012819f0222 0x141a048c0bd10ba) (w 0x73c133865f1226 0x20c409e866101ba 0x243c42e8a35033e 0x73a09ec67104ba))) (q (q (w 0x8e409e82990416 0x67c00e8321016a 0x1a943448111004a 0x243c51a80910862) (w 0x104a00ec0bd00a6 0x21f405e8a350222 0x5b40488005003a 0x244342868906ee)) (q (w 0x2f40298a3510ba 0x202002c19f0006 0x92a00ec65f0292 0x16ac2bb838703de) (w 0x73c02b8439078e 0x7440f4813b0606 0x248c2b084b30f8e 0x67c00e86610926)))) (q (q (q (w 0x17c086878f0cbe 0x1a2421884370cda 0x35404287fb086a 0x66c2ac826102d6) (w 0x65c2ac810d033e 0x762ac810d033e 0x66a012c4bd0419 0x984086801d00f2)) (q (w 0x6200ec19f0ab2 0x246c0a34053882a 0x65c0cd88e50292 0x740bc8661033e) (w 0x1e600e89c70e52 0x22048c77f0601 0x67c0bb800503e6 0x7403c8a73021a))) (q (q (w 0x1e6139865e803b 0xc041b9867f02f5 0x67c3d983fb0156 0x14205ac0db020e) (w 0xc0c19281f701de 0x5743368399000a 0x60c17684350ca6 0x67c34483770d0a)) (q (w 0x7442e8a3501b6 0xddc0bd80d50826 0x36c05a86890d0a 0x217451a819f020e) (w 0x10aa05ac01d121e 0x9742a5865f1226 0x37409b852708c6 0x28d40cf803b0a5e))))) (q (q (q (q (w 0x243c42e804d0cda 0x3be0d7863c817b 0x197c02f80ad08c5 0x4d409885530aba) (w 0x3bc1e0841301ce 0x5741cc80bd05da 0x2d4004804d0ca6 0x1a14487885d000a)) (q (w 0x19b2056c01d146a 0xe6405683030036 0x19b41cc80a68037 0x194c0ae80ee814f) (w 0x6c20583c1003a 0x9bc231401b814e 0x5ec2938849004e 0x13451a819f0076))) (q (q (w 0x243c42e80050012 0x1c4c00e80b1003a 0x7442e8a3501be 0x6c17e82ff0776) (w 0x60c05585408037 0x7dc17687fd0076 0x194c0ae885f0002 0xecc1da8005033e)) (q (w 0x6442e86a501be 0x28d448783af0d12 0x217200dc01d0036 0x21c32f40a78ffa) (w 0x1d844ba89a68157 0x38c12d40ad810e 0x74487808704b2 0x19cc38681d10036)))) (q (q (q (w 0xe4c1ca8303015a 0x243c1e8860d010e 0x7433886750036 0x2d62738772815b) (w 0x19cc05a81fd0cc1 0x28c15e84a709c2 0x36c3d98141004e 0x140cf8187020e)) (q (w 0x18341e3858110ba 0x19c433a890f07a2 0x76447840a38cbe 0x2d40a08661057a) (w 0x140cf810701b6 0x1bc33040b58cbe 0x13405d825d0af6 0x197c05180b50012))) (q (q (w 0xf1c2bb8581015a 0x6c4878005033e 0x74338867510ba 0x26f42a080088147) (w 0x217405182fb0052 0x6c4878005033e 0x1403740a3803a 0x287c39740ad8cea)) (q (w 0x2b433081d90af6 0x67c32f83c70aee 0x10c418080550ce2 0x217400d890f086a) (w 0x5b2056c01d0146 0xf340138249146e 0x2b404380b70176 0xc0402a819f0096))))))) (q (q (q (q (q (q (w 0x6c48784350862 0x28d400e80a310ba 0x7451a40a3803a 0x1d8417e83aa815b) (w 0x148c29488ca816b 0x1ff402a867306f6 0x10c421a86890a9a 0x104403d8814817b)) (q (w 0x1ebc0e8830304b6 0x2f405a86730a46 0x85c10d84b50cbe 0x11c41a780c7095a) (w 0x19d4487885d000a 0xf4430683d90bba 0x6c00e866d0ce2 0x2122051c0ad0146))) (q (q (w 0x149c056c0b7004e 0x1ff205ac17b0306 0x198205ec85d0622 0x39c08982bd0502) (w 0x150416783e30a36 0x130417d80291002 0x217400280bd0fd6 0x67c51a8437121e)) (q (w 0x112c4ad86ce817b 0x44c3308281057a 0x10dc00283e301ce 0x23741fd838a81c7) (w 0x38c08380db0e26 0x10dc487885d000a 0x35450540e3946a 0x36c389840d0602)))) (q (q (q (w 0x185428940ef820e 0x1034208843f0606 0x4b4424803a8223 0x11c41e8860d0222) (w 0x3bc00489bd004e 0x217400280e30622 0x28d421b8671121e 0x6c051819f017a)) (q (w 0x10d41fd40a3803a 0x1b9c04c8024817b 0x67c11f852d0cc2 0xdea012c2ed000a) (w 0x34c43f802506b6 0x1540bd81830292 0x67c05e83010ffa 0x41c003801b003a))) (q (q (w 0x243c06d80a30e26 0x9600e885d003a 0x28c42e881d0ff9 0x9ac32f4099803a) (w 0x6c0cf80b48147 0x140128009009a 0x26400e890f10ba 0x152c02f84ae816b)) (q (w 0x4b405f80b704ba 0x24026801b033e 0x3744878005004a 0x2f600e885d016a) (w 0x9c05f820b0289 0x6c0cf80bd1092 0x140128009009a 0x2f600e885d121e))))) (q (q (q (q (w 0x73c180823d1419 0x2dc05d80270052 0x37c05e852f0a4e 0x13404c80b501ba) (w 0x67c42e890f0012 0x9400d801d000a 0x60c2938306804f 0x243c42e819f0a5e)) (q (w 0x13421a801b0ffa 0x217400280250012 0xa600e8027121e 0x29c1bd84b50e81) (w 0x217402683d90bba 0x1ec336865f121e 0xc0400d81870086 0x940048431086a))) (q (q (w 0x74013890f000a 0x240268029015a 0x67c012885d121e 0x28d400d801d000a) (w 0x6dc0654005803a 0x76036853a8037 0xe7c27a880d070d 0x10e42d580050cda)) (q (w 0x10442018412804b 0x14cc1cd8244804f 0x11b2014c1810b8e 0x197a008c00f0022) (w 0x15a408c404384ca 0x16d444483290286 0x1b621c838508ce 0x8d203dc8b30cbd)))) (q (q (q (w 0xf0c035818b006a 0x16a4404839d1032 0x119c07d86a70db6 0xf1c1e883db070a) (w 0x15b204cc3090762 0x29d2053c1e10a7a 0xce452b40ad8db6 0x2de07e8292816b)) (q (w 0x4cc284868f0711 0xaec2e140bb80da 0x10e42e0815d0176 0x95446f40bd8cde) (w 0x113205fc1ed0312 0x2fa065c1a106fe 0x108c0c580e700be 0x57406dc4390ab6))) (q (q (w 0x69c4e681be81bf 0x10e42ad81270cd6 0x15e4122866081c7 0x1b541cd80cb01c6) (w 0x108c21c855b0316 0x37c1ec86f902ba 0x19bc1e4851c8197 0x1be406580e3800a)) (q (w 0x1d42e140cb87b2 0x1be407180cb0cbe 0x32e336807587b2 0x1a430980bb0cdd) (w 0x170c05dc0e700be 0x1d40ae84730a66 0x32e06580df0cbe 0xdb420a802f0e85)))))) (q (q (q (q (q (w 0x19b423980bd0032 0x19ba065c0750196 0x261c1ca405380a6 0xe540e880d081bf) (w 0x2740b640d1890e 0x41406682ed03ea 0x37c0c3807d0aa6 0x26dc51a80b1083a)) (q (w 0x197c1da871f033e 0x1433783c9042a 0x614487815d0cea 0x32c03a866d107e) (w 0x17c18186dc80fb 0x28241a48393071e 0xf240ae86750706 0x243c03a866d076a))) (q (q (w 0x1f433080fd030a 0x1d606580050cde 0x1f60ff80db0cbd 0x69a04ec9cd0a75) (w 0x197a014c0290852 0x170c29980db0176 0x2ee0ae837d08e6 0x1074065c0190cdd)) (q (w 0x2d432f40cd882a 0x189c14a803a816b 0xee0e582b312be 0x14cc03e80290cc1) (w 0x11a014c15d0cda 0x11cc05e85c300be 0x1984076863906fa 0xa6014815d0176)))) (q (q (q (w 0xa4002815d02b5 0xe3c1d9869a808f 0x243c20e88890606 0xd24002866f0cea) (w 0x10e42da85c11412 0x14337818502ba 0x19d403a80470052 0x4944ef80a08053)) (q (w 0x2fc2a58045009a 0x7b412c87330e12 0x10245344047810e 0xda42e4880880eb) (w 0x21e0e5800880fb 0x197a050c2ed0aa5 0x48403740bd83ce 0x12b42d7812e817f))) (q (q (w 0x14cc2e1800d0b2a 0x36e25687c506d2 0x197a06fc0990cdd 0x12dc18240e382fe) (w 0x1e0433740ed86ce 0xab432f82e1017e 0x8c42f640ef92a2 0x18740c6836101de)) (q (w 0x10e42ad86750c72 0x183410083d90bba 0xa2c014867107a2 0x108c04e82c881df) (w 0xab401b82e10452 0xf443068201095a 0xda42be409d8516 0x27411885ed06ce))))) (q (q (q (q (w 0x19d414580ef0256 0x183410083d90bba 0x276014867107a2 0x5fc05f80df0cd9) (w 0x5742a940df8ce2 0x187421680df0cbe 0x37e33a80290c72 0x140433780bf01e1)) (q (w 0x6042e38385091a 0x57410881f681df 0xf642ee89510cbe 0x76c45641058ed2) (w 0x197c2ce82130aa6 0xd9c19784250a06 0x19c40d0838501de 0x41e3b483d90bba))) (q (q (w 0x11fa088c15d0455 0x4442f684f304f2 0x37c082810706c2 0x19d43b48201013a) (w 0xf4430684c70ce2 0xf642ee83c70a92 0x1904148409d8052 0x30c29e81c7091e)) (q (w 0x39c00684f30782 0x108c0c5847f09da 0xdc170822905be 0x182c33884ad055a) (w 0x1c8421c855b0302 0x1da41ec85dd07a2 0x109417c85ea806f 0xe141b3832f115e)))) (q (q (q (w 0x110406d40df8342 0x114429584ef08de 0xdc25a823101be 0x10e42e084c705da) (w 0xde3b483d90bba 0x108c03780e703cd 0x254432f815d03ee 0x1be3b483d90bba)) (q (w 0x62c006827f025d 0x57421185b705ce 0x1bc08880df06c2 0x156c2638675006e) (w 0x17741e385490872 0xa43b4809d07b2 0x197c05f8660806f 0x244c1d38579048a))) (q (q (w 0x6042e381850cda 0x25bc21481aa80df 0x86c10e85350232 0x171c07585af0f8a) (w 0x27621c85c10302 0xdf404e8349072d 0xf642ee80ed00de 0x5418181810be2)) (q (w 0x19c4245876908f2 0x93c02f83d10c1a 0x108c1e8860d0ce6 0x156c3b4815d0316) (w 0xa433a80370872 0xde080865e802b 0x8bc06080fb0061 0x16ac2ad84550612))))))))) (q (q (q (q (q (q (q (q (w 0x19bc21c85c10b6a 0x18c05c4031800a 0x198407e80ac80df 0xf44018866d00de) (w 0x19d420e80290ce2 0x5600a80050cde 0x1e24502817d0e49 0x125404f83cb0b0e)) (q (w 0x9ac41d89b48063 0x26a43c4823b039e 0x90404f409d892a 0x27624a809d0922) (w 0x27e44881ed04a9 0xc2056c2cd0fe1 0x7ec05340bf813a 0x9f44d881550556))) (q (q (w 0x64217836a814f 0xf7401982f281b7 0x2734147858d0bfe 0x11c4114821d09d2) (w 0x1c84296827d07e2 0x3e4079843907a2 0xd448840338846 0x14a01ac06b0316)) (q (w 0x10e436a8385091a 0x1ae052858a80a7 0x78c25884ef03a5 0x17742288443088a) (w 0x11400f40a587b2 0x13d2022c6d300ba 0x1ac4a840df883a 0x53c00e872e80d7)))) (q (q (q (w 0x20408482ef05e2 0xf1c2bb827d0976 0x3b618880da803b 0x185a079c3c105c5) (w 0x15ec51882ad04ba 0x7ac32f40f98436 0x23e047865e81f7 0x197a04bc243012d)) (q (w 0x9a432f410184b2 0x41e1218270820b 0x197a084c25b0cbd 0x20c32f411183da) (w 0x44e128865e8107 0x197a046c08d0cbd 0x98c32f4095812a 0x49610f865e8233))) (q (q (w 0x197a093c5930cbd 0x1db432f412b8e7a 0x4be12188ea825b 0x236a098c8e10cbd) (w 0x249432f41338486 0x4de48d865e826b 0x197a09dc95d0cbd 0x263432f413d8dee)) (q (w 0x5064d1865e827f 0x197a0a1c7090cbd 0x258432f414589a6 0x53e365865e828f) (w 0x26d20aac9af0cbd 0x90c14b416b8486 0x5e612184b282ef 0xe420bdc56b0cbd))))) (q (q (q (q (w 0x90c3ca417d8486 0x6163f1865e82ff 0x197a0c3c1e50cbd 0x90c285418d9386) (w 0x6ae369865e834f 0x197a0d7c8bd0cbd 0x90c10141bf8f1e 0x17602e865e83a7)) (q (w 0x197a0edc3ff0cbd 0x16cc32f41e18b06 0x6a612181a883c7 0x197a045c08b0cbd) (w 0x236432f41e5846e 0x456121811483cf 0x197a0f5c1f10cbd 0x24c32f41a5834a))) (q (q (w 0x7260e4865e8127 0x197a0f6c9150cbd 0x89432f41898312 0x55e0ab865e83df) (w 0x197a04fc09f0cbd 0x7c32f40ef81de 0x116022865e803f 0x197a090c1210cbd)) (q (w 0x143374047808e 0x3a61e480e883e3 0x5ce0ba817305cd 0x5d624d88670a2d) (w 0x5c62cc81710975 0x32e20a841f0195 0x7ce0e881e70331 0x220fac6ef04c1)))) (q (q (q (w 0x24e0b380930206 0xc44419885f0601 0x6e60dc81e082cf 0x78633a841d00d9) (w 0x22e04581b50125 0x132c21686470c72 0x19cc1cf866d09ea 0x37c33640938cea)) (q (w 0x9206fc6750ce6 0x10b44fd8639021a 0x19cc00d831d019a 0x3fc0eb82aa804b) (w 0x20e40ba851a81ff 0x2814443822c82eb 0x5432941d79072 0x19c40ae803283ef))) (q (q (w 0x28720fdc6530067 0x7ec0f8867108e2 0x4b20fdc3d10e42 0x4c409d861d0166) (w 0xc9c0e481d1021a 0x10f401089b10556 0xfc40a4813d01ce 0x11402e82170b7e)) (q (w 0xf1c2c082a3012a 0x1054079402184fa 0x11a419984ed09de 0x19cc336876901e2) (w 0x1c840c085c70126 0x7ec151802107a2 0x142e9402184fa 0x2542010c02104fa)))))) (q (q (q (q (q (w 0x1da40de857b0992 0x15dc15186710ce6 0x17741e8860d078e 0x19ba010c02107b2) (w 0x11cc1be888503c2 0xa43298093008b 0x2ac18e405d8042 0x24e00c80db082a)) (q (w 0x1eb40ac800f014d 0x3e05b80fd10d6 0x274c119808b0c8d 0x3c32983c901d2) (w 0xa8c18980930cde 0x6042e3827d08e6 0x17041e385810d4e 0xd3c187400f8872))) (q (q (w 0x3dc074409388e6 0x6cc37685690126 0xccc49d83df00fa 0x9f4007866d073e) (w 0x16ac0c085f10b8e 0x8402e86730872 0x191c0b98208801f 0x194c1d186390116)) (q (w 0x7c413e80290cea 0x194c07e80e88053 0x3a203ec1f100bb 0x2540cd809381ce) (w 0x7c40cf827d00fa 0x7c413e805c80fb 0x3a40c9892c80bb 0x19b41cf805d02b6)))) (q (q (q (w 0x10e42d5827d00fa 0xa40f88005033e 0x29ca007c021001e 0x20c0cf813703ea) (w 0x152413e80a88053 0x191a02ec00f078e 0x37c00e866f004a 0x19d415280450cda)) (q (w 0x16040c085c70042 0x3c13e805d078e 0x19bc0498194804b 0x32c31480190c72) (w 0x2941c28317082a 0x52433981810b8e 0x19b4052893a8033 0x171c01080250032))) (q (q (w 0x86c339805d0302 0x9f425d82ed0102 0xca43764019801e 0x166c027853509e2) (w 0x2940af87631112 0x6042e3841d02c2 0xf4439084390b6a 0x714179402584fa)) (q (w 0x289403985910bb6 0x5c407f82ed004a 0x9f410d80810976 0x17c401084730ce6) (w 0x3c1e385810302 0x16c2007c01903e2 0x28c0dc85c50c3a 0x54329800f0546))))) (q (q (q (q (w 0x86417882e48033 0x19b451489468043 0x66c0cb80950292 0x79c09e40258116) (w 0xe840704045812a 0x39c022804f8cda 0x160447889b103a2 0x4dc0f9405d878e)) (q (w 0x9407381030556 0x10e42e083c70b02 0x28a402980ee804b 0x194c33a805d009e) (w 0x160400c8629002a 0x13e007800b078e 0x7440d880450cd9 0x1354478842d01ce))) (q (q (w 0x13c045861d0c72 0xf1c2c080190c52 0x194c33a800b0546 0x6613e800f002a) (w 0x744155816914e9 0x66420e80e703ce 0x140f880290336 0x19d413e8019033e)) (q (w 0x14a00cc0150ca6 0x19d407c8671014a 0x18341e385770436 0x12ec176808107a2) (w 0x13e00c800f04fa 0x1c8c33780a50919 0x13c336801d0c8e 0x1b5410d80150ca6)))) (q (q (q (w 0xf1c2c082a50872 0xbb404081490cea 0x7600c827d0976 0x14fc194834d0b39) (w 0x222422484f10b36 0x1d8c052815f02c2 0x7c420e80ff0792 0x16d410d8675003a)) (q (w 0xf1c2c084390b82 0xbb404083d10e42 0x7600c827d0976 0x14c433884890905) (w 0x23c421681d103b2 0xa8c00e861d0c72 0x641e385810cea 0x5d441983ec8033))) (q (q (w 0x6a425e87b5040a 0x125424181d302d6 0x19bc364811c803b 0x39c119804503ca) (w 0xa8c47889b103a2 0x111c1f8404f8116 0x180c2b2821901d6 0x13c15f82c307ba)) (q (w 0x160427f808b0c72 0x13b41e08653078e 0xf44390827d0ed2 0x17fc1ee404f8032) (w 0x73c11082850a6a 0x171402281050cda 0x7440ee80e70186 0x13fc00588f11362))))))) (q (q (q (q (q (q (w 0xf642ee83c70b02 0xf44390827d09da 0x1592022c019001e 0x8041ee86030042) (w 0x13c3238045051a 0x19c43b480330ca6 0xf1c2a484ff08fe 0xf44390827d0c1a)) (q (w 0xaf44e540218032 0x73c0e884f911e2 0x125400581870906 0xf1c2c080210067) (w 0x1aa010c019001e 0x19c43b4821b03b2 0xf441ec85dd0c1a 0x8400e8021008b))) (q (q (w 0x8600c800f0546 0x19bc0198a030afd 0xfac4a284bd1066 0x13e43de8415066a) (w 0x12040d78303039e 0x125400582a3003a 0xb92005c00f0032 0x159410c82ad0462)) (q (w 0xa341ee82010c06 0x152423f86710ed2 0xf44390860d078e 0x67c0228024801f) (w 0x194c151838d0466 0xf1c2c0827d0d16 0x9f4007802103e2 0x2e005801909fe)))) (q (q (q (w 0x472007c04306f1 0x2540b1800901f6 0x38c32d4019827a 0x7600a800b0ca2) (w 0x2010c00b0cc1 0x62012c021006e 0x1994036401983ca 0x2c05a88850cde)) (q (w 0x96012847306fa 0x28b4144853f0c0d 0x14141e480f508a6 0xce29983d10e42) (w 0x70435281190281 0xbfc02c80170fea 0x59c01380af0ffa 0xcc095866f0622))) (q (q (w 0x39c006805f0c8e 0x73c29985c30296 0x55c27f86530ed2 0x10e42e08021041e) (w 0x12145044017804a 0xf4439084390b82 0x9e1e483d90bba 0x46435280570281)) (q (w 0x6417f802d0386 0x59c05783110336 0x83c0e78063023e 0x94a00cc157012a) (w 0x39c08582af12ca 0x12409e8109028e 0x19bc0a2853700ee 0x5c04a80630032))))) (q (q (q (q (w 0x194a00bc0250042 0x257c04f805f0b86 0x44401280131122 0x692009c0170042) (w 0x4940d586490166 0x50c0f38101023a 0x4c04a80210222 0x1dc0bd4013802e)) (q (w 0x14dc1a48026802f 0x243c33880ab08e2 0x660f88063000a 0x140cf8017003d) (w 0x4c00bc6610032 0x11c42e40198016 0x1984002819f121e 0x79c0d540258016))) (q (q (w 0x6408880250052 0x2c009819f0cc2 0x664c188808027 0x12403d814708f9) (w 0x4c01b85370032 0xd5c05680088033 0xeb40078393039e 0x4c00c803d085e)) (q (w 0xbc0624019806e 0xdf40098191082a 0x14440434027803a 0x1841d684db0226) (w 0x640468027097a 0x6440108157006e 0x761be801d0026 0x9e01080370171)))) (q (q (q (w 0x9c0ab801900b5 0x4c1be801d012a 0x14401040198042 0x136409340198032) (w 0x7c012401d8276 0x4440a7880f003a 0x140cf8013004e 0x7600580190cc2)) (q (w 0x5e00580170031 0x7400b81110e8d 0x4e00586610026 0x46c03f85450f9d) (w 0x734069812e802f 0x7608f86bb0033 0x7e02f80850111 0x8200cc0190339))) (q (q (w 0xc6c068402580de 0x11cc1be806c804f 0x15dc1cc80270cde 0x33400983c70fca) (w 0x6b2012c675004a 0x67c232808502a2 0x7dc01280278cc2 0x2ec32940258016)) (q (w 0xb4c0ba402d8042 0x9dc07381cc805f 0x16140ae82eb0846 0x4c329821b07b2) (w 0x71a019c02100c6 0x1cbc123874f04be 0xb4019403791da 0x158c0ea824c805b)))))) (q (q (q (q (q (w 0xbcc01b858f00d2 0x16642a9827f04f2 0x12e41e3857702ba 0x19c4009821b055a) (w 0xb4339883f02de 0x574050816c8067 0x1ff41d780550096 0x940198313005e)) (q (w 0x8441f819f0026 0x194c016890f146a 0x27944ec852a805f 0xce0e784bf1352) (w 0x12d41a4896b0f4d 0x19c410d82ad099e 0xde48783b5000a 0xa8402a829f0305))) (q (q (w 0x272c1f581d7039e 0x12544d4843b140a 0xb4c1da89ed006e 0x8451a885d121e) (w 0x67c012802f0026 0x107c53a402d805a 0x19bc073810b0c72 0xb400f801d0032)) (q (w 0x15dc21c85b500c6 0x660108013078e 0x224431c82830245 0x19bc0368415083e) (w 0x11cc1be86f501da 0x9401680190042 0x19bc5148572805f 0x265c076814902c6)))) (q (q (q (w 0x7a01bc02d004a 0xb4009803709d6 0x6601780210032 0x70c3878521020d) (w 0x5e406480d300c2 0x7340bb8091010a 0x2bc217801d025e 0x16c0318013023e)) (q (w 0x76016802506fa 0x5fc4b482d311fd 0xe6406c80c50942 0x18c009801d08ce) (w 0xdf402d888d082a 0x640128021005a 0x20ec1f580328027 0x223400984950f72))) (q (q (w 0x8400c837d00b6 0x2c0168027004a 0x7ac0fc87168027 0x109c31c82d310aa) (w 0x62c073800d017a 0x105400a815d0846 0x14433883d10c1a 0x16ac2ee8361006a)) (q (w 0x119c1ec81a10ab6 0x19cc02887690872 0x194c009839f0cda 0x19b40ae80e4801b) (w 0x3448980158026 0x4c0108653073e 0xf040a4863c801b 0x48408f88dd0f9a))))) (q (q (q (q (w 0x17042d580130cda 0x2c33080510872 0x15bc00881de8033 0xe2452e84e508ee) (w 0xd8400c866f074e 0x18342ee84150ed2 0xf6427a81a10b56 0x144338843907a2)) (q (w 0x19cc3368661073e 0x4600680130016 0xc07d808f0239 0x7608581be8033) (w 0x47c413811107c5 0x15d200fc0130242 0x191c0a8890513f6 0x19b410d85b9069e))) (q (q (w 0x340088013073e 0x8c413400d8042 0x47c00981a7025e 0x3600686728023) (w 0x19b431480650029 0x7b200ac0130ca6 0x45c26840238236 0x22740b2805f0052)) (q (w 0x19c431889810a72 0x19b41308a730cea 0x19840f8819f0026 0x2012c00b001a) (w 0x19840cf80251496 0x600681f70016 0x740c688ab0ab1 0x4a200ec19f1496)))) (q (q (q (w 0x13ac39740258932 0xfc004892303a2 0x156440b889d00be 0x67c5258025003a) (w 0x2c006866103ee 0x5944158008803b 0x98453989810a72 0x2c0068661033e)) (q (w 0x19cc00e800103ee 0x1c5c10383b08003 0xacc0e5848901ce 0x11c40e884770572) (w 0xc2451a82d308da 0x19c41ed86930cda 0x1984000801303e2 0xae200ec00b001a))) (q (q (w 0x32013c10f01f6 0x9c1914029921e 0x7400280130222 0x343308a3505a6) (w 0x1662002c0010016 0x2413b804d019e 0x257c15981cb01ba 0x86c53181d10c4e)) (q (w 0xa400e819f0aaa 0x198451a82d310ba 0xf6c36c80050016 0x16000800d0026) (w 0x22742b0803f0011 0x156200ec2d3102e 0x67c525801d02a2 0x4fc4bc8132804f)))))))) (q (q (q (q (q (q (w 0x594169810b113a 0x98453989810a72 0x2c330819f004e 0x340008005004f) (w 0x11ec0e8894a8003 0x26420a851b0912 0x19bc1d383db0d26 0x198433882d3015e)) (q (w 0x7dc009800b0cda 0x194c009866d00e2 0x2c0a78660800b 0x52006c001092a) (w 0x404e86290742 0x7dc00280130cda 0x2c4113803a800b 0x2c330819f0002))) (q (q (w 0xb4c338830910ba 0x7dc0058661146a 0x14009866d03e2 0x7dc009809c802b) (w 0x144878001002a 0x23c1118108800b 0x4d405c800301f6 0xe00280210002)) (q (w 0xf6c39d821b018d 0x4c00586630cce 0x5400b80b8802b 0xa60098040802f) (w 0xa2016c4550cf5 0xc00a8011002e 0x4e416e4003800a 0x1d420681891246)))) (q (q (q (w 0x76c08f801f02aa 0x840888791090e 0x400180050026 0x4c04d866c802b) (w 0x144158025002f 0x1f32012c0030042 0x19bc20a8165023e 0x6ec3f285a90012)) (q (w 0x5c1d083db022a 0x4c33686750c52 0xc010882b002a 0x22001c025000a) (w 0x1984011898103c6 0x25a00bc0050016 0x2274338882902ca 0x29cc4b6810b0a72))) (q (q (w 0x19b408a81f1033e 0x19840a886290026 0x1421c85ab0016 0x22011c003002a) (w 0x9600586611052 0x9449181d10e5d 0x227401f805f0216 0x67c0028559102e)) (q (w 0xf1c2bb800b0cc2 0x2e40118003002a 0x67c00282611496 0x8c001800b0cc2) (w 0x2e0da801c8007 0x19b431c81a30c51 0x1e4c31f40158026 0x1afa00ec63b0c46))))) (q (q (q (q (w 0x1b041de84110a22 0x23f4089800f0d86 0x35c1e78a69039e 0x79446e80ad02c6) (w 0x34009811f003e 0x4010801902ae 0x1400b81b70006 0x18142388288801f)) (q (w 0xea41e4845305f2 0xb41b2867903de 0x7420f818f070a 0x240b1819d00be) (w 0x6dc27f801311f2 0x8400c800b002e 0x16a40c085c70cde 0x341e8872107b6))) (q (q (w 0x3c0018005004e 0x18ec060863e802f 0x8c20f82528047 0x16d400b81e501ce) (w 0x2c007866f0872 0x3400980210032 0xada007c003000a 0x26a44f2893913fa)) (q (w 0x6744c98039039e 0x59424a882d03d2 0x47c004812f104e 0x4c08a80010036) (w 0x16d432185ca802f 0x6e33780130872 0x72011c401082d 0x8c03383a1031e)))) (q (q (q (w 0x171c00489c70036 0x4c1ed85a90302 0x45409780e70cde 0xc200dc0170026) (w 0x5c00d8009138e 0xc00080270016 0x140098021022a 0x171c00a4009801e)) (q (w 0x6d400881810cde 0x46c2a281330336 0x8408a80091056 0x140098027001e) (w 0x105401540098006 0xae40dc80130aae 0x4013810b056a 0xc004802105a6))) (q (q (w 0x3540c2400b800a 0x4c08f801f11ba 0xb6426f400f8032 0x155c1cc80790146) (w 0x4c0a9841f031e 0x19bc0c085c70002 0x240108027001e 0x340058003000a)) (q (w 0x86c0a6400b8006 0x2c00983db0e76 0x66c0038096801b 0x47c00981c302fa) (w 0x20ac00980af013a 0x2c00680210002 0x1600280030012 0x140008013017d)))))) (q (w 0x3001a 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h29 h31 h32 h55 h59 h95 h96 h97 h112 h125 h126
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u48 := (R (R (R Z4070 u32 32) u96 96) u112 112)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u53 := (R (R (R Z4074 u32 32) u96 96) u117 117)
  have u57 := (R (R (R Z4076 u32 32) u96 96) u121 121)
  have u47 := (R u63 (R u48 (R u45 Z2385 45) 48) 63)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2394391 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z985 18),(R (R Z2196 u47 47) u59 59),Z3845⟩,⟨Z333,Z1264,(R (R (R Z2641 u113 113) u119 119) u123 123),Z4163⟩,⟨Z536,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3087,Z536⟩,⟨Z722,Z1971,Z3579,Z722⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1071 u81 81) u93 93) u117 117),Z2231,Z3886⟩,⟨Z384,(R u82 Z1334 82),Z2691,Z384⟩,⟨Z558,Z1792,(R u126 (R u125 Z3209 125) 126),Z558⟩,⟨Z778,(R u48 Z2020 48),Z3651,Z778⟩⟩,⟨⟨(R u65 Z232 65),Z1126,(R u45 Z2281 45),Z3936⟩,⟨Z406,Z1398,Z2795,Z406⟩,⟨Z614,(R u98 Z1839 98),Z3328,Z614⟩,⟨(R (R Z828 u96 96) u112 112),Z2064,Z3739,(R (R Z828 u96 96) u112 112)⟩⟩,⟨⟨Z306,Z1192,(R u48 Z2448 48),(R (R Z4035 u32 32) u96 96)⟩,⟨(R Z506 u66 66),(R u29 Z1455 29),(R (R Z2910 u119 119) u128 128),(R Z506 u66 66)⟩,⟨(R u45 (R u29 Z638 29) 45),(R u34 Z1910 34),Z3488,(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z940 u17 17),(R u34 Z2134 34),Z3806,(R Z940 u17 17)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1000 82),Z2211,Z3854⟩,⟨Z340,(R u18 Z1297 18),Z2647,Z340⟩,⟨Z543,Z1763,(R Z3096 u59 59),Z543⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1984 u47 47) u55 55),Z3595,(R (R Z747 u31 31) u47 47)⟩⟩,⟨⟨Z185,(R u18 Z1081 18),(R u48 Z2240 48),(R (R Z3903 u32 32) u96 96)⟩,⟨Z390,(R (R Z1366 u31 31) u59 59),(R Z2699 u114 114),Z390⟩,⟨Z564,(R u34 Z1800 34),(R u126 (R u125 Z3213 125) 126),Z564⟩,⟨(R u48 Z784 48),(R u48 Z2029 48),Z3684,(R u48 Z784 48)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1153 u31 31) u55 55),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3949⟩,⟨(R u65 Z440 65),(R Z1415 u32 32),Z2872,(R u65 Z440 65)⟩,⟨Z618,Z1852,Z3339,Z618⟩,⟨(R u82 Z906 82),(R u57 (R u45 Z2076 45) 57),Z3760,(R u82 Z906 82)⟩⟩,⟨⟨Z314,Z1215,(R u48 (R Z2457 u47 47) 48),Z4046⟩,⟨Z513,(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R u57 Z2934 57) u59 59) u61 61),Z513⟩,⟨(R (R Z668 u93 93) u109 109),(R u34 Z1922 34),Z3495,(R (R Z668 u93 93) u109 109)⟩,⟨Z952,(R u98 Z2152 98),Z3813,Z952⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1011 82),(R (R Z2221 u111 111) u123 123),Z3868⟩,⟨Z344,(R u82 Z1316 82),(R Z2671 u50 50),Z344⟩,⟨Z547,Z1777,Z3117,Z547⟩,⟨Z751,(R Z2006 u111 111),Z3603,Z751⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1094 18),Z2253,Z3914⟩,⟨Z397,(R Z1388 u95 95),(R (R (R u53 Z2724 53) u55 55) u61 61),Z397⟩,⟨Z595,(R u34 Z1811 34),(R u63 (R u48 Z3270 48) 63),Z595⟩,⟨(R u48 Z795 48),Z2043,Z3719,(R u48 Z795 48)⟩⟩,⟨⟨Z277,Z1161,Z2329,Z3964⟩,⟨(R u65 Z447 65),Z1429,(R Z2884 u55 55),(R u65 Z447 65)⟩,⟨(R u29 Z626 29),(R u45 Z1867 45),Z3427,(R u29 Z626 29)⟩,⟨Z917,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3786,Z917⟩⟩,⟨⟨Z318,(R Z1229 u96 96),(R u57 (R u53 Z2499 53) 57),(R (R Z4073 u32 32) u96 96)⟩,⟨Z522,(R u29 Z1508 29),(R u57 Z2968 57),Z522⟩,⟨Z674,(R u98 Z1938 98),Z3538,Z674⟩,⟨Z963,(R u98 Z2161 98),Z3826,Z963⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u53 (R u29 Z1032 29) 53),Z2226,Z3882⟩,⟨Z352,(R u82 Z1325 82),Z2680,Z352⟩,⟨Z554,Z1781,(R Z3121 u123 123),Z554⟩,⟨(R (R Z774 u95 95) u111 111),Z2011,Z3635,(R (R Z774 u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1113 82),Z2265,(R (R Z3925 u32 32) u96 96)⟩,⟨Z402,(R (R Z1392 u95 95) u123 123),(R u53 Z2757 53),Z402⟩,⟨Z610,(R u98 Z1829 98),Z3321,Z610⟩,⟨Z808,Z2056,Z3733,Z808⟩⟩,⟨⟨Z293,(R (R Z1180 u95 95) u119 119),(R u126 Z2374 126),Z3975⟩,⟨Z455,(R Z1441 u96 96),Z2904,Z455⟩,⟨(R u29 Z632 29),(R (R (R Z1903 u97 97) u109 109) u117 117),Z3464,(R u29 Z632 29)⟩,⟨Z935,Z2117,Z3792,Z935⟩⟩,⟨⟨Z328,(R u57 (R u29 Z1242 29) 57),(R (R Z2616 u55 55) u59 59),Z4108⟩,⟨Z529,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u126 Z3004 126),Z529⟩,⟨Z718,(R u98 Z1948 98),Z3574,Z718⟩,⟨(R Z969 u81 81),Z2179,Z3835,(R Z969 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z997 82),Z2198,Z3847⟩,⟨Z334,(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R (R Z2642 u113 113) u119 119) u123 123),Z334⟩,⟨Z539,Z1746,Z3091,Z539⟩,⟨Z723,(R (R Z1979 u47 47) u55 55),Z3582,Z723⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1074 u81 81) u93 93) u117 117),Z2233,Z3895⟩,⟨Z385,Z1341,Z2692,Z385⟩,⟨Z559,(R Z1794 u97 97),(R u126 (R u125 Z3210 125) 126),Z559⟩,⟨Z779,Z2021,Z3680,Z779⟩⟩,⟨⟨(R u65 Z233 65),Z1129,(R u45 Z2283 45),Z3938⟩,⟨(R u1 Z421 1),Z1402,(R u126 Z2799 126),(R u1 Z421 1)⟩,⟨Z615,(R u98 Z1840 98),Z3333,Z615⟩,⟨(R (R Z829 u96 96) u112 112),(R u45 Z2065 45),Z3741,(R (R Z829 u96 96) u112 112)⟩⟩,⟨⟨Z308,Z1211,(R u48 Z2449 48),Z4038⟩,⟨(R Z509 u66 66),(R u29 Z1464 29),(R Z2911 u128 128),(R Z509 u66 66)⟩,⟨Z645,(R u34 Z1911 34),Z3489,Z645⟩,⟨Z948,(R u98 Z2145 98),Z3808,Z948⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1007 82),(R (R Z2217 u111 111) u123 123),Z3858⟩,⟨Z341,(R u18 Z1299 18),Z2652,Z341⟩,⟨Z544,Z1765,Z3111,Z544⟩,⟨(R (R Z748 u31 31) u47 47),Z1988,Z3596,(R (R Z748 u31 31) u47 47)⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1083 18),(R u48 Z2241 48),Z3906⟩,⟨Z392,(R (R Z1367 u31 31) u59 59),(R u53 Z2706 53),Z392⟩,⟨Z565,(R u34 Z1801 34),(R (R u126 Z3229 126) u128 128),Z565⟩,⟨(R u48 Z786 48),(R u48 Z2031 48),Z3686,(R u48 Z786 48)⟩⟩,⟨⟨Z244,(R (R Z1154 u31 31) u55 55),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3950⟩,⟨(R u65 Z441 65),Z1423,(R Z2880 u55 55),(R u65 Z441 65)⟩,⟨(R u29 Z621 29),(R u45 Z1854 45),Z3341,(R u29 Z621 29)⟩,⟨(R u82 Z907 82),(R u45 Z2077 45),Z3762,(R u82 Z907 82)⟩⟩,⟨⟨Z315,Z1218,(R u48 (R Z2458 u47 47) 48),Z4048⟩,⟨Z517,(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u57 Z2935 57) u59 59) u61 61),Z517⟩,⟨(R (R Z669 u93 93) u109 109),(R u98 Z1932 98),Z3496,(R (R Z669 u93 93) u109 109)⟩,⟨Z960,(R u98 Z2154 98),Z3816,Z960⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1012 82),(R (R Z2222 u111 111) u123 123),Z3875⟩,⟨Z345,(R u82 Z1319 82),(R Z2673 u50 50),Z345⟩,⟨Z548,Z1778,(R (R Z3118 u123 123) u128 128),Z548⟩,⟨(R Z771 u95 95),(R (R Z2008 u111 111) u119 119),Z3613,(R Z771 u95 95)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1103 82),Z2257,Z3918⟩,⟨Z399,(R (R Z1389 u95 95) u123 123),(R (R (R u53 Z2726 53) u55 55) u61 61),Z399⟩,⟨Z597,(R u98 Z1826 98),(R u63 (R u48 Z3272 48) 63),Z597⟩,⟨(R Z798 u32 32),Z2044,Z3721,(R Z798 u32 32)⟩⟩,⟨⟨Z287,(R Z1176 u95 95),(R u48 (R u45 Z2330 45) 48),(R (R Z3966 u32 32) u96 96)⟩,⟨(R u65 Z449 65),Z1430,Z2897,(R u65 Z449 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u53 Z1868 53),Z3460,(R u45 (R u29 Z628 29) 45)⟩,⟨Z922,(R (R Z2112 u97 97) u109 109),Z3787,Z922⟩⟩,⟨⟨Z319,(R Z1230 u96 96),Z2594,(R (R Z4075 u32 32) u96 96)⟩,⟨Z524,(R (R Z1526 u32 32) u62 62),(R u57 Z2969 57),Z524⟩,⟨Z675,(R u98 Z1942 98),Z3540,Z675⟩,⟨(R Z964 u81 81),(R u98 Z2163 98),Z3830,(R Z964 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u53 (R u29 Z1038 29) 53),(R u48 Z2228 48),Z3883⟩,⟨Z353,(R u82 Z1328 82),Z2681,Z353⟩,⟨Z555,Z1789,(R (R Z3122 u123 123) u128 128),Z555⟩,⟨(R (R Z775 u95 95) u111 111),(R u48 Z2013 48),Z3639,(R (R Z775 u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1114 82),Z2269,Z3928⟩,⟨Z403,(R (R Z1393 u95 95) u123 123),(R (R Z2779 u50 50) u62 62),Z403⟩,⟨Z611,(R u98 Z1836 98),Z3323,Z611⟩,⟨Z814,(R Z2058 u112 112),Z3735,Z814⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1181 u95 95) u119 119),(R u126 Z2375 126),Z3979⟩,⟨Z486,(R Z1442 u96 96),(R (R Z2906 u119 119) u128 128),Z486⟩,⟨(R u45 Z633 45),(R (R (R Z1904 u97 97) u109 109) u117 117),Z3465,(R u45 Z633 45)⟩,⟨Z936,(R u34 Z2119 34),Z3799,Z936⟩⟩,⟨⟨Z329,(R u57 Z1245 57),(R (R Z2619 u55 55) u59 59),Z4110⟩,⟨Z530,(R u98 Z1735 98),Z3007,Z530⟩,⟨Z719,Z1955,Z3575,Z719⟩,⟨(R u18 Z972 18),(R (R Z2191 u47 47) u59 59),Z3837,(R u18 Z972 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z998 82),Z2200,Z3848⟩,⟨Z335,Z1288,(R (R Z2645 u119 119) u123 123),Z335⟩,⟨Z541,Z1752,(R Z3092 u59 59),Z541⟩,⟨Z724,(R (R Z1982 u47 47) u55 55),Z3591,Z724⟩⟩,⟨⟨Z172,(R (R (R Z1075 u81 81) u93 93) u117 117),(R u48 Z2235 48),Z3896⟩,⟨Z386,(R (R Z1363 u31 31) u59 59),(R Z2696 u114 114),Z386⟩,⟨Z560,(R Z1795 u97 97),(R u126 (R u125 Z3211 125) 126),Z560⟩,⟨(R u48 Z781 48),(R u48 Z2025 48),Z3682,(R u48 Z781 48)⟩⟩,⟨⟨(R u65 Z237 65),Z1141,(R u45 Z2285 45),Z3940⟩,⟨(R u65 Z434 65),Z1403,(R (R Z2802 u114 114) u117 117),(R u65 Z434 65)⟩,⟨Z616,(R u98 Z1841 98),Z3335,Z616⟩,⟨(R u18 Z890 18),(R u57 (R u45 Z2070 45) 57),Z3756,(R u18 Z890 18)⟩⟩,⟨⟨Z309,Z1212,(R u48 Z2453 48),Z4039⟩,⟨(R Z510 u66 66),(R (R (R u29 Z1469 29) u31 31) u61 61),(R u57 Z2922 57),(R Z510 u66 66)⟩,⟨Z646,(R u34 Z1916 34),Z3491,Z646⟩,⟨Z950,(R u98 Z2148 98),Z3809,Z950⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1008 82),(R (R Z2219 u111 111) u123 123),Z3861⟩,⟨Z342,(R u18 Z1303 18),Z2654,Z342⟩,⟨Z545,(R Z1769 u33 33),Z3112,Z545⟩,⟨(R (R Z749 u31 31) u47 47),Z1991,Z3598,(R (R Z749 u31 31) u47 47)⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1087 18),(R u48 Z2242 48),Z3907⟩,⟨Z395,Z1369,(R (R (R u53 Z2721 53) u55 55) u61 61),Z395⟩,⟨Z593,(R u34 Z1802 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z593⟩,⟨(R u48 Z790 48),Z2040,Z3716,(R u48 Z790 48)⟩⟩,⟨⟨Z275,(R (R Z1155 u31 31) u55 55),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3955⟩,⟨(R u65 Z443 65),Z1424,(R Z2881 u55 55),(R u65 Z443 65)⟩,⟨(R u45 Z622 45),(R u53 (R u45 Z1860 45) 53),Z3382,(R u45 Z622 45)⟩,⟨(R u82 Z910 82),(R u57 (R u45 Z2083 45) 57),Z3763,(R u82 Z910 82)⟩⟩,⟨⟨Z316,Z1224,(R u48 (R Z2459 u47 47) 48),(R (R Z4067 u32 32) u96 96)⟩,⟨Z518,Z1500,(R (R (R u57 Z2938 57) u59 59) u61 61),Z518⟩,⟨(R (R Z670 u93 93) u109 109),(R u98 Z1936 98),Z3505,(R (R Z670 u93 93) u109 109)⟩,⟨Z961,(R u98 Z2157 98),Z3817,Z961⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1021,Z2223,Z3880⟩,⟨Z346,(R u82 Z1322 82),Z2678,Z346⟩,⟨Z550,Z1779,(R (R Z3119 u123 123) u128 128),Z550⟩,⟨(R Z772 u111 111),(R (R Z2009 u111 111) u119 119),Z3620,(R Z772 u111 111)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1107 82),Z2258,Z3919⟩,⟨Z400,(R (R Z1390 u95 95) u123 123),Z2753,Z400⟩,⟨Z600,(R u98 Z1827 98),Z3317,Z600⟩,⟨Z804,Z2047,Z3722,Z804⟩⟩,⟨⟨Z288,(R (R Z1177 u95 95) u119 119),(R u48 (R u45 Z2331 45) 48),Z3969⟩,⟨(R u65 Z450 65),Z1436,Z2898,(R u65 Z450 65)⟩,⟨(R u29 Z630 29),(R u53 (R u45 Z1872 45) 53),Z3462,(R u29 Z630 29)⟩,⟨Z924,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3789,Z924⟩⟩,⟨⟨Z320,(R Z1234 u96 96),Z2604,(R (R Z4077 u32 32) u96 96)⟩,⟨Z525,(R u126 Z1545 126),(R (R Z2991 u50 50) u62 62),Z525⟩,⟨Z687,(R u98 Z1943 98),Z3542,Z687⟩,⟨(R Z966 u81 81),Z2166,Z3831,(R Z966 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u53 (R u29 Z1043 29) 53),(R u48 Z2229 48),Z3884⟩,⟨Z380,(R u82 Z1329 82),Z2682,Z380⟩,⟨Z556,Z1790,(R Z3123 u128 128),Z556⟩,⟨(R (R Z776 u95 95) u111 111),(R u48 Z2016 48),Z3641,(R (R Z776 u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1115 82),(R Z2271 u112 112),Z3929⟩,⟨Z404,Z1394,(R u126 Z2793 126),Z404⟩,⟨Z612,(R u98 Z1837 98),Z3325,Z612⟩,⟨(R (R Z826 u96 96) u112 112),(R Z2059 u112 112),Z3737,(R (R Z826 u96 96) u112 112)⟩⟩,⟨⟨(R Z296 u66 66),Z1182,(R (R Z2377 u109 109) u112 112),Z4017⟩,⟨Z497,(R Z1446 u96 96),(R (R Z2907 u119 119) u128 128),Z497⟩,⟨(R u45 (R u29 Z634 29) 45),Z1905,Z3467,(R u45 (R u29 Z634 29) 45)⟩,⟨Z937,(R u34 Z2125 34),Z3803,Z937⟩⟩,⟨⟨Z330,(R u57 (R u29 Z1248 29) 57),(R (R Z2620 u55 55) u59 59),Z4112⟩,⟨Z531,(R u98 Z1736 98),(R (R Z3015 u114 114) u121 121),Z531⟩,⟨Z720,Z1958,Z3577,Z720⟩,⟨(R u18 Z981 18),(R (R Z2193 u47 47) u59 59),Z3840,(R u18 Z981 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z999 82),Z2205,Z3849⟩,⟨Z336,(R u18 Z1293 18),(R (R (R Z2646 u113 113) u119 119) u123 123),Z336⟩,⟨Z542,Z1754,(R Z3094 u59 59),Z542⟩,⟨Z735,(R (R Z1983 u47 47) u55 55),Z3593,Z735⟩⟩,⟨⟨Z184,Z1076,(R u48 Z2236 48),Z3897⟩,⟨Z388,(R (R Z1364 u31 31) u59 59),(R Z2697 u114 114),Z388⟩,⟨Z562,(R Z1796 u97 97),(R u126 (R u125 Z3212 125) 126),Z562⟩,⟨Z782,(R u48 Z2028 48),Z3683,Z782⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1151 u31 31) u55 55),(R u45 Z2294 45),(R (R Z3946 u32 32) u96 96)⟩,⟨(R u65 Z437 65),Z1404,Z2859,(R u65 Z437 65)⟩,⟨Z617,Z1850,Z3337,Z617⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u57 Z2074 57),Z3758,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z310,Z1214,(R u48 (R Z2456 u47 47) 48),Z4044⟩,⟨Z512,(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R u57 Z2933 57) u59 59) u61 61),Z512⟩,⟨(R (R Z667 u93 93) u109 109),(R u34 Z1917 34),Z3493,(R (R Z667 u93 93) u109 109)⟩,⟨Z951,(R u98 Z2151 98),Z3810,Z951⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1009 82),(R Z2220 u123 123),Z3866⟩,⟨Z343,(R u18 Z1306 18),Z2656,Z343⟩,⟨Z546,(R Z1770 u33 33),Z3113,Z546⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z2005 u111 111) u119 119),Z3601,(R (R Z750 u31 31) u47 47)⟩⟩,⟨⟨Z194,(R u18 Z1089 18),Z2252,Z3912⟩,⟨Z396,Z1375,(R (R (R u53 Z2722 53) u55 55) u61 61),Z396⟩,⟨Z594,(R u34 Z1810 34),(R u63 Z3269 63),Z594⟩,⟨(R u48 Z792 48),Z2041,Z3718,(R u48 Z792 48)⟩⟩,⟨⟨Z276,Z1158,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3959⟩,⟨(R u65 Z446 65),Z1428,(R Z2883 u55 55),(R u65 Z446 65)⟩,⟨(R u29 Z624 29),(R u53 (R u45 Z1866 45) 53),Z3385,(R u29 Z624 29)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2094,Z3764,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z317,Z1227,(R u48 (R Z2460 u47 47) 48),(R (R Z4068 u32 32) u96 96)⟩,⟨Z519,(R u29 Z1506 29),Z2965,Z519⟩,⟨Z671,(R u98 Z1937 98),Z3506,Z671⟩,⟨Z962,(R u98 Z2158 98),Z3823,Z962⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1023,(R u48 Z2224 48),Z3881⟩,⟨Z349,(R u82 Z1323 82),Z2679,Z349⟩,⟨Z551,Z1780,(R (R Z3120 u123 123) u128 128),Z551⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2010 u111 111) u119 119),Z3632,(R (R Z773 u95 95) u111 111)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1109 82),Z2259,Z3923⟩,⟨Z401,(R Z1391 u123 123),(R u53 Z2756 53),Z401⟩,⟨Z606,(R u98 Z1828 98),Z3318,Z606⟩,⟨Z805,Z2053,Z3724,Z805⟩⟩,⟨⟨Z289,(R (R Z1179 u95 95) u119 119),(R u48 (R u45 Z2333 45) 48),Z3970⟩,⟨(R u65 Z452 65),Z1440,Z2901,(R u65 Z452 65)⟩,⟨(R u45 Z631 45),Z1882,Z3463,(R u45 Z631 45)⟩,⟨Z934,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3791,Z934⟩⟩,⟨⟨Z323,Z1235,(R (R Z2615 u55 55) u59 59),Z4103⟩,⟨Z528,(R u126 Z1546 126),(R u126 Z3003 126),Z528⟩,⟨Z704,(R u98 Z1944 98),Z3543,Z704⟩,⟨(R Z967 u81 81),Z2174,Z3833,(R Z967 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1052,(R u48 Z2230 48),Z3885⟩,⟨Z382,(R u82 Z1332 82),Z2690,Z382⟩,⟨Z557,Z1791,(R u126 (R u125 Z3208 125) 126),Z557⟩,⟨Z777,(R u48 Z2019 48),Z3642,Z777⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1120 82),(R Z2275 u112 112),Z3934⟩,⟨Z405,Z1397,(R u126 Z2794 126),Z405⟩,⟨Z613,(R u98 Z1838 98),Z3327,Z613⟩,⟨(R (R Z827 u96 96) u112 112),(R Z2063 u112 112),Z3738,(R (R Z827 u96 96) u112 112)⟩⟩,⟨⟨Z300,Z1189,(R u48 Z2446 48),(R (R Z4019 u32 32) u96 96)⟩,⟨Z498,(R u29 Z1452 29),(R (R Z2909 u119 119) u128 128),Z498⟩,⟨(R u45 (R u29 Z637 29) 45),(R u34 Z1906 34),Z3471,(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z938 u17 17),(R u34 Z2128 34),Z3805,(R Z938 u17 17)⟩⟩,⟨⟨Z331,(R u57 (R u29 Z1254 29) 57),Z2630,Z4122⟩,⟨Z532,(R u98 Z1739 98),Z3071,Z532⟩,⟨Z721,Z1962,Z3578,Z721⟩,⟨(R u18 Z983 18),(R (R Z2195 u47 47) u59 59),Z3842,(R u18 Z983 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
