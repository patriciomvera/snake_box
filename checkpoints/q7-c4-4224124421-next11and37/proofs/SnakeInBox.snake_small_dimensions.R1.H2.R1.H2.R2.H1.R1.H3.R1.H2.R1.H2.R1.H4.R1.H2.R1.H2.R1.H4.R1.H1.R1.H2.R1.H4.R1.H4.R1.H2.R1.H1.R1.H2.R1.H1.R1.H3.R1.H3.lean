import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (lf 10773348927599370633250) (lf 1876181) (lf 1630361895557480490)) (node (node (lf 1187857) (lf 117658348077086) (lf 1187857) (lf 1187857)) (lf 12684992683) (lf 5436465227) (lf 7852679219)) (node (node (lf 10330428900450345598984) (lf 133053390143546) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 133603213598867) (lf 16443416787) (lf 3187075)) (node (node (lf 8117414157133615890572) (lf 15033221216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738222026797) (lf 123709890977949) (lf 3195205))) (node (node (node (lf 13355786375) (lf 9664512016) (lf 13355786375) (lf 13355786375)) (lf 11745435815) (lf 1646665) (lf 68727060930667)) (node (node (lf 5570256915) (lf 1335363) (lf 5570256915) (lf 5570256915)) (lf 96768768688294) (lf 62128917192781) (lf 1126033512673722546)) (node (node (lf 32437539397643) (lf 13826023502) (lf 32437539397643) (lf 32437539397643)) (lf 9002857885867424759956) (lf 1761493) (lf 3522841)) (node (node (lf 35736342749209) (lf 16107044966) (lf 35736342749209) (lf 35736342749209)) (lf 103916399599773) (lf 9298167940976811278492) (lf 3424599))) (node (node (node (lf 352267) (lf 123155503644696) (lf 352267) (lf 352267)) (lf 15637881001) (lf 99740291179273090748661770) (lf 139104127393965)) (node (node (lf 46731190542357) (lf 16107044899) (lf 46731190542357) (lf 46731190542357)) (lf 91882494582086001678942224) (lf 132506252353737) (lf 2007273)) (node (node (lf 102814874558603) (lf 16241942642) (lf 102814874558603) (lf 102814874558603)) (lf 12416622745) (lf 1794139) (lf 3326245)) (node (lf 88521357631633) (lf 1581121) (lf 106994141352965631956762658) (lf 3342691))) (node (node (node (lf 112711552835723) (lf 119857237147676) (lf 112711552835723) (lf 112711552835723)) (lf 129204361715851) (lf 1679437) (lf 1657386792259289136)) (node (node (lf 118208171548823) (lf 128654538260526) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607889) (lf 133604958691475) (lf 2072701)) (node (node (lf 1286173) (lf 15369683030) (lf 1286173) (lf 1286173)) (lf 1414163272303001642) (lf 1810525) (lf 3211577)) (node (lf 123705863905425) (lf 614467) (lf 13208337187768711561254) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 10939924496) (lf 1204359) (lf 1204359)) (lf 1417385) (lf 56630151028807) (lf 138004616011947)) (node (node (lf 792721505079361672) (lf 15369224222) (lf 792721505079361672) (lf 792721505079361672)) (lf 11879686285) (lf 114363102478534) (lf 7718199347)) (node (node (lf 10805780631) (lf 113262583201856) (lf 10805780631) (lf 10805780631)) (lf 3557187605) (lf 1745045) (lf 3293443)) (node (node (lf 88521357615255) (lf 138553498501216) (lf 88521357615255) (lf 88521357615255)) (lf 68723570860077) (lf 121510733389981) (lf 3211591))) (node (node (node (lf 891803995751907463) (lf 138548129792016) (lf 891803995751907463) (lf 891803995751907463)) (lf 1384489) (lf 1646791) (lf 110016382146554406048989228)) (node (node (lf 12013707411) (lf 14362001443) (lf 12013707411) (lf 12013707411)) (lf 130853629149350) (lf 123709085573325) (lf 16443662549)) (node (node (lf 32437673615371) (lf 14631329882) (lf 32437673615371) (lf 32437673615371)) (lf 12013854871) (lf 15101255833) (lf 3522845)) (node (node (lf 53330676293663) (lf 133056611369066) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472885) (lf 193520556802128) (lf 3473755))) (node (node (node (lf 13624254603) (lf 131951596797976) (lf 13624254603) (lf 13624254603)) (lf 58827026571307) (lf 113813212455051) (lf 9298240007367613317292)) (node (node (lf 954862087250813074) (lf 16912449571) (lf 954862087250813074) (lf 954862087250813074)) (lf 106114751783081) (lf 8855446076609906966728) (lf 16376463544)) (node (node (lf 120407194820755) (lf 119860592590926) (lf 120407194820755) (lf 120407194820755)) (lf 1581241) (lf 1558296054712582170) (lf 3359023)) (node (lf 106113677910169) (lf 1441187618913386528) (lf 860261) (lf 3359083))) (node (node (node (lf 112711552966797) (lf 128653330300956) (lf 112711552966797) (lf 112711552966797)) (lf 8633859947400709554314) (lf 14027432139) (lf 132507057856721)) (node (node (lf 10671546515) (lf 105565599039546) (lf 10671546515) (lf 10671546515)) (lf 8855301943827497287824) (lf 133605361344659) (lf 1711436585126035516)) (node (node (lf 85837127663781805736280076) (lf 133055269191766) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 103916399648939) (lf 53332555816989) (lf 3506491)) (node (lf 8265006124671624773784) (lf 1663171) (lf 13282128667113555558440) (lf 3342709)))) (node (node (node (node (lf 1335435) (lf 9664225296) (lf 1335435) (lf 1335435)) (lf 1876141) (lf 98530627489893313900199942) (lf 138004481532075)) (node (node (lf 936845490254913672) (lf 133051511095326) (lf 936845490254913672) (lf 936845490254913672)) (lf 15906218125) (lf 1712209) (lf 134706483585203)) (node (node (lf 12416393353) (lf 12885729344) (lf 12416393353) (lf 12416393353)) (lf 12416622771) (lf 5839151127) (lf 3514795)) (node (node (lf 10738720918) (lf 15705350250) (lf 10738720918) (lf 10738720918)) (lf 68723839311901) (lf 139103322218701) (lf 3342667))) (node (node (node (lf 92919001391241) (lf 95667712540696) (lf 92919001391241) (lf 92919001391241)) (lf 11879653543) (lf 15638077641) (lf 132507057873101)) (node (node (lf 14161207443) (lf 15033172003) (lf 14161207443) (lf 14161207443)) (lf 26941189333009) (lf 132505178595529) (lf 16980549845)) (node (node (lf 50031738707979) (lf 1876163) (lf 50031738707979) (lf 50031738707979)) (lf 101167016493206) (lf 1843413) (lf 3473695)) (node (node (lf 35736342732817) (lf 138554706460786) (lf 35736342732817) (lf 35736342732817)) (lf 139100905971869) (lf 193520556703776) (lf 3318163))) (node (node (node (lf 909820593553113227) (lf 10940022812) (lf 909820593553113227) (lf 909820593553113227)) (lf 102816082665643) (lf 129207314800843) (lf 16040943823)) (node (node (lf 17044108140551) (lf 11677491246) (lf 17044108140551) (lf 17044108140551)) (lf 132504104607919) (lf 50033618231379) (lf 16980598971)) (node (node (lf 120409073868947) (lf 13825261646) (lf 120409073868947) (lf 120409073868947)) (lf 106115288703129) (lf 120410684874907) (lf 3506479)) (node (lf 123708011454623) (lf 106115557105825) (lf 1908965) (lf 3539307))) (node (node (node (lf 3154370577) (lf 10603487262) (lf 3154370577) (lf 3154370577)) (lf 3288703019) (lf 14832771277) (lf 1085498367919587536)) (node (node (lf 118208171532423) (lf 117660227125306) (lf 118208171532423) (lf 118208171532423)) (lf 11289920812058490978322) (lf 8929206034056095482002) (lf 1139548161054703836)) (node (node (lf 121508719730843) (lf 15369715802) (lf 121508719730843) (lf 121508719730843)) (lf 138001260109979) (lf 68725987057749) (lf 3375425)) (node (lf 352291) (lf 1646787) (lf 1080992018976014504) (lf 3187075)))) (node (node (node (node (lf 873787397950750854) (lf 119856431841296) (lf 873787397950750854) (lf 873787397950750854)) (lf 56628003282983) (lf 118210990497927) (lf 9224444023324234301610)) (node (node (lf 3422724115) (lf 12483584058) (lf 3422724115) (lf 3422724115)) (lf 1360113478899417126) (lf 44535523123217) (lf 1126034063570518226)) (node (node (lf 32437673631771) (lf 131954281152576) (lf 32437673631771) (lf 32437673631771)) (lf 12685090997) (lf 14430036119) (lf 3293449)) (node (node (lf 18144022470673) (lf 16242221170) (lf 18144022470673) (lf 18144022470673)) (lf 106115557187741) (lf 139103053652125) (lf 3162451))) (node (node (node (lf 900812294652559497) (lf 13087473688) (lf 900812294652559497) (lf 900812294652559497)) (lf 12416589993) (lf 15638012041) (lf 130307900154029)) (node (node (lf 7748434236364146507923) (lf 835619) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695688721) (lf 132505178595473) (lf 942183)) (node (node (lf 102815008792731) (lf 15705071722) (lf 102815008792731) (lf 102815008792731)) (lf 35737953542169) (lf 15101141145) (lf 3195173)) (node (lf 53328528744465) (lf 9298023808194401697948) (lf 15101206689) (lf 3490145))) (node (node (node (lf 95117487743115) (lf 10469531676) (lf 95117487743115) (lf 95117487743115)) (lf 129205167038635) (lf 8043708269824413548682) (lf 1974385)) (node (node (lf 10268893331) (lf 119858445107246) (lf 10268893331) (lf 10268893331)) (lf 132503030833297) (lf 120410953392339) (lf 16846250203)) (node (node (lf 8043618172539944263826) (lf 138552290541646) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 12953526425) (lf 1126020867820241050) (lf 3195187)) (node (lf 106113677893777) (lf 106115489988768) (lf 7047274567) (lf 3285391))) (node (node (node (lf 5301854219) (lf 105563719991326) (lf 5301854219) (lf 5301854219)) (lf 7315267629) (lf 14832738445) (lf 1085497268139327664)) (node (node (lf 1253401) (lf 15369453626) (lf 1253401) (lf 1253401)) (lf 133603213615283) (lf 6241820693) (lf 1139544861982818492)) (node (node (lf 8117288054694580748428) (lf 133055537627226) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1126003273486385306) (lf 105180088500219139439820828) (lf 3506497)) (node (lf 1400995) (lf 1745097) (lf 58830516477995) (lf 3416479))))) (node (node (node (node (node (lf 155659) (lf 83572547584016) (lf 155659) (lf 155659)) (lf 1384611) (lf 1026937276964864194) (lf 131407546245347)) (node (node (lf 3288604689) (lf 119857371365406) (lf 3288604689) (lf 3288604689)) (lf 11611234445) (lf 1504246261309063238) (lf 64329148424243)) (node (node (lf 10330428900450345582600) (lf 138550948364346) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 8929061900174174208146) (lf 14295916693) (lf 3195139)) (node (node (lf 1302559) (lf 128657893703776) (lf 1302559) (lf 1302559)) (lf 35738222026781) (lf 139103053766869) (lf 3227973))) (node (node (node (lf 11208417415) (lf 128652524994576) (lf 11208417415) (lf 11208417415)) (lf 11342766215) (lf 7047094345) (lf 62129722712141)) (node (node (lf 5570453523) (lf 1597603) (lf 5570453523) (lf 5570453523)) (lf 1071953480082866342) (lf 62128917192777) (lf 2007157)) (node (node (lf 50031738724379) (lf 14362001475) (lf 50031738724379) (lf 50031738724379)) (lf 12416606375) (lf 14430150809) (lf 3244315)) (node (node (lf 53328528793625) (lf 16241279078) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021037) (lf 9298154428528259072156) (lf 3539287))) (node (node (node (lf 614411) (lf 15369175064) (lf 614411) (lf 614411)) (lf 15637749897) (lf 99740291233316286277107722) (lf 9298240007368016167084)) (node (node (lf 46732801155093) (lf 16107462768) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783085) (lf 123709085524113) (lf 16443580601)) (node (node (lf 120407060603019) (lf 16912449603) (lf 120407060603019) (lf 120407060603019)) (lf 1515701) (lf 51133398212635) (lf 3162407)) (node (lf 106113677910173) (lf 35738221944865) (lf 1053967672365564066) (lf 3359079))) (node (node (node (lf 95118293082253) (lf 123155772080156) (lf 95118293082253) (lf 95118293082253)) (lf 129205167022219) (lf 6241787981) (lf 132507192107241)) (node (node (lf 10268893319) (lf 131953073193006) (lf 10268893319) (lf 10268893319)) (lf 8855301943827497320616) (lf 133605361377491) (lf 1711436585663037532)) (node (node (lf 51131384569883) (lf 14362132566) (lf 51131384569883) (lf 51131384569883)) (lf 1414163272303001626) (lf 53332555817045) (lf 3359035)) (node (lf 123708011454617) (lf 680003) (lf 1908841) (lf 3506545)))) (node (node (node (node (lf 1335431) (lf 95667175669776) (lf 1335431) (lf 1335431)) (lf 1482921) (lf 43435608825863) (lf 130307900137643)) (node (node (lf 936836693155217544) (lf 10604036126) (lf 936836693155217544) (lf 936836693155217544)) (lf 15906250925) (lf 130855844045002) (lf 138005152948451)) (node (node (lf 101715094462601) (lf 117660629778496) (lf 101715094462601) (lf 101715094462601)) (lf 7852171315) (lf 16443482325) (lf 3326211)) (node (node (lf 87971601793174) (lf 835685) (lf 87971601793174) (lf 87971601793174)) (lf 68723570860061) (lf 139103053766813) (lf 3375433))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (lf 3825541159) (lf 15638012103) (lf 110016824868412175078228012)) (node (node (lf 14161191059) (lf 14362632278) (lf 14161191059) (lf 14161191059)) (lf 1450033) (lf 132505178595533) (lf 16443662517)) (node (node (lf 50029859659787) (lf 15033172035) (lf 50029859659787) (lf 50029859659787)) (lf 101167016493206) (lf 1761481) (lf 3359007)) (node (node (lf 18143888220177) (lf 138554169589866) (lf 18143888220177) (lf 18143888220177)) (lf 106115557073053) (lf 1585320401323032608) (lf 3490139))) (node (node (node (lf 11476885643) (lf 133051108442136) (lf 11476885643) (lf 11476885643)) (lf 58827831877675) (lf 129207314784459) (lf 16175194347)) (node (node (lf 954862087519248530) (lf 16912769148) (lf 954862087519248530) (lf 954862087519248530)) (lf 97318524493969) (lf 8265082710607389065360) (lf 16980599027)) (node (node (lf 102815008776331) (lf 123159127523406) (lf 102815008776331) (lf 102815008776331)) (lf 12416524441) (lf 1558295504352788506) (lf 3408175)) (node (lf 123705863954585) (lf 1441187618644951072) (lf 893029) (lf 3391851))) (node (node (node (lf 918828891648401546) (lf 131951865233436) (lf 918828891648401546) (lf 918828891648401546)) (lf 8633913990596238000266) (lf 14832738507) (lf 132507057856689)) (node (node (lf 118208171532435) (lf 12482797626) (lf 118208171532435) (lf 118208171532435)) (lf 8855301943827363070096) (lf 8043744303020015894674) (lf 139105067245757)) (node (node (lf 103914654638235) (lf 138552827412566) (lf 103914654638235) (lf 103914654638235)) (lf 103916399648923) (lf 68725718605909) (lf 3522875)) (node (lf 8265006124671624741008) (lf 1728707) (lf 16175145161) (lf 3252619)))) (node (node (node (node (lf 1597579) (lf 13087408144) (lf 1597579) (lf 1597579)) (lf 1876149) (lf 98531217785703672605851654) (lf 9224444023324234498250)) (node (node (lf 7674638256168252833928) (lf 138549069316126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488486540) (lf 53331750412365) (lf 138005018599603)) (node (node (lf 6789122479188201341064) (lf 15369502784) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12685058227) (lf 1540278906820018198) (lf 3547567)) (node (node (lf 10671571094) (lf 16107044965) (lf 10671571094) (lf 10671571094)) (lf 95509714816837451367415836) (lf 123709890863261) (lf 3359055))) (node (node (node (lf 110511187435657) (lf 102264782405656) (lf 110511187435657) (lf 110511187435657)) (lf 12416524455) (lf 14027399305) (lf 132507057873069)) (node (node (lf 12013756563) (lf 15033720928) (lf 12013756563) (lf 12013756563)) (lf 62125695688745) (lf 114912858284177) (lf 16980549813)) (node (node (lf 85231410240267290920763402) (lf 835651) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12349390998) (lf 15101239449) (lf 3490079)) (node (lf 53328528777233) (lf 139100905906333) (lf 1585320401323032608) (lf 3375457))) (node (node (node (lf 1155085) (lf 95667980976156) (lf 1155085) (lf 1155085)) (lf 96218878664843) (lf 120410416439435) (lf 16040943791)) (node (node (lf 47830836387863) (lf 13087653934) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849681) (lf 50033483997203) (lf 16846315755)) (node (node (lf 120409073868939) (lf 128656685744206) (lf 120409073868939) (lf 120409073868939)) (lf 12953526453) (lf 138003407855771) (lf 3522863)) (node (lf 88521223381137) (lf 869298094524989600) (lf 1941733) (lf 3178861))) (node (node (node (lf 5301854225) (lf 10940039198) (lf 5301854225) (lf 5301854225)) (lf 4094009387) (lf 15906513101) (lf 1085498367919587504)) (node (node (lf 14429708439) (lf 119859250413626) (lf 14429708439) (lf 14429708439)) (lf 12550840499) (lf 1744981) (lf 1139548161054703804)) (node (node (lf 103914654638221) (lf 14630568026) (lf 103914654638221) (lf 103914654638221)) (lf 846779546229620890) (lf 68725987057741) (lf 3408193)) (node (lf 417827) (lf 1679555) (lf 1925227) (lf 3219847)))) (node (node (node (node (lf 1105927) (lf 123154966773776) (lf 1105927) (lf 1105927)) (lf 56628003266567) (lf 118211393151111) (lf 9224435015574619766954)) (node (node (lf 3422740499) (lf 12885426211) (lf 3422740499) (lf 3422740499)) (lf 97318524510375) (lf 62128917192783) (lf 1126034063570518194)) (node (node (lf 50029859676187) (lf 133053792796736) (lf 50029859676187) (lf 50029859676187)) (lf 16443187381) (lf 118211661586583) (lf 3244301)) (node (node (lf 35736342749213) (lf 16912449637) (lf 35736342749213) (lf 35736342749213)) (lf 139101174472891) (lf 9298167940976811344076) (lf 3277139))) (node (node (node (lf 1138699) (lf 113259898847256) (lf 1138699) (lf 1138699)) (lf 11879653513) (lf 1663051) (lf 139104396091597)) (node (node (lf 15944596496403) (lf 1335398) (lf 15944596496403) (lf 15944596496403)) (lf 62126769446957) (lf 132506252353741) (lf 942167)) (node (node (lf 120407194837147) (lf 16107044931) (lf 120407194837147) (lf 120407194837147)) (lf 35737953443865) (lf 1843353) (lf 3227941)) (node (lf 53330676293657) (lf 9298023808194401632412) (lf 123709823778976) (lf 3514795))) (node (node (node (lf 112709673787531) (lf 13087506460) (lf 112709673787531) (lf 112709673787531)) (lf 129204227498123) (lf 8634004080183119200394) (lf 1657386792527921232)) (node (node (lf 118207768879251) (lf 123156980039726) (lf 118207768879251) (lf 118207768879251)) (lf 106114751733905) (lf 133605092925651) (lf 16846250171)) (node (node (lf 8043618172539944263818) (lf 119861129461846) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1531963) (lf 1126020867820175514) (lf 3277107)) (node (lf 123705863938193) (lf 106115221553312) (lf 7047274535) (lf 3375473))) (node (node (node (lf 3154370567) (lf 10603749406) (lf 3154370567) (lf 3154370567)) (lf 7315365933) (lf 15906480269) (lf 1990771)) (node (node (lf 31337759285257) (lf 12483084346) (lf 31337759285257) (lf 31337759285257)) (lf 12550824083) (lf 7852433429) (lf 2056431)) (node (node (lf 8117414157133615939732) (lf 138553095848026) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1126002723126591642) (lf 123709890978005) (lf 3522881)) (node (lf 1466531) (lf 1876169) (lf 1630362445917470794) (lf 3473789))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 85771570872336) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417379) (lf 1630279) (lf 131407546245323)) (node (node (lf 114910844559497) (lf 123155906297886) (lf 114910844559497) (lf 114910844559497)) (lf 15906218155) (lf 131405666967755) (lf 7718330451)) (node (node (lf 10268893333) (lf 12885450816) (lf 10268893333) (lf 10268893333)) (lf 1482805) (lf 1810645) (lf 3227907)) (node (node (lf 2080595991) (lf 131956428636256) (lf 2080595991) (lf 2080595991)) (lf 68723839311931) (lf 121510733455517) (lf 3293509))) (node (node (node (lf 13355901063) (lf 131951059927056) (lf 13355901063) (lf 13355901063)) (lf 11745419399) (lf 12101532530700077023240) (lf 62129722712109)) (node (node (lf 10134659219) (lf 13825064995) (lf 10134659219) (lf 10134659219)) (lf 130853696299178) (lf 62127843385361) (lf 13724904574675183108148)) (node (node (lf 32437673615379) (lf 14362894422) (lf 32437673615379) (lf 32437673615379)) (lf 12416606359) (lf 15101255881) (lf 3375389)) (node (node (lf 35736342749201) (lf 16912449638) (lf 35736342749201) (lf 35736342749201)) (lf 139100906021021) (lf 9298167940976408625308) (lf 3359067))) (node (node (node (lf 10403029131) (lf 10201382936) (lf 10403029131) (lf 10403029131)) (lf 8560118009301034123400) (lf 120410416455883) (lf 8855504637150434525356)) (node (node (lf 86321931657363) (lf 16241279011) (lf 86321931657363) (lf 86321931657363)) (lf 97318524526737) (lf 132505178546321) (lf 2007225)) (node (node (lf 120409073885339) (lf 16913031292) (lf 120409073885339) (lf 120409073885339)) (lf 12953526441) (lf 1558296054712647754) (lf 3309863)) (node (lf 123705863954589) (lf 1441187618913452080) (lf 1089996469384528034) (lf 3178857))) (node (node (node (lf 112710479126669) (lf 15369207836) (lf 112710479126669) (lf 112710479126669)) (lf 6862972516324592599178) (lf 7315628109) (lf 132507192074449)) (node (node (lf 118207768879239) (lf 133052584837166) (lf 118207768879239) (lf 118207768879239)) (lf 8855234388183685070992) (lf 120410953375891) (lf 1711436585663037500)) (node (node (lf 51131384569877) (lf 128657222615126) (lf 51131384569877) (lf 51131384569877)) (lf 1414163272302936090) (lf 53332555817037) (lf 3391803)) (node (lf 123708011454609) (lf 811075) (lf 62129454243913) (lf 3539313)))) (node (node (node (node (lf 1597575) (lf 102264245534736) (lf 1597575) (lf 1597575)) (lf 1876137) (lf 47834057990151) (lf 131407411962059)) (node (node (lf 936845489248239752) (lf 128653464518686) (lf 936845489248239752) (lf 936845489248239752)) (lf 12684992653) (lf 130855844044998) (lf 138005152948403)) (node (node (lf 10268893321) (lf 119859653066816) (lf 10268893321) (lf 10268893321)) (lf 4094107701) (lf 14832803989) (lf 3350935)) (node (node (lf 87971601793174) (lf 1876070) (lf 87971601793174) (lf 87971601793174)) (lf 68723839311925) (lf 139103322218709) (lf 3162443))) (node (node (node (lf 9740205152083120300038) (lf 86871619387416) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7046766631) (lf 13490512009) (lf 110016824881924623227781164)) (node (node (lf 10403111059) (lf 14630469667) (lf 10403111059) (lf 10403111059)) (lf 35737416622125) (lf 114912858316945) (lf 139104664576213)) (node (node (lf 50031738740763) (lf 15033983072) (lf 50031738740763) (lf 50031738740763)) (lf 12349489318) (lf 14430052505) (lf 3408159)) (node (node (lf 35736342732825) (lf 133057014022256) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472877) (lf 193520556802080) (lf 3539291))) (node (node (node (lf 13624369291) (lf 138548666662936) (lf 13624369291) (lf 13624369291)) (lf 58827831894059) (lf 120410282221707) (lf 16175194319)) (node (node (lf 1237015) (lf 102266258800686) (lf 1237015) (lf 1237015)) (lf 132503030849705) (lf 8855446076609772716176) (lf 16980599019)) (node (node (lf 120407194820747) (lf 13825253454) (lf 120407194820747) (lf 120407194820747)) (lf 1515689) (lf 121510733439131) (lf 3440943)) (node (lf 106113677910161) (lf 11806208974138999439392) (lf 958565) (lf 3457387))) (node (node (node (lf 5301739531) (lf 133051376877596) (lf 5301739531) (lf 5301739531)) (lf 8633913991695749628042) (lf 15906480331) (lf 132507057660081)) (node (node (lf 14429642899) (lf 13087752250) (lf 14429642899) (lf 14429642899)) (lf 1466419) (lf 8929188018558074372242) (lf 139104664527037)) (node (node (lf 121506840682651) (lf 123159932829786) (lf 121506840682651) (lf 121506840682651)) (lf 138001394393267) (lf 68725718605901) (lf 3277117)) (node (lf 8265006124671490523280) (lf 1859779) (lf 16175145129) (lf 3342711)))) (node (node (node (node (lf 1335443) (lf 113259361976336) (lf 1335443) (lf 1335443)) (lf 1026919682631073954) (lf 118211393167559) (lf 9224444023324234498218)) (node (node (lf 1204243) (lf 11678277678) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 53331750412361) (lf 138005018468531)) (node (node (lf 1269787) (lf 12885737536) (lf 1269787) (lf 1269787)) (lf 12148170901) (lf 14430134471) (lf 3383707)) (node (node (lf 1318945) (lf 16108003440) (lf 1318945) (lf 1318945)) (lf 106115557187765) (lf 139103322218653) (lf 3408207))) (node (node (node (lf 900803498022609030) (lf 105563317338136) (lf 900803498022609030) (lf 900803498022609030)) (lf 11342766217) (lf 1908937) (lf 139104127639757)) (node (node (lf 14161240211) (lf 1335397) (lf 14161240211) (lf 14161240211)) (lf 35737416622097) (lf 132506252353743) (lf 16443416757)) (node (node (lf 87421711769747) (lf 1597542) (lf 87421711769747) (lf 87421711769747)) (lf 11946737814) (lf 1745049) (lf 3522847)) (node (lf 53330676293661) (lf 7084401006900703232156) (lf 15101305041) (lf 3408225))) (node (node (node (lf 9887797121270329483274) (lf 102265050841116) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 129204361732267) (lf 129206509461643) (lf 16040714415)) (node (node (lf 47830836371475) (lf 113261375242286) (lf 47830836371475) (lf 47830836371475)) (lf 106114751766673) (lf 50033618214931) (lf 16846315739)) (node (node (lf 6862900449933387776138) (lf 131955220676686) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 106115288604825) (lf 1126020867820241098) (lf 3211569)) (node (lf 106113677893785) (lf 106115490054320) (lf 2007269) (lf 3244397))) (node (node (node (lf 5301985297) (lf 95668115193886) (lf 5301985297) (lf 5301985297)) (lf 3020251149) (lf 14027432077) (lf 1085498367919390896)) (node (node (lf 14429642887) (lf 123157785346106) (lf 14429642887) (lf 14429642887)) (lf 12148170899) (lf 7852433491) (lf 1139548161054572732)) (node (node (lf 121508719763613) (lf 128657491050586) (lf 121508719763613) (lf 121508719763613)) (lf 1126003273486450858) (lf 68725987057693) (lf 3440961)) (node (lf 811043) (lf 1745091) (lf 59930565173291) (lf 3375485)))) (node (node (node (node (lf 319495) (lf 9664503824) (lf 319495) (lf 319495)) (lf 10846892702916925472774) (lf 927851487757353094) (lf 9224444022773874507946)) (node (node (lf 5570224147) (lf 12886237248) (lf 5570224147) (lf 5570224147)) (lf 131403519221927) (lf 53331750412305) (lf 1126034063570387122)) (node (node (lf 32437539397651) (lf 138551351017536) (lf 32437539397651) (lf 32437539397651)) (lf 12685058197) (lf 118211594469526) (lf 3375385)) (node (node (lf 53328528793629) (lf 16913309820) (lf 53328528793629) (lf 53328528793629)) (lf 103916399665309) (lf 8265136760400524181660) (lf 3342675))) (node (node (node (lf 2885787659) (lf 117657945423896) (lf 2885787659) (lf 2885787659)) (lf 15637815465) (lf 58829979639883) (lf 139104396091565)) (node (node (lf 46730922074131) (lf 15704342563) (lf 46730922074131) (lf 46730922074131)) (lf 62126769446953) (lf 123709085556881) (lf 843863)) (node (node (lf 102814874558611) (lf 16107724912) (lf 102814874558611) (lf 102814874558611)) (lf 1405154423310975000) (lf 1646745) (lf 3260709)) (node (lf 53330676293649) (lf 9298010295745849426076) (lf 1859683) (lf 3539297))) (node (node (node (lf 95118293049483) (lf 113260167282716) (lf 95118293049483) (lf 95118293049483)) (lf 102816082649227) (lf 8634058123378647646346) (lf 1657386792527921200)) (node (node (lf 87421443301511) (lf 15369355310) (lf 87421443301511) (lf 87421443301511)) (lf 132504104607913) (lf 118211795902611) (lf 16846119099)) (node (node (lf 8043618171440365453450) (lf 123159664394326) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 33539064422427) (lf 9224362949183415074970) (lf 3309875)) (node (lf 123708011454621) (lf 1597507) (lf 6913024071) (lf 3408241))) (node (node (node (lf 5301854215) (lf 13087522846) (lf 5301854215) (lf 5301854215)) (lf 7315234829) (lf 8707854109071898132620) (lf 7852679267)) (node (node (lf 10330320810210796666888) (lf 128655343566906) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16308986035) (lf 1745107) (lf 2048238)) (node (node (lf 8117414157133615939724) (lf 15033213024) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1548349) (lf 123709890977997) (lf 3547567)) (node (lf 1859747) (lf 1745101) (lf 1630362445917470762) (lf 3506557))))) (node (node (node (node (node (lf 1138823) (lf 86871082516496) (lf 1138823) (lf 1138823)) (lf 1482915) (lf 47834058006599) (lf 138004616011979)) (node (node (lf 114910844690577) (lf 10604027934) (lf 114910844690577) (lf 114910844690577)) (lf 12685025453) (lf 1071971074416656582) (lf 7718330419)) (node (node (lf 101715631349911) (lf 13087801408) (lf 101715631349911) (lf 101715631349911)) (lf 3825639475) (lf 2007253) (lf 3260675)) (node (node (lf 1288047087694594070) (lf 133055940280416) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 68723570860085) (lf 139103053766861) (lf 3342661))) (node (node (node (lf 13356032135) (lf 133050571571216) (lf 13356032135) (lf 13356032135)) (lf 783718705347707014) (lf 14027399367) (lf 68726792478765)) (node (node (lf 10403094675) (lf 13825761358) (lf 10403094675) (lf 10403094675)) (lf 130853696299174) (lf 62128917192721) (lf 16980549875)) (node (node (lf 50029859659795) (lf 14630469699) (lf 50029859659795) (lf 50029859659795)) (lf 12416508055) (lf 1843415) (lf 3391773)) (node (node (lf 53328528793617) (lf 131957099724906) (lf 53328528793617) (lf 53328528793617)) (lf 106115557138589) (lf 1843297) (lf 3391835))) (node (node (node (lf 11476770955) (lf 128653061865496) (lf 11476770955) (lf 11476770955)) (lf 1400875) (lf 129206509478091) (lf 9298226494919463764140)) (node (node (lf 99516339626131) (lf 16241680498) (lf 99516339626131) (lf 99516339626131)) (lf 132503030849709) (lf 132506252353681) (lf 1908921)) (node (node (lf 102815008776339) (lf 117661569302606) (lf 102815008776339) (lf 102815008776339)) (lf 12953526425) (lf 1558296054712647706) (lf 3244331)) (node (lf 88521357598865) (lf 1441187618913452064) (lf 827491) (lf 3211625))) (node (node (node (lf 112711552868493) (lf 10469818396) (lf 112711552868493) (lf 112711552868493)) (lf 8633913991695816810658) (lf 7315496973) (lf 132507192074417)) (node (node (lf 14429659287) (lf 138550143057966) (lf 14429659287) (lf 14429659287)) (lf 8855301943827497320592) (lf 133605092909203) (lf 1711436585662906428)) (node (node (lf 85837127663781805736280084) (lf 131955757547606) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1414162721943142426) (lf 68725987057755) (lf 3473723)) (node (lf 8264866511433774596240) (lf 1630403) (lf 62129454243881) (lf 3309941)))) (node (node (node (node (lf 1204363) (lf 105562780467216) (lf 1204363) (lf 1204363)) (lf 1482925) (lf 56630151012359) (lf 131407411962027)) (node (node (lf 936845490254913676) (lf 131951999451166) (lf 936845490254913676) (lf 936845490254913676)) (lf 15906349229) (lf 130855776895174) (lf 134706483716275)) (node (node (lf 12416458905) (lf 123158187999296) (lf 12416458905) (lf 12416458905)) (lf 7852204085) (lf 1761367) (lf 3482023)) (node (node (lf 10738720922) (lf 15704342629) (lf 10738720922) (lf 10738720922)) (lf 68723839311917) (lf 123709890928797) (lf 3293515))) (node (node (node (lf 84122371432583) (lf 10939990040) (lf 84122371432583) (lf 84122371432583)) (lf 3825606697) (lf 1712329) (lf 139104396091627)) (node (node (lf 12013723795) (lf 14631067738) (lf 12013723795) (lf 12013723795)) (lf 35737416622121) (lf 123709085573321) (lf 139104664576181)) (node (node (lf 50031738707987) (lf 1597541) (lf 50031738707987) (lf 50031738707987)) (lf 12349489302) (lf 1761433) (lf 3440927)) (node (node (lf 53328528777241) (lf 138554572243056) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472861) (lf 1585320401323032608) (lf 3244381))) (node (node (node (lf 13624500363) (lf 86871887822876) (lf 13624500363) (lf 13624500363)) (lf 90068884532266470469812234) (lf 129206375243915) (lf 16175194287)) (node (node (lf 17044108140563) (lf 105564793733166) (lf 17044108140563) (lf 17044108140563)) (lf 106114751783057) (lf 1728595) (lf 16980599003)) (node (node (lf 120409073901723) (lf 15369617486) (lf 120409073901723) (lf 120409073901723)) (lf 1515673) (lf 121510733373595) (lf 3457327)) (node (lf 123705863954577) (lf 106115557171377) (lf 1876195) (lf 3506539))) (node (node (node (lf 5301739527) (lf 138548935098396) (lf 5301739527) (lf 5301739527)) (lf 1417261) (lf 13758980237) (lf 132506789224625)) (node (node (lf 10671546503) (lf 113262180548666) (lf 10671546503) (lf 10671546503)) (lf 63225878437907) (lf 8929206032956583854226) (lf 139104664395965)) (node (node (lf 103914386186389) (lf 14630559834) (lf 103914386186389) (lf 103914386186389)) (lf 102816351084699) (lf 68725718605853) (lf 3350935)) (node (lf 319523) (lf 11953940565911115726914) (lf 15638012073) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 117657408552976) (lf 1597587) (lf 1597587)) (lf 1368103) (lf 113812943986823) (lf 8781713157805590528170)) (node (node (lf 1812111379) (lf 12482723875) (lf 1812111379) (lf 1812111379)) (lf 3288719403) (lf 62127843434569) (lf 133605898215603)) (node (node (lf 17044376608787) (lf 128655746220096) (lf 17044376608787) (lf 17044376608787)) (lf 16443154611) (lf 14430134423) (lf 3211529)) (node (node (lf 18144022470681) (lf 16241279077) (lf 18144022470681) (lf 18144022470681)) (lf 106115557187757) (lf 139103053717661) (lf 3457359))) (node (node (node (lf 900812294652502150) (lf 10201096216) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637749927) (lf 1646729) (lf 139104127639725)) (node (node (lf 14161436819) (lf 1876131) (lf 14161436819) (lf 14161436819)) (lf 62126769446959) (lf 123709085573265) (lf 9298262528114529304756)) (node (node (lf 87421711769739) (lf 15704342595) (lf 87421711769739) (lf 87421711769739)) (lf 1515577) (lf 1843401) (lf 3178789)) (node (lf 35736342700049) (lf 9298023808194401697964) (lf 15101304993) (lf 3473761))) (node (node (node (lf 86321394720907) (lf 105563585773596) (lf 86321394720907) (lf 86321394720907)) (lf 102815948431499) (lf 129207314768011) (lf 1080995317913600174)) (node (node (lf 87421443301523) (lf 117659421818926) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607917) (lf 102158438002440724053245970) (lf 16846315707)) (node (node (lf 8043492070650799079562) (lf 133054732320846) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 12953526441) (lf 990912328639266970) (lf 3162419)) (node (lf 123705863938201) (lf 106115490054304) (lf 7047274595) (lf 3342701))) (node (node (node (lf 3154370571) (lf 102265185058846) (lf 3154370571) (lf 3154370571)) (lf 7315234859) (lf 15906611405) (lf 1085498367650955440)) (node (node (lf 7895918115861830975622) (lf 12483076154) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16308936883) (lf 7852499029) (lf 1139548160517701820)) (node (node (lf 6936696433977169445004) (lf 131956025983066) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1126003273486450842) (lf 68725718556701) (lf 3473729)) (node (lf 1368227) (lf 1679561) (lf 59930564976683) (lf 3391869)))) (node (node (node (node (lf 11208302727) (lf 15369109520) (lf 11208302727) (lf 11208302727)) (lf 10847144904496058220550) (lf 963880284776317062) (lf 1941613)) (node (node (lf 3422773267) (lf 1597475) (lf 3422773267) (lf 3422773267)) (lf 131403384971431) (lf 62127843434513) (lf 1099011914909499570)) (node (node (lf 50029725442067) (lf 13825065027) (lf 50029725442067) (lf 50029725442067)) (lf 16443220149) (lf 15101255893) (lf 3424537)) (node (node (lf 18144022437905) (lf 15704342630) (lf 18144022437905) (lf 18144022437905)) (lf 139100906021045) (lf 9298167940976811344028) (lf 3359063))) (node (node (node (lf 221195) (lf 119856968712216) (lf 221195) (lf 221195)) (lf 12416524425) (lf 99739700883462732043010058) (lf 132507057627309)) (node (node (lf 29139004497941) (lf 15704809578) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446929) (lf 132505178579089) (lf 205616325640278)) (node (node (lf 120407060603027) (lf 16241279043) (lf 120407060603027) (lf 120407060603027)) (lf 12953526453) (lf 1008923978503880856) (lf 3309861)) (node (lf 88521357631641) (lf 9298023808193998979228) (lf 63229100089443) (lf 3195235))) (node (node (node (lf 112710479093899) (lf 117658213859356) (lf 112710479093899) (lf 112710479093899)) (lf 129205167055019) (lf 8634058124478159274122) (lf 1657386792527724592)) (node (node (lf 10671562903) (lf 11677777966) (lf 10671562903) (lf 10671562903)) (lf 132503030800529) (lf 133605361361107) (lf 9298289549712696230074)) (node (node (lf 8043618172539877081226) (lf 14362124374) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 11584825526706189451290) (lf 1126020317460381850) (lf 3326259)) (node (lf 106113677861009) (lf 581699) (lf 6913024039) (lf 3457393))) (node (node (node (lf 5301985311) (lf 113260301500446) (lf 5301985311) (lf 5301985311)) (lf 11879686315) (lf 1695823) (lf 7852679251)) (node (node (lf 10330428900450345598996) (lf 131953878499386) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 16308920467) (lf 14832804051) (lf 3162371)) (node (node (lf 8117414155484147122316) (lf 15369764960) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738222026805) (lf 139103322218715) (lf 3178821)) (node (lf 434217) (lf 1876173) (lf 1630362445917274154) (lf 3539325))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26ce40d82b911b5 0x233a315c5cb0c55 0x203a4dac2b9057e 0x26d64da880b056e) (w 0x100a4dbc49b0905 0x109c24549b9885e 0x1c441049bb891e 0x1f0e40087c2937b)) (q (w 0x1dc4395c8010e55 0x27064008770937f 0x122a4e1c12d030d 0x1c4c3bd49c5895a) (w 0x1de24e3c3cb0ef7 0x272639983cb0e22 0x100a4e5c12d11e9 0x20043a4452d8a5a))) (q (q (w 0x273e0d485b0939b 0x27464b9812d11f5 0x1d8a4e9c72b0f65 0x129c41047639002) (w 0x129c40349d59342 0x8cc19749d7911e 0x276e4de888a93b3 0x15523a4c9c10e91)) (q (w 0xcdc19749dd88a2 0x278620d848e93bf 0x12344dcc4691371 0x2796234848c93c7) (w 0x100a4f3c8010fb5 0x1cd24f4c4ad0966 0x97c15447358e26 0x27b615b83ca93d7)))) (q (q (q (w 0x27be4bb856910d5 0x63a4f8c38310d5 0xcba4f9c191015a 0x3740c849f5819a) (w 0x278e4f1848e93ef 0x27e60d481a51035 0x27ee0fd83010031 0x1d5a4fec1cf0321)) (q (w 0xbc439b87578fe2 0x3cc0c949ff8402 0x280e22484869403 0x1bec33b84730ce5) (w 0x281e00f8036940b 0x280a504c027044d 0xb1c1524a038df6 0x1bca506c2551417))) (q (q (w 0x1dc2507c281050a 0x7440c84a118ec6 0x285631786709427 0x15642dd84fd1371) (w 0x1fac3c14a178ab6 0x15e62bc83ef0f5e 0x1ed23d7c6a70d39 0x64250cc7f70ff2)) (q (w 0x37c0c64a1b81c2 0x24944558018943b 0x28863dd87b8943f 0x28962d78a238ef2) (w 0x1f843cb4a278792 0x28a616e83da8f2f 0x1dca515c9d30b5d 0x1e92516c7f70ff2))))) (q (q (q (q (w 0x28c63d98a2f9002 0x1d92519c7110ed1 0x28d639687658ff2 0x62519ca330f55) (w 0x1fd2457c929115e 0x251400c4a37945e 0x227400c4a399196 0x24b400c489d920e)) (q (w 0x226400c48b39166 0xa1c1de489991da 0x100a51dc3d707b6 0x156a51ec5910b1a) (w 0x1b3c2c38a3f888a 0x148e291852c9483 0x1d3a296ca230791 0xed4379474f8e1e))) (q (q (w 0x84410985d30baa 0x56c00781589487 0x56e254840282b3 0x2916009801702a9) (w 0x100c45bc8b70031 0x5240a68018948f 0xfa41f585549493 0x293617683629497)) (q (w 0x293e2e985d50de1 0x1e7a3d0c7ef0f41 0x37c089479f9002 0x1c4c3a94a51868e) (w 0x294e12982a48ea7 0x100a52ac2c307b1 0x1e7c3d94a578b0e 0x296e3fc87f694b3)))) (q (q (q (w 0x63a388c7110e65 0xb0c10a47338296 0x2584455821494bb 0x297e3bf83ee9157) (w 0x29862e985d50de5 0x232e4ce88cb0429 0x1c36100870d0e81 0x1d060a380d70319)) (q (w 0x29724cec6d10df9 0x9fc1ba4a5d8592 0x1a6a531c39707aa 0x299e2e78a658baa) (w 0x64a534c6d106f1 0x7ec19a4a6b829e 0x52c0c94a6d83ee 0xf9c1f5851c94df))) (q (q (w 0x29ce32a86fc94e3 0xf5253ac0f30321 0x28642d94a7785a2 0x29e6353869a8b67) (w 0x63253dc6cf0df9 0x20043c94a7d8292 0x1e9a540c7b314ff 0xb5c1ec4a838ff2)) (q (w 0x7dc0fd832c950b 0x2a261f3841e950f 0x297414e83130659 0x5640284a5d950e) (w 0x29c0b780ca82b3 0x29440c68509063a 0xd1c0f183d701be 0x78e22985548197)))))) (q (q (q (q (q (w 0x107e32a841f0919 0x14261c2838310dd 0x294647d838310cd 0x2a1e43683831201) (w 0x2a2e44a88d30031 0x29b65388a6d0031 0x229e49088a70031 0x2a362e785d50d31)) (q (w 0x89a547c25d0549 0x1a341814a9183ee 0xb241534a93862e 0x1ae44b44a958442) (w 0x4644334a978d7a 0xdd254cc8fb1116 0x1b2254dc39505e6 0xcba54ec5d10baa))) (q (q (w 0x10d433b4a9f85f6 0x11a42664aa1885e 0x2a8e246848f085e 0x25b2552c70f0fbd) (w 0x2a9e43189890ade 0x2aa6140828f0c31 0x2aae2e984730c91 0x2ab61fc83fd0999)) (q (w 0xd92400c8010f91 0xf2a557c38b049a 0x279c3e44ab1856a 0x1232559c5fd0cba) (w 0x6fc0c64ab58836 0x27043e44ab781c2 0x2ae609a818c8f93 0x2aee07880eb0031)))) (q (q (q (w 0xdda55ec5d30c8d 0xa9255fc3110632 0x28441b14ac184a2 0x1bfa562c3c71587) (w 0x1439b8ac78fe2 0x1bfc0024ac98402 0x109c54446ff8e02 0x2b2e52d87dc8e03)) (q (w 0x1b92566c0250919 0x1c042454acf8d46 0x9fc1354701891e 0x2846508836495a3) (w 0xb74569c3bd07a9 0x2b5e104820b15ab 0x1daa56cc4b10805 0x187c37447138e26))) (q (q (w 0x2b6e07581928ed7 0x17160fe85cf0b89 0xd8c56ec7630fe9 0x12c026861c95bf) (w 0x2b8e228848e95c3 0x1dda3c9c9e70f25 0x1bc2387c7df0e1e 0x160c52b47df8c5e)) (q (w 0x206a52bc55513cf 0x2b9e4428ae580e2 0x1d9c3e6c7e10f99 0xa0414382a48fc3) (w 0x2bae11882a495d3 0xd92576c24d0bfd 0x1f2a3f0c5ff0fc2 0x12c424647cb8ff2))))) (q (q (q (q (w 0x19b6336864495df 0x157a578c71306c1 0x1e62579c3e907d6 0x1e323ccc77f0fe2) (w 0x10fc3bf878d8fe2 0xad44124af587de 0xa5415b8af791c6 0x2bde4da8af695f3)) (q (w 0x100a57dc6210dd1 0x2bf628e84150a3e 0x157a57fc4fd0805 0x197a580c6d509c6) (w 0x27645484b038c42 0x2c162be840293b3 0x1472583c38b10ad 0x100a584c023004e))) (q (q (w 0x11c42178b0b8a0a 0x2c3e32a848a961b 0xa92588c0270911 0x11142014b138096) (w 0x2c5e0a48192962b 0x242258cc20f05d5 0x10dc2014b1b80ea 0x14942014b1d8a0e)) (q (w 0x19541544b1f8a3e 0x2c8e14383b49643 0x1472592c64d0df9 0x12d433a4b278836) (w 0x2cae29b84029653 0x23a2596c5530325 0x13fc2014b2f849a 0x2cce18983b49663)))) (q (q (q (w 0xb9a2bdc57b1609 0x122a173c2e90412 0x12bc0ad42e9809a 0x12be32a848e82b7) (w 0xcd2582c2331521 0x20bc00c4b3593b2 0xc641ec482f9072 0x1fd43744b3787b6)) (q (w 0xdc04547158e2a 0x1dfa59cc08f05b6 0x1dfe1f78005158e 0x170a563c31307ad) (w 0x80c00c4b3b8ca6 0x130626084028407 0xcd259ec14d031d 0xbf41bd4b3f85fa))) (q (q (w 0xcb25a1c6fb1683 0x89e105833f044e 0x2d1637d839706f1 0x2d1e1ed828707ad) (w 0x1bc25a4c42f0b75 0x1c4c1b14b4b8a0e 0x256c091885e969b 0x2d460e7818e969f)) (q (w 0x2d4e377831f077d 0x16b22e1c5cf0b85 0xff42d0452d8a5a 0x129c2d8459f8b3e) (w 0x2d563dd87e28b43 0x15645abc50b0d31 0x72c3a04b5989be 0x2d762bf86f496b7))))))) (q (q (q (q (q (q (w 0x2325afc4290a39 0xa925b0c47108f2 0x274c2d64b63859e 0x15845b3c18716cb) (w 0x2da65808555022a 0x15625b5c4e30daa 0x61a5b6c55f08d6 0xbf43504b6f81a6)) (q (w 0xbd41974b718dae 0x2dd63fc872c96e7 0x2dbc5bbca3506c9 0xa3c3784b798232) (w 0x1554026845a96f7 0xe441e34b7d8ab2 0x191e23b864696ff 0x1e925c0c14f06ed))) (q (q (w 0x19ca38ac5450e2a 0x18842fd4b8385ba 0x842168036970b 0x2e1e0ea83d6885b) (w 0x270c3d3cb750f4d 0x100a5bac12d0a92 0x2caa5c4c5390a66 0x12ec2604b2b8a62)) (q (w 0x10f408d85488983 0x19c414586469717 0x18fc2014b8d8cee 0xdd25c7caa10ce6) (w 0x16c25c8c317063e 0x4640c34b9393a6 0x2e5e36b86fc972b 0x2e6640181991055)))) (q (q (q (w 0x15225cdc6cb0de1 0x2bac1544b9d8ace 0x122a5cfc65515d7 0x28c42d64ba18876) (w 0x184a5d2c5471747 0x6425d3c4470c6a 0x2d543dc4ba9838e 0x2eae17e869a96ab)) (q (w 0x2eb62f284a30cb5 0x63a5d7c139031d 0x2ece0e08bb18276 0x62a5dac4e311b1) (w 0x2a042414bb7838e 0x2e4c0c34bb98b62 0x2eee24d865a9727 0x6bc43a813710a5))) (q (q (w 0x98c5a04bbd8346 0x8c45484b418da6 0x2f0635e88d6977f 0x16b25e1c1a31061) (w 0x14845e04bc58f6a 0xd2c1994bc791be 0x1e1c1f74bc98446 0x2f2e36986fc8f0f)) (q (w 0x194437e4bcd8ca2 0x2f4651686e8979f 0x2f4e1c281bb078e 0x1bf25eac4910b5d) (w 0x274c0c34bd78c06 0x1ef43bd8b7e93a7 0x21d40ca818e97b3 0x235c35e88de97b7))))) (q (q (q (q (w 0x2f7e1c288ce97bb 0x16a25f0c38b06c5 0x6425f1c65b16aa 0xb741ea4be5839a) (w 0x2fa6328848a97cf 0xaac5f5c08f1015 0x16bc32f8083032a 0x1bf432888d50936)) (q (w 0x1fdc3fc87b50fba 0x1b4c34c86a30dc6 0x4b45c9408391ce 0x3cc41888750346) (w 0x233428e852f019a 0x9c012833297db 0x1b4c5eb808297df 0x238c23d84730c3e))) (q (q (w 0x18d447385670c62 0x23744698bc70806 0x2f5e24d865e8107 0xd3436485e317c5) (w 0x2fce2938bc097e3 0x20c46d8bf591be 0xcbc0118a908107 0x155446c4bf7865a)) (q (w 0x11dc23686d30106 0x23744698bc70806 0xbdc5f882148107 0x1ed42d44bf18d22) (w 0x1b8c3fbc7f70ff2 0x126c5f8869b0d46 0x2254301865111aa 0x20c30f86d311ba)))) (q (q (q (w 0x28c42d74bf191c6 0x159c5f886fc97f3 0x1b4c31a863911ce 0x20c46988dd15fe) (w 0x192c37e463991b6 0x18e6369863915ff 0x18e446c84e31781 0x237c5f988df0106)) (q (w 0x18e61a2832c8107 0x1a6a5f8c0b1065d 0xfba5f9c6ab05ee 0x115424547838f06) (w 0x2e862488ba097f7 0x9446783490665 0x2fb41c2841d004e 0x2ff646982fd119a))) (q (q (w 0x1ee43dd87fd0dce 0x239c2b386a30d42 0x126c36986990d4e 0x16a4471865111aa) (w 0x238c32888d50936 0x1a6435388e70ace 0x2ffe36986fd0da6 0x4545de8b9310e9)) (q (w 0x14745a080cd01e6 0x225420e801917da 0x2fb6469852f1062 0x1eec3bc8bfd078d) (w 0x6ec2b385a90f72 0xf1a5fec52f1062 0x1bcc3dd837d0ef2 0x2ff42d888e70f72)))))) (q (q (q (q (q (w 0x1b141a488cf0376 0x3d41998335066e 0x20c3698bed1612 0x235424d852f1062) (w 0x23325f6c65111c6 0xdec0d18b93025a 0x2bc07580ad10ea 0x2420e851d019a)) (q (w 0x126c297883117da 0x1b4c328860f11aa 0x2fb64698bff11c6 0x21d25fec6a71735) (w 0x2aec06d8bc39786 0x36e46988950032 0x2aee3698bed0df9 0x147443a80cd16d5))) (q (q (w 0x234c44a841d1492 0xd245bf88ce912b 0x2c2407a8333066e 0x14bc41881af112a) (w 0x16a43dc87bb0ef2 0x239c5f488d50936 0x162423889e710a6 0x2db422585550ac2)) (q (w 0x100c3698abb11b2 0x1ee647188dd11a6 0x19440ad84470915 0x1ee429388da912b) (w 0x2926362832e8f73 0x100a55dc12d06cd 0x183c3504895912a 0x237c3dc8bc096d7)))) (q (q (q (w 0x2f0611b85f08f73 0x1a725f4c6a30dcd 0xcca5f6c6ab05ee 0x4b42a44bff9782) (w 0x1e163c283ee9803 0xcca601c44b0aa9 0x192c5e54c059612 0xfba3dcc7b9180f)) (q (w 0x1eec3d547998f32 0x1ee65e387b88f57 0x1e923ddc1530abd 0x27061e387a59382) (w 0x6425e3cbd90b59 0x4540c94bd981be 0x302e2c68b9a9813 0x1bc44734c0d8d5a))) (q (q (w 0xd82607c5610ace 0x28f45cd4c1185da 0x30560c988749827 0x281a2e2c3ed0b89) (w 0x7f42e14a07846a 0xc0e0fd83028b87 0x1ada275c3eb09d5 0xfac27746b78baa)) (q (w 0x9960fc826489df 0x9aa133c1f904cd 0x7e4134426b83f2 0x11661f4845884d3) (w 0x13c2276c3eb09d9 0xf9c20e44f187d6 0x9b60fc826c883b 0x191222ec3e908b9))))) (q (q (q (q (w 0xfa422d46458ba6 0x117e1f4845e88b7 0x17c24dcc3e91371 0x174c32445f18ba2) (w 0x190e2e986428c93 0x2bda549c1fb1525 0x175458e4af78782 0x2b460fc8ad0963b)) (q (w 0x282259dc1fd1675 0xf842214a0983ee 0x11061f084408887 0x93a21fc3e1087d) (w 0x17242f4424f83e2 0x1a962e686a48bd3 0x872178c1f305e1 0x172c316421d83de))) (q (q (w 0x18a62e586288c5b 0x87a26bc3e309ad 0xf7c209421f83de 0x10461ef84108827) (w 0x2a3a0fac1f50b81 0x174c33645c18caa 0x305e32a89c48cdb 0x2f225aec6cf16b9)) (q (w 0x193c5064bc981c6 0x2d6636a8b58941b 0x2c320f9c1f313fd 0x81c11349ff94e2) (w 0x107e009841e844f 0x1257eca7115f9 0x1c2c00247098e12 0x1c0e38180048e17)))) (q (q (q (w 0x12382c7050009 0x1cdc10040058e0e 0x1cde39c82008e0f 0x80239cc73b0401) (w 0x1cfc100473b8e7a 0xfbe3c083ee8403 0x1afa212c78b0849 0x1fe439346bf8fda)) (q (w 0x1c7e3f7871e8e4f 0x1ca2390c77d0e41 0x1fc43a147298efa 0x1cfe3f987be8e7b) (w 0x1c0a3a1c7f30eb1 0x1fcc39b47038fe6 0xfbe3f983ee8e6f 0x1ce2382c7eb0e09))) (q (q (w 0x1fac3c147398fd6 0x163ec80048eb3 0x1c6239dc7d90e75 0x1ec43c747198f62) (w 0x1c263d887088efb 0x1d7a3c0c7b10f09 0x1dbc385475f8ede 0x7de0fb80188e17)) (q (w 0x62103c2070031 0x7e400c41fd83fa 0x7ee0fd801883f3 0x62102c2050031) (w 0x22d400c476f9142 0x1e1643980188f07 0x623c5c8bb0031 0x230c00c478f918e)))))))) (q (q (q (q (q (q (q (w 0x1efe42880188f63 0x623ecc8bf0031 0x2c10a40199012 0x4600882148017) (w 0x85200ac0150429 0xf940fa42159146 0x24c445b41f58b8e 0x1fae1f685c28b8f)) (q (w 0x7f23f6c5cf1675 0xf743b741fd87da 0x1e0e49787828edf 0x19b210ac9310429) (w 0x1b644ee466d88e6 0x1e1643e87848fdf 0x1e3a3c5c9350f15 0x24f43d8478f9282))) (q (q (w 0x1efe42d87be8f63 0x623ecc9390fb1 0xf3c52e40199026 0x107e003841e879f) (w 0x1e523f8c19716f1 0x48c5f047f39506 0x202636586fc8ff3 0x2a42428cadd0dc9)) (q (w 0x2c0fd4873803e 0x112424548a18022 0x22d61c183c69147 0x19d245bc12310a5) (w 0x12c13448bb88ee 0x240588b34917f 0xddc14082689187 0x17fa497c37b118f)))) (q (q (q (w 0x1c3c32f493186ba 0x85c19949dd8792 0x2cee222848a94bb 0x15245bcc115031d) (w 0x2d5e27f8b5697c3 0x306634d85010d41 0x19c433b828b1579 0x1bd414786449837)) (q (w 0x152260fcc0b183b 0x15bc09186e9146e 0x101c3bf4c218716 0x4dc0c7440d881a) (w 0x3bc07481fc9847 0x309e1d583d8984b 0x13aa5c5c56f1715 0x2dc2754c298162))) (q (q (w 0x30b62de86a09857 0x322509c0df1425 0x5e40be80a5063a 0x76c2dd40a5831a) (w 0x6420bcc593097a 0x8bc0f9431d81e2 0x135c385879c985f 0x540058a8a9863)) (q (w 0x133c34e4c338022 0x57261bc2ed186b 0x133c6164c398012 0x3a41974c2d85da) (w 0xbb44ef4c3b85fe 0x30f61cd86f693bf 0x30fe07680f51515 0x8c41964c418a3a))))) (q (q (q (q (w 0xbf44638b429887 0xaac1be83d8918f 0x188421e8714988b 0xd4c1ab8c328e2b) (w 0x1ae446f4c4791ba 0x3cc43a4c4991ca 0x1ffc3bd83cc9897 0x3136544848c879b)) (q (w 0x26fc1e34c4f800e 0x1e4c2414c51830e 0xa1432447938cb6 0x27d2629c6130c3a) (w 0x3bc0c849f585da 0xf5c14382e498ab 0x296c3724c5787b6 0x316e310865a98b3))) (q (q (w 0x1bc262ec115030d 0x317e3588c1d983a 0x318621d81150ab5 0x314a631c43b0aa9) (w 0x1c3c3304c5388a2 0x1a043724c658796 0x46c2b7854698cf 0x230e05b88c298d3)) (q (w 0x2e1a635c31f0ded 0xaac1ec4c6d868e 0x5f405380c898df 0x11ac3094c718302) (w 0x17ec13b862c98e7 0x30ce46e8c3284ef 0x135a63ac1b50a59 0x10f42a247998f32)))) (q (q (q (w 0x165c2cc840298ef 0x1f5e38687d68b2f 0xf1a5a5c5051695 0x18843714c798376) (w 0x18a63ea862898f7 0x1bf263ec4cf0a8d 0xb841ec4c7f8db6 0x233c4058853075e)) (q (w 0x6540dd81b9035e 0x19d421886729903 0x321617b832e9907 0xf62357c6af0d35) (w 0xb841ed4c8783b2 0x110a645c1d91913 0x2852021c4830086 0x3945e144438c96))) (q (q (w 0x1bf206dc0db01e2 0x28642d640e58db2 0x16b25e1c6e7142b 0x50c5804c8d9446) (w 0x3246351869a991f 0xde25a1cb43172d 0xe0c63a4c938736 0x28ae5158186992b)) (q (w 0x325e21784350885 0x98c64cc14106f1 0x2e606280b89937 0x32762ad80b509d9) (w 0x16ea64fc0b3065d 0x116c2ad4ca18982 0x2df4276800f016a 0x329617e832c9947)))))) (q (q (q (q (q (w 0x1fa2648c5bd1921 0x16142014ca78e1a 0x1a8c36445858b12 0x32ae1a483d49953) (w 0x1ba2656c1c1031d 0x15d41c585af1432 0x32c631d86f0995f 0xcd419983110605)) (q (w 0x32d62f584029967 0x32de29585210805 0x14f629e85350805 0x155265cc35907b5) (w 0xe141e34c9d993a 0x32f609f85589977 0x2ee265fc3850791 0x318e202851518c6))) (q (q (w 0x330635983430d91 0x1ada661c2fb0669 0x6540c84cc5863e 0x33262608442998f) (w 0x30ca665c8011709 0x3052666c3b10766 0xe142964c15825a 0x334636686fc999f)) (q (w 0x2ffa669ca310a91 0x235c28b86fd0c96 0x1b4c46e88df0d7a 0x335621a87b90d8e) (w 0xd8266bca490d35 0x1b24466834917be 0x335c176869105fa 0x20c369861b048e)))) (q (q (q (w 0x2f7e29587b90a2e 0x183c5a18c151199 0x151c21d811517be 0x1ecc3898a2f0a8a) (w 0x238c24d85a90f7a 0x133c36986fd0c96 0x235c29587b90a2e 0x312466a88df0d7a)) (q (w 0x14ac3dc8bb50ace 0x312446f86bd11ae 0x2f7e2488674976b 0x127433a82d91015) (w 0x2ed44734c158922 0x22dc5d24bb591b6 0xe8c0dd8599119a 0x2ff43798c0f099e))) (q (q (w 0x1ee44188c33119e 0x33041a683490c6a 0x235c65b852b0a5e 0x335436488df0d7a) (w 0x1a9c36988dd11a6 0x279c5fe47b991b6 0x23744698083116f 0x20c2958bdc8107)) (q (w 0x31245da87b911b2 0x126c3108be28107 0x4b4625851c8f73 0x28bc2418549080a) (w 0x30542d487b314fe 0x1a7c17b8c330c7e 0xcba5dac6d7119a 0x2ed434a8be38a2e))))) (q (q (q (q (w 0x1a45f54bb58dfa 0x16b4429849d032a 0x1c4c3da87f90b52 0x233461987ad1506) (w 0xbb417e82f70a8a 0x199434c869b099e 0x170c5da86fb0cce 0x312446e88d3196e)) (q (w 0x17b436086c7087a 0x159c2f187b911c6 0x1eca5f5cbdd11c2 0x1ee42d485d71996) (w 0x6ec66747b98936 0x30cc3558bb4982b 0x233c16b82dd0692 0x281446682ab182a))) (q (q (w 0x237465b8c490dae 0x159c297883111a6 0x17741ae8600976b 0x296c24185490dce) (w 0x1ed453f8a2f1002 0x159c21e85a90f66 0x238c5da86fc982b 0x10f42b388df0f72)) (q (w 0x6ec1c289c0976b 0xbf44678545119a 0x1a6c19b8349099e 0x159c62486c90d32) (w 0x312e16c86789383 0x4b45ed4ccb8c7e 0x28842a485ad022a 0x1b8c3fa87fd145e)))) (q (q (q (w 0x30cc16f86790c3e 0x124424e880b1996 0x159c3dc88e3182a 0xbf45f147b9887a) (w 0x1b143dc88cd16e2 0x1bec4e086a30d56 0x237465b8c49176a 0x14bc41888df11a6)) (q (w 0x238446985c3087a 0x20c4738bdd17d6 0x333442947b991b6 0x27062b085690dea) (w 0x195c5418c811789 0x133c36586fd0a8a 0x18ec32b86fc976b 0x170c34c8bb5181e))) (q (q (w 0x238421e847f11a6 0x32dc29788310d96 0x312435388dd11a6 0x236c04187b917ba) (w 0x2ed614786f48f73 0x1a625f1cb550b5d 0x234c3608beb8b86 0x1b8c3518bea981f)) (q (w 0x18842d487b514b6 0x50c61f4c158936 0xe2c20288530a3a 0x1c4c53f83630906) (w 0x138c2d487bd0f66 0x155261fc1151892 0x30ca640c47708da 0x19e440582df1996))))))) (q (q (q (q (q (q (w 0x1b8a405c491093a 0x1c4c52d83670bee 0x16a461f87bd0f6a 0xbb417e88cd1016) (w 0x1a8c35585c30d42 0x303c60a88e317d6 0x32045b6811511c2 0x138c46988dd196e)) (q (w 0x2ff260acc490daa 0x30544738c3f8b0e 0x234c2718cb71902 0x2f7462486d511ba) (w 0x1ee446c808311b6 0x2e4c066851c982b 0x318e2ac811518c6 0x238c5f586ab1015))) (q (q (w 0x68c6078c630936 0x3204418813b10ea 0x138c65b852f0ab2 0x202e36a88dd11a6) (w 0x16c25f5ca210f9d 0x202c5ee4c0f8376 0x3124473857510a6 0x1ee446c808311b6)) (q (w 0x32da041cc150ac2 0x202e36a84e31902 0x2f72631ca210b61 0x15840418bfd1016) (w 0x236446e88d3182a 0x100a041cc490f72 0xbf41bb47b988e2 0x316e24d8c5a982b)))) (q (q (q (w 0x202e65b880b187d 0x1bca61fc0630111 0x18ec5fe4ccd8c7a 0x335626f89e70806) (w 0x30ae34c8c2b0d35 0x2fda66cc39707a9 0x2fd40414cdb85fa 0x337621d84868107)) (q (w 0x100a66fc23d0be1 0x36c0c84ce18c62 0x68c43a8bdb177a 0x13f43f740db832a) (w 0x2f6e1428264977b 0xb0616087370ea9 0x1d5652f878d0881 0x1bca671c5ed1521))) (q (q (w 0x14043f74ce58c6e 0x317c20145018a16 0x339e32880e498bf 0xdda674c4510915) (w 0x31c1904ceb815e 0xc865aa865e818f 0x1f7a676c5850ab5 0x19445fd4cef8d9a)) (q (w 0x2ef62828bbc97f7 0x1c32678c1e707b5 0x7ca679c2bb057a 0x2f3c46a4cf5860e) (w 0x31243698cf78106 0x178c155865c99f3 0xd2467dc6c907aa 0x1b5c4668385119e))))) (q (q (q (q (w 0x21d2467c37d0c42 0x45443ac12d1402 0xbf446c88cd174a 0x1a6434d84cf09c6) (w 0x2a9446988cf0b86 0x1b8c35186e90f6e 0x238431087b514b6 0x23860ec83d6919f)) (q (w 0x233e47388cf17b9 0x20c267ec34907ad 0x235c67fc0db0a5e 0x233c46fc8df0d7a) (w 0x1e043f386a4919f 0x233c46f85ac8fcf 0x238c62488db19f2 0x237e3658cf6919f))) (q (q (w 0x45417e88751199 0x133c27188d90a8e 0x28bc2e186990d36 0x1b2c35388d30f66) (w 0x21d662488cf11be 0x236c43a8cff0b59 0x23362358b0a90eb 0x270a43ac87517b9)) (q (w 0x329c35248cf8e6a 0x238e0a98b4091bf 0x136c653c6a90d31 0xbf44ec8b3e99ef) (w 0x271622389c499f3 0x1a7a501ca031881 0x146454582ff1492 0x237465b8a030836)))) (q (q (q (w 0x33742a24a0391a6 0x228c50184cf0a2a 0x1b5436988d90b86 0x1bf446988dd196e) (w 0x36c2d687b3145e 0x14bc65b88310956 0x235432688dd11a6 0x312446d8bdd0106)) (q (w 0x11b424540db90ea 0x21d62558ad89063 0x280e25885eb1835 0x100a524c64d0806) (w 0x2a2e3178c971696 0x306a180c30106f5 0x1934369848d0856 0x2cc256cc4b107ee))) (q (q (w 0x12ac5244b3188d6 0x306e176869a9697 0x196c620cb550b61 0x15542228cb6992f) (w 0x158446e88d309c6 0x312436a808311aa 0x36c473856711b2 0x13a465e4cdd91b6)) (q (w 0x33745ee4cbd8daa 0x33fe27e84ee99bb 0x3122680c4730805 0x1b22681ccdd1012) (w 0xfdc1a6851717fe 0x270434c83b30c8a 0x158446e8b9b0dea 0x214c66e8c490d96)))))) (q (q (q (q (q (w 0x170c46d80db0ad2 0x1a9c66e49c191a6 0xff43224bff9892 0x1bd44e083b31856) (w 0x19342e18bff1736 0x23544698d030ca2 0x312436585610106 0x23642b4885319ba)) (q (w 0x202a041c8db01b6 0x337462488dd11a6 0x105c24640838106 0x170e5aa866081b7) (w 0xdda041c08317b9 0x3a40c6485393f6 0x20e5fa808291ab 0x1bf246cca3306c9))) (q (q (w 0xbb419648db8daa 0x27063538c2a91bb 0x311c61986b30d91 0x28f25eec2d705ba) (w 0x2caa5fac5bb0a6e 0x1b043384bff8952 0x1bca619c63b0de2 0x141c35b4c478516)) (q (w 0x1682624c6c90d6f 0x2f0a190c4a70642 0x1aa66ec5750366 0x48c2a34d0388de) (w 0x8c05881f69a0b 0x342607881929a0f 0xde2667c567199d 0x15d45e34d0b84ba)))) (q (q (q (w 0xe442ba852c978f 0x343e12f837a9a1b 0x32fa688c04b03f1 0x1ba2689c567144a) (w 0x91c1524d158716 0x13f44f14d1786ca 0x32fa68ccb270836 0x98c1bd4bd197a2)) (q (w 0x34763878b029a37 0x347e09281290e15 0xe341e3830f0dcd 0xe145088cbe9a43) (w 0x49c09587089a47 0x164c2c78402824f 0xdfc19c83c68257 0xde4189837a9a4b))) (q (q (w 0x34a62b48ba49a4f 0x34ae28384fd0d31 0xa92696c3a50ded 0xad46894d2f85a6) (w 0x334c2d44d31837a 0x35c0c94cd3825a 0x34d627e84ea9a67 0x7ca69bc3130de9)) (q (w 0x2b441544d398146 0x2d42aa4ad1854e 0x1b4437b4d3b8ab6 0x34fe16982a69a7b) (w 0x350633a86090df9 0x4e46a1c1c5031d 0x30a627e8c289a8b 0x15126a3c46908b9))))) (q (q (q (q (w 0x11626a4c5ad1462 0x352e30e861508da 0xf5a6a6c4b70b75 0x309a1a8c3a706a2) (w 0xe9c1eb4c2785aa 0x23c11d842c9a9f 0x29c0c04d518116 0x1aac34d40a782fa)) (q (w 0x7341ed4d5385f2 0xde405983749aab 0x356614386749aaf 0x2aba6adc7b30b59) (w 0x8fc01c4d5d8246 0x6cc42740398222 0x295e3678a568223 0x2bea6afc41b0911))) (q (q (w 0x2b761c58aaf15ba 0x358636789e70ab1 0x2bea6b1c6d50d41 0x11f22d9c4a70b66) (w 0x1bf2029c0530c3e 0xa141524d658dba 0x1eee36e87ba9acf 0x132a6b4c415091d)) (q (w 0x28441e44d6b88d2 0x35be194837a9adb 0x1ee26b8c0af03f5 0x1ee62af855b09fe) (w 0x351e2578d470919 0x35ce154804b15a1 0x107253ec0eb14f9 0x139420ec51d0852)))) (q (q (q (w 0x35de27186a09aeb 0x138c34c83170d41 0x35ee1398ac89af3 0x35f615f8d1d197d) (w 0xaa26bfc64f0549 0x12ba6c0c1f903ee 0x260a6c1c3e707d2 0x6c41e44d85979a)) (q (w 0x13f45934d878706 0x362e23b86489b13 0x2f6e30e8bdb0c25 0x20ba6c6c0eb0319) (w 0x1ee26c7c83d01d6 0x109e247848b084e 0x82c1198303065d 0x14726c8ccb31522))) (q (q (w 0x8645644d9399fe 0x2f8c581421b8436 0x1bcc23b859c9593 0x15d456e4be38dea) (w 0x365e18b86c89b2b 0x18626ccc2b91019 0x194463f4d9b8c3e 0x367e23884cc9b3b)) (q (w 0xa626d0c65119a1 0x1d440d47498e92 0x1526d2c1cd1b47 0x2f6a02ac7050e36) (w 0xe2c435471b8c96 0x33163778cc49b4f 0x36a6142829100a1 0x186a6d5c6c70cf1))))))))) (q (q (q (q (q (q (q (q (w 0x1b64225855b08ee 0x36be14786489b5b 0x156a6d8c2b5197d 0x36ce367813b0b16) (w 0x36d607780e9143d 0x366e32f82471b35 0x1eec27684ff0ab5 0x36e66da81929b6f)) (q (w 0xa641b0821711b9 0x35c246ec7530e26 0x36ee199832d01de 0x1a6a6dec4ff09d9) (w 0x105c5774dbf8fd6 0x193450144178c9a 0x8241188ad29407 0x3bc548820b15df))) (q (q (w 0x33826e0c32f065a 0x11ac22e4ce19542 0x1b2c6058c2a9b87 0x10ac5444c0b8d4e) (w 0x371631086e48857 0x59a6e3c4291511 0x2eaa05dc11f0176 0x19c208fc6d10d4e)) (q (w 0x18726e4c64d0bd6 0x21da6e5c61508da 0x201a6e6c80d00e6 0x374603a8dcf80fe) (w 0x374e43f80711029 0x126c64b4dd59ba2 0x375e03f8884992f 0x203a6ecc39110c5)))) (q (q (q (w 0x376e4878879034e 0x22046eec6bd1115 0x21fc08c885c9bbf 0x4644354de191de) (w 0x16b26f1c8ff111e 0x37540414de58aea 0x37a603f88789bcf 0xb3c48d4deb9212)) (q (w 0x1b4461e4ded904e 0x44005878e987b 0xb0c0054def9332 0xb0c4504df18592) (w 0xa041354df38592 0x4400588989beb 0x1b741bd4df791f2 0x7dc1514df9829e))) (q (q (w 0x854008800b03f2 0x37de00a8df69bf7 0x37ea6fec14b06f1 0x37fe5748dfb802a) (w 0x38062a684ff09dd 0x222400580110f09 0x2bea701c889002a 0xe440d8856f079a)) (q (w 0x4400a889c879b 0x282a702c9130016 0x38c19a4e078c9e 0x194c1524e09844a) (w 0x383632782a29c17 0x19cc33b84731579 0x384632782a69c1f 0x384e0a3814b1139))))) (q (q (q (q (w 0xdd270acae906f1 0x13fc2754e178632 0x386e05983349c33 0x3876154825515a1) (w 0x156a70ac2511c29 0xc4470b4e1f8dba 0x127425389549c2f 0x159c2b4886e9c43)) (q (w 0x72e0e581909c47 0x1a6a712c52703d9 0xa92713c6fb0fda 0xc4419a4e298caa) (w 0x38b603a88ee9c57 0xe6014852b0071 0x19ca717c6c50d31 0x10f42414e318c5e))) (q (q (w 0x363609a8d8c8907 0x164c2dd84750301 0x38d6273841c9c67 0x116a71bccff1611) (w 0x2b6a71cc55f16da 0x3cc5364adb828e 0x38f611283349c77 0x38fe1a983570015)) (q (w 0x352e32986db1a95 0x7b226ec4dd0805 0x16140bf4e4182fe 0x21842ba897a9c87) (w 0x1b5c6c94e239c46 0x391632587ea9b27 0x1912723c6a70de5 0xb2410a4e4988ee)))) (q (q (q (w 0x352e12f8d4a9c97 0x30d24f5c65313d5 0xfe42d14c358d46 0x388c55345a387ee) (w 0x168e2d18b48954f 0x22325a4c35707b5 0x392437a4e238c42 0x130c2014e498de6)) (q (w 0xb1c7014e4d897a 0x279c2ce4e4f859a 0x142c2cb8471147a 0x185c36985c49ca3) (w 0x10d45e046178c32 0x395635b8e538d92 0x16ba72bc3fd0995 0x1a3c2e24e598936))) (q (q (w 0x39761cd83d49cb7 0x1f7e3178c6b0fbd 0x31ae3798e510ded 0x552728c6b91115) (w 0xe7c3794e5f809a 0x2242730c6d10d66 0x39444484e638d72 0x399e35e88809ccb)) (q (w 0x1522734c43d1105 0x13142014e6b887a 0x271e15589c69cdb 0x34d2737c6fb054d) (w 0x7fc1784e71996e 0x1c243a2875d043e 0xd841b2801d013e 0x1dc44e687630532)))))) (q (q (q (q (q (w 0xd920ffc24d078a 0x1dc401fc763007e 0x7fe12683c503fe 0x17f201fc24d007d) (w 0x159c441475d849a 0x39d62b086f69ce7 0x122a73bc04d02bd 0x83c1dd4e79896e)) (q (w 0xd2466c43b98772 0x313637d8c4c8777 0x39ee2cb83b30df1 0xcb253cc6cb14f1) (w 0x19342f84e7d8692 0xf3e1e783da9cff 0x2352740c2c91691 0xc0a70dc0e91c36))) (q (q (w 0x3a0e18b8691016e 0x10c42f8866f1afd 0x3a1621e89aa8863 0xf52743ca6d143d) (w 0xc0a744c2c3075a 0x3a2e199832d015e 0x3342746c2470541 0x1eac6824e8f8ca6)) (q (w 0x37c0e54e91899e 0xeac1d38e029d27 0x3a5e13082a49d2b 0x3a6616e82d71c05) (w 0x383c364850719c1 0x3a2c1b6832c99c3 0x8f411b82a69d37 0x52c0a38e869d3b)))) (q (q (q (w 0x123274fc0f31402 0x280a215c42b0862 0x11744dd4a0387ee 0x17b47074ea187ee) (w 0x4400a87d89d47 0xd5c1a989911c7e 0x391e3658e469c7f 0x2ff254fc0e9153d)) (q (w 0x100429f4ea58ac2 0x9746b843fb87f6 0x87a753c37706f2 0x1f1c39e83ef0002) (w 0x172411685e90f8a 0xd641cc83d68003 0x201c0de8884845b 0x160450b435993f2))) (q (q (w 0x17a624d85b08b93 0x1f161c181b5144d 0x11ec03283b50ded 0xfdc1fe853e8f8f) (w 0x1fb61f687ec93f3 0x341a336c28b0cd9 0x145c6144a2787d6 0x33162858cc49853)) (q (w 0x340a683c0b51c01 0x174c3234d038092 0x2f062e88bc08c8f 0x376a6dac0f31b69) (w 0x7541a84ddb86b2 0x23361f488cc86a3 0x39e2598c3eb1661 0x1b546bb4e018caa))))) (q (q (q (q (w 0x8b60ea822c9aef 0x332a64dc6db1935 0x1b5c1804ccb897e 0x33463258cd08603) (w 0x354a450c0151141 0x12c46e44d538dae 0x37606e8ba88963 0x1f7a6e4c64b1c61)) (q (w 0x3d471e47df8d9a 0x36e65008db89c63 0x3a5a71ec3eb1ce1 0x292c5be4e718ca6) (w 0x314e36c8c5296fb 0x1e62463c6d7118d 0x1b34545479987c6 0x1f9e2e687e69517))) (q (q (w 0x33523aac3e10ea9 0x2bcc3dc4cd587d6 0x394e54e8e528f73 0x39ea686c1b51a19) (w 0x8247514e798422 0x2ce60038b389cf7 0x35025c7c211171d 0x3468c4d418c96)) (q (w 0x7be0f7821a9a33 0x307a10dc10f1c49 0x292c6514c1f8d96 0x1f1e03387c69947) (w 0x1162215c6550855 0x38963098615009e 0x22826bcc6d51af1 0x1b4464948a1842a)))) (q (q (q (w 0x3a5e32a841c9927 0x314a6c9c6dd1b25 0x73459c4c538ca2 0x2f761688bdc9673) (w 0x1f1a1e6c2bf0799 0x2e7c21547c788f2 0x3a8e14286448857 0x3aa6026854f08b9)) (q (w 0x32ca6fbc8f91bed 0x240aa4eab844a 0x1af447d4ead800e 0x37d66fa82a09d5f) (w 0xa9a758c0230321 0x1c61c4eb39ca6 0x109a75ac1931873 0x28842d64eb788a2))) (q (q (w 0xf5275dc5751d73 0x9aa75ec33f0752 0x182e305804f050a 0x308275fc33f07a9) (w 0x8846fd4ec1887a 0x5c44e4ec3854e 0x3a45b94ec58026 0x3b26189832e9d8f)) (q (w 0x25aa765c5d31c49 0x3b3642f895d195e 0x1072767c0b30605 0x245484ed1899e) (w 0x174c3394ed38606 0x296c57d4ed58ba2 0x235276cc7b51daf 0x94c1024edb826a))))))) (q (q (q (q (q (q (w 0x3b1417b82ff1c0a 0xcbc18b8ece9d8b 0x3a845444ecf8326 0x13c3804edd9a8e) (w 0x4410a81f69dbf 0x3a2c695853e9dc3 0x17c4199820b01e6 0x10d437d87ed1ca6)) (q (w 0x394c1994ee38d92 0x3b9e09d890c9dcb 0x201a774c1af10ad 0x16ea775c88503ca) (w 0x327c46a4eed919a 0x70c5d84eef81d2 0x184c02782649763 0x8c474542658c2a))) (q (q (w 0x3bce0e18d4e9de3 0x7da77acc231b75 0x360277bcdbb044a 0x1b2277cc0e901de) (w 0x127c4a54efb863e 0xc5c1974efd9036 0x3a541eb4eff8d92 0x3c0e2f186c89e03)) (q (w 0xbdc3558e530659 0x3c1e22889ba9e0b 0x192630a8dcb0c91 0x3c2600880151b01) (w 0xb0c16482151be2 0x4400a878a9e17 0x3c3616482c31be2 0x1c0264fc0e9193d)))) (q (q (q (w 0x64a787c00708aa 0x360c77b8ef9193e 0x3c4e31083209e23 0x3450f8db514e1) (w 0x3c5e21e854a9e2b 0x1aba78cc43d0c01 0x159c48e46af8d96 0x3c761288e069e37)) (q (w 0x79a21cc439006d 0x37ea78fc4b9096a 0xeea790c397072a 0x22fc1bb4f2385ae) (w 0x2a6e1ca820f1536 0x240568a910655 0x3c96073832e8657 0x19e2793c6d706e9))) (q (q (w 0x18f437b4f298b72 0x3cb62c98b1e9e57 0x3cbe66d82311949 0x1bec150832306e9) (w 0x540fe4f31854a 0x3cce2e7800b0022 0x7da79ac2f31141 0x8540088f37802a)) (q (w 0x3cee1618cd89e73 0x1db2790c2211e41 0xb241ea476d8e76 0x1340ab4f3d86ae) (w 0x382a79fcd5706f2 0x9c2464e0b84be 0x3d0e27186989e83 0x15d47a2ced91cb1))))) (q (q (q (q (w 0x3d26068870a9e8f 0x2b2e57d8acb1605 0x3cd2697c64f1a5d 0x3d2e1bd83790742) (w 0x3d361ce82f306e5 0x3cd27a7c5c50c35 0x3c9a7a8c2d505b6 0x8c1974f2785fa)) (q (w 0xcba7a9c2fd194a 0x3d5601182231e6a 0x3da7abc6d10de5 0x1b6c30a4f598a32) (w 0x3d7611282a69eb7 0x147453884291615 0x3cfe2a78f3e9617 0x3d7e293853b01ed))) (q (q (w 0xcbc77f82fd0d6d 0x149c29d86c901ee 0x3d360a08f4c9ec3 0xbec1b980ad065d) (w 0x3d9630f865c9ec7 0x201a7b3c6530c39 0x8841534f698572 0x3db6076832e9ed7)) (q (w 0x9a27b7c36907a9 0x2dc25b5ca2716d6 0x98c07b87eb0a2e 0x1adc5cb8b6b001e) (w 0x88c1cd86c90212 0xf6c19782370442 0xe5470183450462 0x30d43734b6b872e)))) (q (q (q (w 0x2f0c4424c358a8e 0x1b240ca8f610d46 0x54c441856f1692 0x2dac1bd80ad0f0a) (w 0xe64427837d065e 0x88c1a2839b1126 0xe5470182370462 0x380c1a2832d072e)) (q (w 0x31225b5c397072a 0x3d41994f618bda 0x3dce17e8e649ee3 0xd347994b6b96d6) (w 0xe7c1bb4f758686 0x13c5804f778da2 0x3c46c74f798096 0x3bc4174d8f8a1e))) (q (q (w 0x544174f7b81d2 0x210c00588430022 0x2dec36786f49efb 0x2c3ec4b7b8d9e) (w 0x3dfe4c880150022 0x7e26abc2511aad 0x229a7c0c0150016 0x253c00a80110016)) (q (w 0x1b2437686729f07 0x121c03a88a69f0b 0x19ae33586c89f0f 0x64364866f1f0d) (w 0x4c00b83e911a6 0x1e2a469c00d07ce 0x3e263c78f878d72 0x25ca7c5c2f50659)))))) (q (q (q (q (q (w 0x338c7c54f8d8d72 0x79a7c7c009002a 0x3e466dd833301c6 0x37527c9c11910c1) (w 0x122c7c880230326 0x3e3c0ae8f8905c2 0x233433786cf1c8e 0x2a7436485eb0b2e)) (q (w 0x2f9c17082d711a6 0x1be437985b70106 0x29dc7ab83d507ae 0x14fc07981e69f1f) (w 0x1c0078d910212 0x17ac2db85971f1e 0x1be42828a9d0d92 0xf5c4698f571c8e))) (q (q (w 0x19ac53b83d505c2 0x1b441ba466b87aa 0x3e3e0fb832c91a7 0x4400582d7042a) (w 0x175435988a1002a 0xf5416b8be70cd6 0x3e4603a80188cd7 0x54008800b1f06)) (q (w 0x1b245ee86b31f2b 0x19ac333864d153a 0x2f9c1ea82e105ae 0x2f762f18ca88cd7) (w 0x228400a800b1f1d 0x2f9e10a8a9d0022 0x32a633583a9075a 0x14fc0f380eb1d9d)))) (q (q (q (w 0x3e6608c88689f2f 0x12fc7cb81c91ba9 0x193c21780830806 0x2e0c33c84c110ea) (w 0x1b2437686a70d62 0x8341d7839b002e 0xb7433585ed1692 0x1a9c3644f979952)) (q (w 0x2e0c3278de69f37 0x17b433586c90dda 0x19347c24f9d9952 0xb743358f9d1f0b) (w 0x1f827cecca90bda 0x17b47c247e1849a 0x3e1665482dd0cd6 0x25ca716ce2d1019))) (q (q (w 0x180409189790b7e 0x1ecc389880106ca 0x15a42d54f9f8f7a 0x10f44b645ab9f3e) (w 0x34241014f9f9296 0x1d44064fa180a2 0x3e9635c899e9f47 0x6247674fa79352)) (q (w 0x14fc1f984751f42 0x10bc6b582670996 0x1ac45c186790c9e 0x7247c286c90dda) (w 0x37241d6839b1f3a 0x3e5c16e866b1692 0x132e65485ed1f36 0x35ae21784bf0805))))) (q (q (q (q (w 0x19ac37686b10cf2 0x32a42f682dd041a 0x372449c86c91f0b 0x32a416e85ed0996) (w 0x3e4e0968f929f3b 0x3e8665485ed0d91 0x20c21e824d0b55 0x22bc44c87bf1166)) (q (w 0x19342488b7d114e 0xfac00983f30c9e 0x3e145c18679001a 0x3e8437786ed0dd6) (w 0xe6c1be84cb1f3a 0x2d240ca8dc9075e 0x3e6c7cb82dd0cd6 0x3ca2265cca90bda))) (q (q (w 0x2d2426586c90dda 0x19ac65482dd0bda 0x16ae2da86f08997 0x16ac2ea86b10981) (w 0x16ae33986790df6 0x2dd2335c3490995 0xe6c46946ed887a 0x2e0e327808291a7)) (q (w 0x32a6413807512ad 0x4400a800b1165 0x6cc0d788029b93 0x48c096884e9e53) (w 0x3e5e08d88549f0b 0x3e760cf81a31035 0x37227d0c0110031 0x2c3c54dc992fe)))) (q (q (q (w 0x3ea64c68011002a 0x37ba7d5c3a907ad 0x1c443b4def802a 0x1c44464fad901a) (w 0xa641268faf9046 0x2db458585589f63 0x1046bd4fb389c6 0x7341ec4d7b8532)) (q (w 0x2bae12f8aea9f6b 0x3c9a7dbc07f1295 0x368c4a54fb984b2 0x3ef615b83c89f77) (w 0xbc4352875f0fd1 0x26d448c475f8616 0x18843ae49b595f2 0x21140d0888a9f7f))) (q (q (w 0x3f0e19182a29f83 0x9a27e2c2fd0d39 0xf627e3c7ed0c1e 0x23642a44fc985aa) (w 0x33a63288ce89f97 0x3f3640b80711101 0x1dec63c4fcf91ae 0x3f4e2b887809fa3)) (q (w 0x3f560c78137143d 0x642127c041049d 0x91c2ff4fd79b6a 0x33cc3f44fd9854a) (w 0x93e12782989fb7 0x15cc2b8830f0fcd 0x188457d86e5078e 0x15cc2b887868fcf)))))))) (q (q (q (q (q (q (q (w 0xc3c7ed86a49fbb 0x296c2d786e50ae2 0x196c3f187dd1442 0x196e3518c1a861f) (w 0x3f4a3eec4570c39 0x38c1994c1b8ae6 0xa6400e821e9fa7 0x87e25185b0803b)) (q (w 0x22aa7edc07f1101 0x126c57a4fdf8442 0x87c2b385730ae2 0x2a945108afb1606) (w 0x1dcc3bb877914b6 0x1cf400e421f8792 0x2fc4350401d8e0e 0x159c2d7473d85fe))) (q (q (w 0x105e20b840295eb 0x1dca7f0c12d1101 0x74c0484c5998b2 0xd9463086009fc7) (w 0x122a630c7631002 0x4a437f4fe588a6 0x17c425d86749fcf 0x3fa63648b2b0a6e)) (q (w 0x22aa314c7390c51 0x2e727f5c2cd058e 0x10ec228895b025a 0x3fbe32986fc9fdb) (w 0x3fc6318844b0c31 0x205c42f81791711 0x3fd63f486a49fe7 0x6940cd8ff312b9)))) (q (q (q (w 0x20f449289610352 0x350c5a74ff38342 0x1a8c6e24ff7822a 0x3fe606b8ab89b8b) (w 0x3fee3508c1909d5 0x3ff637485f70a91 0x30d25b1c24716c5 0x22aa61aca5b1506)) (q (w 0x37144b24fff8756 0x193c3298e2712ce 0xd544554dc5924a 0xd441ec83db0756) (w 0x193c37e435583aa 0x400e3898d16a003 0xd4416482c31155 0xe9c7ff435586aa))) (q (q (w 0x2bd62538af49fff 0x33a2802c3531de5 0x35f44b2500788e6 0x195432989671c42) (w 0x12a45c450098c9e 0xd8c75c87688953 0x402e1c581190aea 0x403609685671455)) (q (w 0x403e189831114ed 0x40461d883b31155 0x39d2809c7631a2d 0x288432f85af0c3e) (w 0x39d63bb8779154a 0x17c280ad0030f79 0x15a46825017886a 0x406e35988aaa033))))) (q (q (q (q (w 0x2cca80ec11906c5 0x2d343de4b33851e 0x1a9c71386fc969b 0x14c4650501f8d96) (w 0x40862b487c49943 0x14ce2dd85331c99 0x2cce80f8b3317f9 0x408e36586a70de9)) (q (w 0x367e4dd8d9f0915 0x3ae25eacbd50ce9 0x22aa812c7690ad2 0x1fc4a35027875a) (w 0x40ae30f8acea053 0x19d455084770805 0x2cac23c808ea05b 0x205c0e784c70b76))) (q (q (w 0xaac15b82b512ce 0x205a817c92512c2 0x217c0ec903180e2 0x19447f68426a067) (w 0x24944b0807f128e 0x3fb6096895b022a 0x32463ae8c910dc9 0x259a7f3c1251fcd)) (q (w 0x2ca630f86211652 0xf5a81ac57d1655 0x159c373503786a6 0x40ee2c98b2aa073) (w 0xcdc7cd503d8b76 0xea4813503f8bc6 0xff45ab8c5ea04f 0x1c22820c6cb07f2)))) (q (q (q (w 0x19d2821c07b00ee 0x411e31790458c96 0x41260e784c70b75 0x205a816c5052059) (w 0x165442f504b80ea 0x41361be83832046 0x29c37c86b30191 0x14c4719847508e6)) (q (w 0x71481e8b2b0a76 0xdf41c1885f0b2a 0x251a053c92512c2 0x4b461a4595a096) (w 0x12c2134e338ace 0x6fc50e504b8c3a 0x256c42f813b209f 0x38ca828c5670aea))) (q (q (w 0xd92719c12d149a 0x28bc52d8ffd9ffa 0x414e3b887730ec6 0x1ef46008ba10b5d) (w 0x32fc15590030f5a 0x256c2b3812d20a6 0x1bf45e586d512ca 0x6a4478896b070a)) (q (w 0x38ca5d0c65512ba 0x41563b887730ec6 0x414c82a86d312c9 0x300282ac12d0ace) (w 0x25943d69057887a 0x23c40968bcb2006 0x259c7a28964a0b3 0xaac82c864f0ca6)))))) (q (q (q (q (q (w 0xe142b39055197e 0x25740d488f112d6 0x1de282dcba1128e 0x417e24d905d98c6) (w 0x17943f38c630ff9 0x417c1e38cbf061e 0x259c4b2849b0c42 0x1bf4327865312c6)) (q (w 0x248c82d895b0daa 0x25ac1c288a912be 0x25740d4867b11e2 0x22aa187cba1128e) (w 0x1b923f3c343069a 0xc3c4404ba197ba 0x1fd45178c00861f 0x187c24586e90876))) (q (q (w 0xaac40b84b90cea 0x159c82a8cbf1b62 0x19344ae81a9070a 0x256c32688daa0b7) (w 0x220418788d720b6 0x186282dc8f112d6 0x17fa830c27f0516 0x934310803f043e)) (q (w 0xadc1e487711002 0x12446cd403f870a 0x28bc7f68ce91a46 0xf243bb8aa50ee2) (w 0x19440d48385056e 0x1b5401f896508a2 0xadc1e4905512b6 0x257c491905b12ce)))) (q (q (q (w 0x6a4478896b070a 0xc3c46b895d1102 0x19dc31f8cb4843f 0x366e6b58cb58cea) (w 0x3fb6364902b0cf1 0x287c29f802f1fc5 0x161417f855b089a 0x17b42f58bf70806)) (q (w 0x1b5449289611fda 0x235c10f90289fc7 0x2f5210fc881061e 0x2f4c510830f8c3e) (w 0xf1c41e82c70ef2 0x257419b834f0fce 0x2f4e478896b070a 0x2f5647882ab199d))) (q (q (w 0x40ae1948c290d3d 0x94c45586ab190a 0x2f541538e7b054a 0x1fac5e98c3b1dee) (w 0x256c2b38925180e 0x25ac4ae821f11b6 0x2f56126836097a7 0x296c510830f0dd1)) (q (w 0x2fda187c7730ef2 0x18cc2f688ab05ee 0x237a319c6750cee 0x13cc52d86e71a42) (w 0x13142d784030f6a 0x2bc2279c491097e 0x2fdc12687ff05da 0x187c2f689650dd2))))) (q (q (q (q (w 0xcdc33a86770c66 0x205c18783c709e6 0xaac15a82af055a 0x159c5e988d7199e) (w 0x25844af88db12b6 0xe144ae89251152 0xc3e33d88f112d6 0x205c16f82d91155)) (q (w 0x12043e244f380ea 0x177c42f86010aea 0x205c0c782990382 0x1d408a89cd1002) (w 0x25741e48d230ee2 0x19e2240c24d070a 0x1b0c30f8ccb1cda 0xbb460c869b1922))) (q (q (w 0x1d8c4008a5b06c2 0x1f9c1e387710ee6 0xe144928961066e 0x14fa319c8f1049a) (w 0x37c2f68fed085e 0xbb41978bf71832 0x1dcc3b18a5b06c2 0x32b45a74bd38ee2)) (q (w 0x159c21e8fcb022a 0x32164ae88f112b6 0xd941b0809f19e9 0x12fc024845a9923) (w 0x2d647f1855b014a 0x414442f813b0382 0x1fd42d685610aea 0x32443b487631442)))) (q (q (q (w 0x18cc5e983c7190a 0xad415782ad102e 0x259412684f30902 0x2fcc46b894712c6) (w 0x193c3268e450c96 0x25744af830f0df6 0x19ec478896b070a 0x37450f40a5843e)) (q (w 0x37c61d818b026e 0x217c41e8817069e 0x6540da81bb037a 0x29610f895d014a) (w 0x2bec187cbcb12c9 0x22aa240c77314b6 0x3bdc11082a504a6 0xaac7828c3b054e))) (q (q (w 0x12041e38cbf066e 0x259c4788385124a 0x236c4ad8567014a 0x12064b5895d043e) (w 0x120446b803f061d 0x2574478895f1246 0xc3e052896712d6 0xcdc0c781371ded)) (q (w 0x3b341e381c11db6 0x205c24d862120be 0x194c804894712ca 0xe144ae89250caa) (w 0x259c10f88f112d6 0x251a240c30f014a 0xfc4b2865120be 0x120446b82b70792))))))) (q (q (q (q (q (q (w 0x25744af8923061e 0x259c478896b070a 0x2fa4729430f814a 0x4541b187630fea) (w 0xcbc199818b05da 0x20f41a780df20a2 0x29418781950376 0x25ac1c2895d043e)) (q (w 0x1ae44b140a591e2 0x242c052821f92d2 0x394c18b8e54814b 0x270c4fa8362861f) (w 0xf243b8872b0ec6 0x3f7c7454481825a 0x18ce5f98a9689e7 0x18cc5acc6cb152d))) (q (q (w 0x259c7f589630fd6 0x2a8466a84ea8c67 0x1a6c34c8d2b05fe 0x2a5c550c9610d4e) (w 0x258c5ac89630fd6 0x2944b38cd10c66 0x2f4e06c8a1e8c67 0x171431b8ae91c8d)) (q (w 0x1f9c31b82550c2a 0x10d466f46158d9a 0x196454b8be99f36 0x10d42cb4c8592c6) (w 0x406a66acf9b2046 0xa941108e5304aa 0x1a9c7594cdf854e 0x19646428cde99eb)))) (q (q (q (w 0x391c54b46158c2a 0x39b6145828719bf 0x1a9c53c8a0f1f85 0x2d643f38e6d152e) (w 0x33025acc9630fd6 0x33d410f4e6da02e 0x18545ac8659190a 0x185605288d70c66)) (q (w 0x18b2319c2f70d5d 0x71c50e462d8fae 0x23c442f81191102 0x158429646af822a) (w 0x391c5fe837d0faf 0x28764b18a970c5e 0x411c40b84bf1515 0x258450e82ab056a))) (q (q (w 0x304453c4a1d924a 0xf243b88a970ec6 0x335466687e696b3 0x24944b086cb0d4e) (w 0xdf41c1885f152e 0x3046478824d16b2 0xaac54b86cb1541 0x28744b287eb1822)) (q (w 0x2ff250ec95d12c6 0x14b432e85610c3e 0x16b2550cf9b0bc6 0x18dc5fe8c118ac2) (w 0x1ae44b48aa10fce 0x1ddc552896712c6 0xdf41e487791442 0x28744b382b712ba))))) (q (q (q (q (w 0x321605286151216 0x1ae45528aa112d1 0x2a5a550c3c90eee 0xe0c42f8cf599aa) (w 0x24944b087e71542 0x3ace4b1895d11e2 0x258c759863719bd 0x321450e8967056e)) (q (w 0x321630a890b014a 0x2d664b187eb16b1 0x93415b8cdf86fa 0x30aa759c8f112ca) (w 0x1a9c82090230b16 0x217c54b86cb1d9b 0x258c3f58b590706 0x259c15b892512c2))) (q (q (w 0x3acc782c965049a 0x185450e8967190a 0x1856052890b11e2 0xc4089816f0315) (w 0x5be06f90110696 0xd3c0c5ccd5043d 0x217c41e881702de 0x6d40dd81bd1102)) (q (w 0x258430a81950352 0x294485895d124a 0x25a47528e5882df 0x1f9c35c8a210c6e) (w 0x18561e48aa10ef2 0x217c1e5833719e9 0x18541be83831cea 0x251c4b182b70936)))) (q (q (q (w 0x192c32888d712ce 0x23c449289610ca6 0x158437846158df6 0x2884353828f1cb2) (w 0x2a843bc8a970fce 0x217a50ec37d0792 0xf2c1c183370316 0x258450e8e750792)) (q (w 0x126c4b188f1124a 0x325c30f88b68317 0x3e6c61585e3086a 0x88474586a72082) (w 0x258480883b1069a 0x220250ec967124a 0xcdc35781191dc6 0x1dec38983c706c6))) (q (q (w 0xbb42b08e590f7a 0x2a5c353901f1666 0x24941be8a1d10be 0x205c4b187ed11e2) (w 0x19544a3818b057e 0x257405286fb0c2a 0x5bc32789671216 0x24944b08ecc8317)) (q (w 0x28762f18f9a8d5f 0x2a941e3903f1775 0xe0c3de87b70ef6 0x187c2b0885f1cb2) (w 0x87c72390230d5e 0x19544b389470316 0x1bec478864f0fda 0x2940b7895d0c2a)))))) (q (q (q (q (q (w 0x3e6c54b418b9216 0x1abe808834d0bda 0x1da45fe8a211821 0xbb41da83610c7a) (w 0x2a5c1be8a790c66 0x2d6415b89670d5e 0x235c12689630fd6 0x18544b288f10316)) (q (w 0x242c4ae80a502de 0x1f9c7cd46af86fa 0x1a9c7238ccd0cc6 0x258c7828a970df6) (w 0x62c46b86af11e2 0x294485895d0c2a 0x2f6441e40a582de 0x6540d481bb1102))) (q (q (w 0x296485895d014a 0x5be18983190659 0x256c0968ff71101 0x62e47880a511b6) (w 0x87a30ac749197d 0x76c81e46639796 0x205c4a386af896e 0x24944b0807100fe)) (q (w 0x2d6676d8fd49543 0xbb4608c56f1869 0x4b4550836310be 0x1a242b78d04990b) (w 0x32141b1885f12d2 0x259a642c12d1542 0xd0c3728feb0c42 0xaac04d84810ebe)))) (q (q (q (w 0x296c2b589c306c6 0x414c39587632026 0x4b41c287710ee6 0x2ffc4184cf591e2) (w 0x8843518fe91656 0x25845948e6f0dca 0x34e2594c6fd124a 0xd8c1258d39860e)) (q (w 0x2746184e6f86ca 0x1c444e1807900fa 0x152c2b58e6f0ed2 0x2ca44a3843d20b2) (w 0x404c80187f50f5a 0xf1c1558337045e 0x248c0968cf5197e 0xe1405288a912be))) (q (q (w 0x259448588f112d6 0x23c2594c67b0cc6 0xafc5814c319fee 0x12ec25e8967102e) (w 0x71481e84911656 0x414c552856f10be 0xe1449289610eee 0x64c355902a8977)) (q (w 0xa94129804b1156 0x30ec1538ef70442 0xf1c15583370fd6 0x220461884bb197e) (w 0x249437e86df1652 0x23c44b58385014a 0x256c33189651216 0x19d42b7876a9653))))) (q (q (q (q (w 0x205c55084c710be 0xadc15a87f512ce 0xd9469187630556 0x1b7a3b5c385025a) (w 0x40bc37e8d230316 0x235c126876b1102 0x242c478895b1652 0x198c4b2896b014a)) (q (w 0x62c46d821e8317 0x1b9c27d875e8317 0x296c1b180bb02ce 0x1dc43b987630e4e) (w 0x202410f46638ade 0x3fdc1b2418b8316 0x2caa053c881014e 0x1dae49289610c76))) (q (q (w 0x2bb2550c7eb1815 0x17ac6644aed887a 0x1a9c6098c0d1542 0x30aa550c92512c2) (w 0x1a9c49289612082 0x302e1108e8a9653 0x205a279c7e709e5 0x45403a818f039e)) (q (w 0x3f846914c0d9a46 0x40bc7ed4c31981a 0x25941268c311993 0x193432588d7128e) (w 0x175c32e4c318c9e 0x20045528b8519eb 0x188465f87710eee 0x5e60bc8b2a9cdf)))) (q (q (q (w 0x217c73782bf102e 0x259421e86211842 0x19543298963128e 0x30c44b3892512c2) (w 0x2bec2a184ba9d4b 0x19444b189651cde 0x28bc642888114b6 0x1d8c37d8773070a)) (q (w 0x235c15b8cbf0ee2 0x12ee61889671d4a 0x20f442f8b4f0cc5 0x16ec29d81c50a87) (w 0x2caa331c95b11e2 0x1d440b8e6f897a 0xe1449289610cc6 0xadc4b186b9197e))) (q (q (w 0x25ac4ad8c3112ce 0x62c478890b014a 0x14ec2c985428cc7 0x23c449289611656) (w 0x258c35c866312b6 0x321444084bb128e 0x1dc43b98763145e 0x3a9446b82b7197e)) (q (w 0x2944ad8c3112ce 0x25ac1c2818b0df6 0x3efa25dc90b11e2 0x18543b885df1002) (w 0x259415b824d197e 0x194446b896712c6 0x3f6a2a1c6550c9a 0x25941268cc9181a)))))))))) (q (q (q (q (q (w 0x294327864b11ae 0x62c4b58543128e 0x16ea2c9c8f11216 0x73c30ace6f206a) (w 0x1fc4408075102e 0x24944b0865311ae 0x1d7a331c543128e 0x2e541b1809b0d02)) (q (w 0x205c0e788810232 0x108c24f85bb0af2 0x158427b84630922 0x2bec3728b030cba) (w 0x1cac3b18a5b154a 0x32fc3b887730eee 0xe142d3895f1246 0x18842a189470a82))) (q (q (w 0x62c25d866312ca 0x25ac478890b014a 0x217a2a1c59312ce 0x45408c8a1703b6) (w 0x2bec176856106c6 0x1d8c54b8a5b1b8a 0x24944b087710ee6 0xbc22bcc9630df6)) (q (w 0x1c1c1b1809b0eae 0x217c6928119172a 0x257c0f081db107a 0x23c41c280a51152) (w 0x1d5e3b1872b1216 0x3fd250bce6f0b75 0x2bec3728cf309ee 0x1ae43ab87f51a4a)))) (q (q (q (w 0xe14454895f0af2 0x23c433189650c42 0x258c15d82bd12d6 0x78441e82b711ae) (w 0x24940c584bb0c2a 0x150c15f881712c2 0x2942c989671216 0x13dc0e7888089ef)) (q (w 0x150c15f88170c2a 0x258425d859312ce 0x12ee052890b124a 0x1fb43298b29043d) (w 0x29a10fc6fb0c9e 0x18043e8871300fe 0x10f412689690b7e 0x251c4b189651542))) (q (q (w 0x242c326864b0ed6 0x256c25d818b014a 0x130c51e40a791e2 0x22040e78bf5142e) (w 0x258403a881700fe 0x130e3288947124a 0x25941268cdf1e09 0x235c05384c309ef)) (q (w 0x29448588f1043e 0x40a2053c4bb0316 0x40bc4b388810c9a 0x29c10f88d7056e) (w 0x12ec0c580a51216 0x87e0f08532814f 0x10ec46e87d10c01 0x1ac42df8c9d0d8a))))) (q (q (q (w 0x1bc4126837d12d2 0x258c4b286f717fa 0x193c325876b11ae 0x130e2bf86fb11e2) (w 0x187c3f38a1d0cb9 0x1a9c5fe8aa516f6 0x14ce1e48a970eee 0x1acc651864109e5)) (q (w 0x41345ae86f70d62 0x194c4b1853306fa 0x1bec48588f10caa 0x29c26189670afe) (w 0x13ce052818b0976 0x1bdc35886051939 0x1bec1be904d16ba 0x23c44b185330afe))) (q (q (w 0x130c4b3857f1216 0x2940c584bb014e 0x130c27988d709ee 0x62c052890b11e2) (w 0x1bc2261c0a70976 0x24943b585ab0d82 0x2ccc81144f38df6 0x18540ed8963152e)) (q (w 0xafc15b881711ae 0x130c15584f312ce 0x24944b080a70afe 0x12ec0c580a51216) (w 0x14f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3874275668825586860071),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,50180425894263872336332128754988285986),(28,64987068548196707719053447),(31,20771479611373918284407259527203119136),(33,827043686533867342118183862342),(41,8117504253868194504717),(42,1541626551262151097847801211600902),(65,1425454),(82,1008923977161588822),(83,963875885856505888),(92,63475173277808086433841299),(93,703177750965524787600633831443),(99,73751411801025943633633427),(101,1013416029702004872),(109,1071971074416648327),(110,87421443252359),(114,15973834971),(136,5829873742162616893457),(143,139104530219195),(147,122407096840658888262115334),(149,8412728729037172129949),(172,539802914745270832857835733131),(173,8412728724089973891266),(183,12685058214),(188,1026944423119003793),(229,123705729687702),(241,9224362949183415115915),(247,2089335797133173826439968242941962),(249,34458075442046894512341010),(250,194621209362531),(251,873790146729820294),(252,873792345753075846),(253,873796743799586950),(254,124804368777350),(255,155186539809360769894013406616960666820642),(256,14905419600110310195234),(257,873791246241448070),(258,873793445264703622),(259,873797843311214726),(266,107214464712872),(269,7932964744539193704592),(270,1324083581899038726),(271,8412728728487013326993),(275,869294245831622790),(278,106115422724249),(295,747805852612901954708832616486),(306,619041959436878880846095171756),(307,1053944579064430763),(308,1053937981860438154),(309,1053944578930204810),(310,1053944579064422538),(315,7383693401798483610300883088785451),(352,2271877479334687806636249575604240),(371,1080969475564880016),(372,1071971074416271499),(376,1378164161628233746),(384,1094477525197996179),(385,1089973376486105234),(391,76171255940842580673454247),(398,118208238706823),(400,4169450602747650113553),(405,6789203555527574118547),(424,106115020071065),(426,7896075754493575372886),(428,1008893187613794337),(476,1135012671898730652),(477,106115422879917),(486,309519165923762277076787503121),(487,72241730306570349025026208),(503,14499591248083033849922),(509,125909115519128),(518,16617114724944771795730637837180223498),(520,12027664488512367419398),(521,12027736546106405347334),(523,72846193301955953479401607),(526,968389382431228038),(527,7896143326083057836171),(530,15200585535083281694728),(531,619041959141658907628417859738),(533,8597146622480107257990),(534,109412682498185),(536,1049453623887872168),(540,1049431082355728518),(543,12175256455500821782538),(544,12175328513094859710474),(545,1139543212648366288),(556,981897982156300426),(557,1053955576194228362),(558,1053962173263995018),(559,1053962173398212746),(576,455589439917763151975300726815),(577,12322906976431257542726),(596,8412728722440572125337),(599,113813011087535),(600,132506990534857),(608,8892357587952331268290),(613,139104395731128),(619,12470512451469814947858),(622,68916704768357243050016915),(629,981902380739747986),(630,1089988771796639890),(631,1089990970819895442),(632,1089990970954113170),(640,1103511116020621519),(644,1134992872366907451),(657,1026938926232256665),(662,3579082717203525926944),(670,125358017364121),(701,8412728729038447247554),(706,8412710713539151020189),(714,963883579619328047),(715,9335079443521531822237),(719,1135030266232520860),(720,1585329197751205905),(721,9298172442926029996188),(729,309519165923789313518227161105),(736,932347939015483531),(737,1589832797848731696),(738,1982691),(739,125903880405126),(740,619038936716429399463579328666),(756,1585329197751590944),(760,131957033337000),(773,130305752514731),(779,1071986469458493610),(788,2271899778577775211286597128749090),(789,13429788191944845393964),(790,2515296122368525333366585419956258),(793,139104530219189),(796,106114818842790),(801,1135039063399415980),(802,1080994218401956012),(803,1135037413930541228),(804,623997346519066714172260974762),(813,1126033512672960563),(821,16980517057),(822,130307833077937),(850,1675403390463148084),(855,8412728721340187779217),(859,138554908754100),(863,224308023312470),(886,264946977058585753522872246294),(895,14351864145614343323654),(896,1071974372951539846),(897,14499438098204019736582),(898,14647012050793696149510),(899,14315123789751604543522),(900,14942159955973048975366),(901,15089733908562725388294),(902,15089887040847405711394),(903,3023169),(904,3514655),(905,3547451),(906,309519165923766794971811274812),(908,3318025),(909,619042866094309558079771230346),(911,3449113),(912,3547417),(915,3416349),(916,3547421),(917,3383583),(921,102815075917963),(922,3547423),(923,14499591230488700059682),(924,14647165183078376472610),(925,14794739135668052885538),(926,1126033512673509523),(927,3219811),(928,842261101920067731),(929,3219763),(932,1445681871819456550),(935,3481903),(937,3547439),(938,262473514573395310948597170186),(940,14647165200672710262850),(942,13355929156955920621615),(943,526983834202693650),(945,3383611),(946,3416379),(950,11695686131284848214050),(951,80273610948675),(957,3547457),(958,3318091),(959,2028448957264014187361744988487686),(960,14942313105852063088706),(961,80273610948709),(962,711649014735487006),(963,15052993570294320398402),(965,80273610948710),(966,3187019),(967,1089951383434608754),(969,34156139369251542462447686),(971,3481935),(972,282280555275775397087943393298),(975,3383639),(976,3449175),(978,2842945),(979,2842911),(981,3514715),(983,1139548160987381938),(984,1080944184179867760),(988,75566276427615165891543194),(989,986403780672577675),(991,702641815480746012),(993,3383655),(994,29319845686888028321480733),(995,626473225306158197038409457805),(996,2974017),(997,3416427),(998,3481963),(1003,8153897765481631580192),(1004,1053922586415644778),(1006,75566645434563581109944459),(1007,1139543212648267957),(1008,32644945066126123295170586),(1013,1917155),(1014,16040878255),(1015,1058466873409683663),(1016,26296350451642499535708185),(1017,2842959),(1019,209463475404880),(1020,11585118278274758623261),(1024,3383659),(1028,16980533486),(1029,9335147001365508317378),(1047,684627416971264024),(1048,1071987017402409165),(1064,1418702609883955260),(1065,619043469044415206315850285190),(1081,95668787273865),(1082,8892357580805304344770),(1098,71032804631083553853604034),(1100,837749804301860922),(1102,864771402066083904),(1104,1026919683100868776),(1105,1071971074416681099),(1107,927821796849270862),(1109,963869287847886934),(1111,981864992377716826),(1113,1008886590141939808),(1114,11806208973589243494429),(1115,76473524271219989225734338),(1117,8892402621749313249456),(1119,1053937981860438171),(1121,14161395859),(1123,73451062139201084349169802),(1125,1135006073687965820),(1126,125359158288584),(1127,15975290227836303171606),(1129,1139516821147631786),(1130,87971601793171),(1132,1562782060006162458),(1133,16309403867),(1134,130873008645351149733797930),(1135,289712427268365146958739079202),(1136,869298094524833937),(1137,1094503916765667467),(1175,75566497644411818020651146),(1176,109411771653769707727052827),(1230,16980492475),(1241,8264925050529462878257),(1242,8855301942176215605295),(1243,12322934001327489499206),(1244,125358554357963),(1245,130855776895177),(1246,79171682689055),(1247,2629919),(1248,76473782557161118972428500),(1249,10551947470165694996502),(1250,1071985917823656081),(1251,1950155949793017888),(1252,1292568830941724704),(1253,8264979067335235330075),(1254,3383599),(1255,1585320400517603359),(1256,981886980193509403),(1257,1589788262728417302),(1258,1080943082252017745),(1259,8855148803293056737310),(1260,801736402391974022),(1261,86871083106351),(1262,34156139261156903793066016),(1263,10066796595),(1264,1071974922707353735),(1265,8781677116362912743618),(1266,1071970524526633158),(1267,9335079443522806939842),(1268,8412670175645416308881),(1269,129205167055014),(1270,11806425149669892284448),(1271,8855419025868775497821),(1272,8855139778499468304443),(1273,10738720915),(1274,12348448791),(1275,87971601784967),(1276,123159665287320),(1277,8965991420966902775942),(1278,123705729663121),(1279,1026942225505460374),(1280,14429708442),(1281,1135039612953682121),(1282,1130536013192077488),(1283,109962371203209),(1284,109413085282471),(1285,1085498363825463466),(1286,132506923163821),(1287,1139548161054187691),(1288,1445688469694529562),(1289,123708011438233),(1290,209463475404832),(1292,3121505),(1293,118208238706841),(1295,963850593868234838),(1296,3514721),(1297,2892097),(1298,1445708812874547232),(1299,116009685147786),(1300,1085473625417785504),(1301,29319845686869884500394006),(1302,3121473),(1303,3383643),(1304,2892123),(1305,2842939),(1306,2580767),(1307,3121499),(1308,1134987379708313724),(1309,76169447916704787734986908),(1310,9335079445721964413122),(1311,9224362949183213772954),(1312,1139531116141191322),(1313,9335178527110843547804),(1314,878304192523108507),(1315,64080595611984007657504902),(1316,623994626214566603730171035842),(1317,137453719216323),(1318,1414228693312036890),(1319,139105000005852),(1320,837755299443515453),(1321,1071953480082890891),(1322,869298093920985248),(1323,76472970792326687528386754),(1324,2892119),(1325,3416445),(1326,12349259815),(1327,14315123807345938333762),(1328,139105000005820),(1329,9224241334399545000109),(1330,1126033512875180210),(1331,137455262802098),(1332,1139514072368496794),(1333,120409073901718),(1334,968356393055764614),(1335,102815008735371),(1336,14430003350),(1337,16778911919),(1338,14429716639),(1339,1085473625686343855),(1340,139104530219186),(1341,16980492507),(1342,986406526632845459),(1343,3383631),(1344,2892111),(1345,3416411),(1346,1085473625686253728),(1347,8929061886975671803965),(1348,117661167575174),(1349,9335137998015148163266),(1350,137455262802130),(1351,1071959527463968907),(1352,95668787273862),(1353,1130538209128112274),(1354,130854837149865),(1355,16242098279),(1356,837756402579324955),(1357,75566497671438364057157806),(1358,1876152),(1359,102816686530707),(1361,8855509135251094421648),(1362,3481969),(1363,1135030266030686301),(1364,9224444022772263788717),(1365,1135039063399211180),(1366,1080987070167130256),(1367,94905289007684416478355482),(1368,11806208971939372072977),(1369,34156139382775536758947882),(1370,1071974922774503559),(1371,968361341596418201),(1372,720663362091008147),(1373,11584965138294637936671),(1374,1135037413930401964),(1375,1126002723596443802),(1376,1071959527463968941),(1377,1445688469694595098),(1378,19647258443769736931311642),(1379,869295895300432032),(1380,309519165923789313519569469472),(1381,37783101309053563100954672),(1382,1071971074416238727),(1383,1711502556964683836),(1384,8781704123664878059658),(1385,623980117333645621126086623388),(1386,5111763965556690314089785361506460),(1387,76171218835662161023672476),(1388,9298289550262921715913),(1389,118210050646163),(1390,309519165923766777377276010522),(1391,1715904447336824858),(1392,9224444022773874122891),(1393,1071985918628978886),(1394,1008885487811026975),(1395,1008893187614048303),(1396,130854568714413),(1397,1071985916481233065),(1398,109411771653779054783848495),(1399,623980117333645621125616820380),(1400,1950091627960090666),(1401,137453651910810),(1402,106390084321065885076029457),(1403,1080959577744744497),(1404,1080943079768596527),(1405,14020088508102268911676),(1406,68917073721256414755258518),(1407,16779190507),(1408,1094495120404332698),(1409,13577366650333239574576),(1410,101716503879814),(1411,7084252354570109820987),(1412,118211594215559),(1413,8412710711340798935190),(1414,125359158337730),(1415,114363102478511),(1416,936862535503896711),(1417,1071953480082743435),(1418,68916852346815081822617794),(1419,120407194779795),(1420,8855301946026721869968),(1421,927847080649941009),(1422,134703866200201),(1423,1026944424528675010),(1424,113811198918822),(1425,7084401006900703273116),(1426,16779190479),(1427,968389382498336903),(1429,125359426732226),(1430,1130523917154508950),(1431,7084387452663326171179),(1432,1026942225236975816),(1434,97868213043334),(1435,106115020226720),(1436,515043509754858294182025461899),(1437,1071977121797759181),(1438,120407261962379),(1439,133603213492374),(1440,1094503914617913483),(1441,133603213525146),(1442,8818412964777196601498),(1443,106115221528736),(1444,106114684625056),(1445,623994626214566603730305278146),(1446,1589803657770450970),(1447,8043744272225300602907),(1448,123705729695889),(1449,9039899997201130422428),(1450,3023201),(1451,1126033512673812693),(1452,7895927126909778968662),(1453,1013412731167121555),(1455,118211594494102),(1456,995408229403074696),(1457,1071962825931497515),(1458,157786428899360),(1459,3579082699059637731350),(1460,41543304036095033102500127950982340630),(1461,9224241335499257790494),(1462,1126020317460406426),(1463,10551929440923711389721),(1464,133605831098555),(1465,101167217688723),(1466,27808651491856696322809878),(1467,1292566082363932698),(1468,10738720795),(1469,1139544860909068461),(1470,75566497793053148128592076),(1471,11806479192865420607517),(1472,9224358428539813773471),(1473,16175194158),(1474,13356005721448725102666),(1475,869298094524833945),(1476,1026944423790395545),(1477,104576695564619044209549341),(1478,623994626362167588914137374928),(1479,72846562326912168325677229),(1480,1126034609567867050),(1481,3579028655864109285398),(1482,10551803340134145040406),(1483,16309403835),(1484,5756068777307792465944),(1485,1139544862452711644),(1486,12765709902292852490266),(1487,113811198918825),(1488,14020354227077420752956),(1489,190771777732640),(1490,3579082731498653351962),(1491,76473782534648069174714573),(1492,87421443293329),(1493,1126034063570518203),(1494,13577312604388663763017),(1495,102815075917981),(1496,120409476554909),(1497,120407194837137),(1498,9335178535360200933549),(1499,716157013416132753),(1500,3579028681705518579744),(1501,13577312604388730871887),(1502,129207314849999),(1503,97318457368710),(1504,131957033336999),(1505,4612208489316651335712),(1506,228704928890912),(1507,4612122903329129103389),(1508,11342651527),(1509,16309403883),(1510,16309379279),(1511,16779141327),(1512,309517654212968340240143351840),(1513,7895895597313065795670),(1514,11585037196439035723823),(1515,13577312604388260962352),(1516,10738720921),(1517,619041959399944847107890200714),(1518,12348989545),(1519,1085498367919128657),(1520,12765867562364738166858),(1521,626473226745148367570164220060),(1522,106113543618705),(1523,101167150760104),(1524,1139544312495145137),(1525,2974049),(1526,137455262646453),(1527,13356171399),(1528,116010826219667),(1529,137455262777525),(1531,101167016558760),(1532,1562802403186180128),(1533,129206576603275),(1534,139104530301148),(1535,1026944424126046402),(1536,12765561280205473407007),(1537,9224430503728185491661),(1538,968389380954833031),(1539,16309428459),(1540,10671538203),(1541,8929061902373264679081),(1543,1585320400517603353),(1544,8458383848191200402402401539301402),(1545,626471413319579506172942155970),(1546,1126033510123397274),(1547,932357836364963985),(1548,1126033512673747122),(1549,122408351372412926619615298),(1550,76473782561672416254984396),(1551,5132053817914142915542930924675276),(1552,4612172457219889520669),(1553,87971601817739),(1554,124805241299082),(1555,869289846577012881),(1556,14631461015),(1557,75566866831521262576779476),(1558,1126033504149856307),(1559,282280554205720108030715330578),(1561,76473782548160516921622733),(1562,8458383848191200402402953375744026),(1563,1126034063569346611),(1564,981886983818403975),(1565,133603012108435),(1566,1139540462862344379),(1567,6494033124652764766344),(1568,202866405539872),(1569,101167016583337),(1570,106113609998385),(1571,9335178535356912246957),(1572,1135040162575089844),(1573,8892393620597372199057),(1574,9261229409685554659462),(1575,8781614063769106317451),(1576,19647258430245742634549270),(1577,76171182131347190535807180),(1578,10738720903),(1579,72542670448848202592682128),(1580,1445724207648178236),(1581,111225787599529900205940815),(1582,1288114707726852118),(1583,5132068672287698587442025701376194),(1584,8377254202826782809875593961103402),(1585,235851754373152),(1586,34155991687204313848217632),(1587,14020088509201847386163),(1588,12765709898993713274909),(1589,626473226450018471840713294012),(1590,106115489833113),(1591,106115489857585),(1592,544757697290793403921059741836),(1593,75566645439072129009819853),(1594,3579082717203525926941),(1595,12765628834750780817487),(1596,11806353092076122865689),(1597,14020088509751939129436),(1598,1558361475721682970),(1599,15973834939),(1600,1126030213669077197),(1601,1085498367919333552),(1603,869298093987963025),(1604,1085473625417711761),(1605,1085473625417687185),(1606,176478126571552),(1607,8966104026352293486731),(1608,6368958896100940945220405467365416),(1609,1139516821147566234),(1610,3579082717203458818077),(1611,4169450606599229530144),(1612,9224218816400468451467),(1613,1058449279075721355),(1615,101165741334675),(1616,8892357587952868016288),(1618,133603213639846),(1619,1126033512673747154),(1620,1089984369185931311),(1621,12953551024),(1622,87421711761553),(1623,37782916796570231252451357),(1624,9335178535360469369037),(1625,1089973375546343570),(1626,596759038434490538032060825773),(1627,125358755643586),(1628,106114684551321),(1629,11806479192865622130720),(1630,1094495670428213395),(1631,11806479192865622065184),(1632,16980443317),(1633,102815478497427),(1634,134706416558269),(1635,10671538209),(1637,1085495067303846033),(1638,9335178535360469106861),(1639,37782510941170765541015584),(1640,16980517099),(1641,29319845736435871566487583),(1642,76473524235172498428592285),(1643,1126033512673460374),(1644,869297544769175725),(1645,1094477526137684136),(1646,4612208489314503598097),(1648,41875570517270426164011448898225045676),(1649,1085495614979235974),(1650,9335178535360066453677),(1651,15772377295),(1652,129207314809039),(1653,9224218816399394660499),(1654,619038936494991912686215995546),(1655,1139544862318485724),(1656,554655475059841308543908249744),(1657,123616834470152191827386402),(1658,13577312604388663779376),(1659,1126033512673763541),(1660,1094477525466398854),(1661,111230178284951948858630252),(1662,12953551008),(1663,133055538421906),(1664,8744783628215627874498),(1665,111611974123661),(1666,12765561280206010277917),(1667,133055739748507),(1668,118208171556999),(1669,9224218816400803971211),(1670,563003284097728541),(1671,9224430485583491883162),(1672,873792346357121158),(1673,309514329630138468605683433504),(1674,14020088505352482938909),(1675,94909458282657221672656922),(1676,8781677118012179792007),(1677,9224430485583491711115),(1678,11843372707404541722672),(1679,123615100291544634567647238),(1680,114859759342597481028821024),(1681,37781330205425513064038426),(1682,11806208973589042167833),(1683,1126002723327918234),(1684,3579078222947868188698),(1685,137455262777557),(1686,9335178530961013301405),(1687,132502896590993),(1688,309514329630138468605683425297),(1689,87421510426771),(1690,119861130453138),(1691,9335178535359059763379),(1692,34458075581661781965504552),(1693,1126020867820175507),(1694,1139540462862303419),(1695,1085498363825406097),(1696,1085496716772638891),(1697,123705729720474),(1698,123707608785053),(1699,71939720325195463474405514),(1700,3579082731498653696032),(1701,71032730812578761746538634),(1702,1013430876330262673),(1703,869295895300276381),(1704,7674741838960152158348),(1705,133605830910133),(1706,869295894964723857),(1707,9224218816400804126867),(1708,8892402629995650326701),(1709,226505905635360),(1710,94905289007702009469853725),(1711,968388282987135111),(1712,76472970792326687394119834),(1713,1094498968963530930),(1714,15973703867),(1715,1071987015254663341),(1716,1071974922707353801),(1717,8892357580805304238225),(1718,19647258443765338347929626),(1719,9224214303454790893719),(1720,873796744135131270),(1721,8781704123664878059675),(1722,8080642291464433459334),(1723,1094498968963571890),(1724,1094498968963571893),(1725,3367548648892260790728930442054176270729756678),(1726,309519165923712737481087778833),(1727,132502963740842),(1728,8781523973630522900614),(1729,13893132463),(1730,1094497868645744736),(1731,11806208973588706598929),(1732,968391031765778567),(1733,1135039063399309484),(1734,968361891486474387),(1735,7932816107608877383704),(1736,8929061896873693036678),(1737,9261233907786281304210),(1738,309519165923789295375412863002),(1739,127555698335923),(1740,6862837375892594237487),(1741,596759038434490530334271447185),(1742,15772278971),(1743,72544330835984662687989904),(1744,16980467919),(1745,1008885487811289135),(1746,67706967066798643294625839),(1747,8855139785649448001595),(1748,1067464173972308107),(1749,1085497266528526512),(1750,8670987648569556943002),(1751,1135039063399170237),(1752,96718677547955175890878481),(1753,1139531115805270173),(1754,87421308977238),(1755,5071201630088516470234298402881675),(1756,87421510303830),(1757,873799493921005706),(1758,1089992620221554834),(1759,1126034063570583730),(1760,623980117333645620026440671388),(1761,1053963823470960778),(1763,14362927238),(1764,1008905284121591904),(1765,9224444022773874532522),(1766,837756401773830202),(1767,711647911263723536),(1768,86871082917935),(1769,927828394321231919),(1770,113260302041135),(1771,1008893184392683567),(1772,8264843975289668640829),(1773,1008911880251637793),(1774,10603913246),(1775,14362591262),(1776,7600896314770914394139),(1777,8855274911783164182555),(1778,1585335794820972573),(1779,113261375897744),(1780,864777995175854127),(1781,927847086958313519),(1782,8929021365024385925136),(1783,8929251051358054056050),(1784,8412584591307564245127),(1785,564559297937638673671957897362),(1786,70729134154481968390389898),(1787,837768498281513018),(1788,986391134678106271),(1789,71939498793112749145948328),(1790,9224218816400468467851),(1791,71939498833647344882671784),(1792,1013423729169260689),(1793,810742502202261534),(1794,864790096045736000),(1795,132502896615594),(1796,97868280176775),(1797,129205167063215),(1798,1085464278964977830),(1799,76171219038350535755694252),(1800,132502963740838),(1801,7084391984856363483200),(1802,9224443996382172651674),(1803,1126002723596443818),(1804,995415378779332754),(1805,91270203826323),(1806,8781487944835316105354),(1807,990912328102273178),(1808,1080977166776803345),(1809,8633787863964255625246),(1810,619041959436878880848242917580),(1811,9003105614084372316335),(1812,113811266068650),(1813,101716973633686),(1814,927843787483856943),(1815,1126033512673722553),(1816,118209446797447),(1817,69292378575947752997978706248991203359),(1818,8966086007002491936902),(1819,8929206034602898112647),(1820,75566497788544600430035082),(1821,968361340858089606),(1822,1026940575969542290),(1823,1053948428093325418),(1824,37222846487516248348453008865515143308),(1825,4624931667823237017415489095368844),(1826,16175194339),(1827,139104530301116),(1828,76473782561672416254722220),(1829,7195099482442733838508),(1830,8412728724089973784721),(1831,8892141388779454971934),(1832,10604142622),(1833,134156526223527),(1834,76171255940842580673462439),(1835,8265100726655300206736),(1836,12987016787981905813536),(1837,16443531443),(1838,1139516821147680944),(1839,7490215850328657715346),(1840,139104060137653),(1841,133051511005214),(1842,16241639454),(1843,117658348216350),(1844,8043492043707663343646),(1845,12765628834750780792858),(1846,139104328523944),(1848,129204428857483),(1849,8043492053604476100638),(1850,6511279955996864819152294406127648),(1851,8043694749126906568850),(1852,76473561164692741804105885),(1853,9298244511517398925481),(1854,12953469094),(1855,1076488417939357864),(1856,106114617516192),(1857,134704335896755),(1858,9298212923638247186507),(1859,675620217716523094),(1860,1139516820946280621),(1861,1089973376754548902),(1862,96768768655403),(1863,16980467887),(1864,15828256725347812728861),(1865,15100797081),(1866,7121294485151041167390),(1867,8818512056613516525702),(1868,8892199937224012447774),(1869,9261355500028216901798),(1870,130857521504425),(1871,968376734893260886),(1872,8781704141259211874442),(1873,1080994218401956011),(1875,619028659481759488027248484486),(1876,1053963822531436699),(1877,8929061897423448850567),(1878,837756402579759239),(1879,12482961466),(1880,91819959640199),(1882,8043618173089700036743),(1883,619041959399953863654403227802),(1884,235851754471456),(1885,1932112966128500765),(1886,139101174407344),(1887,106115490029744),(1888,37782916841612276182507549),(1889,8781677098768646135980),(1890,601696894136758918143689146432),(1891,101167217762451),(1892,103916198338710),(1893,619041959399958371103059591372),(1895,9039994569494434668694),(1896,968387179649744979),(1897,73146875086226835918618791),(1898,132507124932784),(1899,15385147569556775731260),(1900,13023964328121953124412),(1901,87971601817747),(1902,589330188904032766927523889286),(1903,8781614063216934084742),(1904,68915413320611904489668742),(1906,134156526223510),(1907,7084265882967285121088),(1908,7084252339176946802713),(1909,7121168378859754864656),(1910,8412728721890547925152),(1911,101165808476307),(1912,8929061902373264695465),(1913,869295895300268189),(1914,7158165454200946024605),(1915,7158165459148681134218),(1916,8781523973631395422346),(1917,127556033904821),(1918,8265069165717538734161),(1919,127555698335894),(1920,58337459954917691727519774),(1921,16376070249),(1923,1071985918628978889),(1924,589328374629706489465985630342),(1925,8781677105915740168367),(1926,8412584591307564245094),(1927,1071985918293434507),(1928,8781582525375427371146),(1929,37783101309056309732311057),(1930,878289348310679638),(1931,12765628834200420999194),(1932,13355924648408021327914),(1933,9298023757610624966720),(1934,132503701938349),(1935,72845492303137862524829848),(1936,589328374592853540312551121063),(1937,132504104689837),(1938,118209849475225),(1939,133603280773290),(1940,684626314707345437),(1941,9335178533709792379053),(1942,8412728729038178762909),(1943,1094477526137708718),(1944,6936818046561747853482),(1945,124806650757288),(1946,1026923531391565992),(1947,564559297457987292910505246854),(1948,8412526040113757872262),(1949,869297544769167533),(1950,106115489980585),(1951,5071149631770203907549063053279387),(1952,1071971074416369799),(1953,9224471048769685381335),(1954,309519165923789313519502458912),(1955,309519165923789306371401580573),(1956,1012654900665982928595003260938),(1957,75566276283478535056892058),(1958,842272647530389643),(1959,9224462037722743783594),(1960,8412584595155989176465),(1961,133603213639815),(1962,8412557571908487667847),(1963,1139544861982556347),(1964,7342515793650544427142),(1965,8781713157805590405290),(1966,130853696299143),(1967,1013396787711590534),(1968,9298249016762938327209),(1969,846779546632274067),(1970,1657454962584387632),(1971,9224430507025579237546),(1972,5829819707764255350814),(1973,130853696299177),(1974,118209849475219),(1975,7121285486749288890539),(1976,118209849376903),(1977,102816350978078),(1978,15235227820),(1979,1139513522210095258),(1980,1094495120404078731),(1981,716155913770188824),(1982,810742502202212376),(1983,1053941280395296874),(1984,68915929865476964667949194),(1985,927840490828922958),(1986,711654509138894875),(1987,80273610948723),(1988,133050705985670),(1989,101167217819795),(1990,14630674522),(1991,7158165460797076095110),(1992,5387097863744825974831),(1993,981870484633411611),(1994,68916372587334733495664687),(1995,6862891406993494630427),(1996,8633778846316015902747),(1997,139104530268344),(1998,1008885483583037465),(1999,8265123242997524987979),(2000,564555065922452710034360025104),(2001,837748700830187567),(2002,15704416362),(2003,16242262122),(2004,98967590600806),(2005,1139516820946329760),(2006,837756401773658159),(2007,1053929183887835183),(2008,747786511718636819923165634598),(2009,75566829870475272254603414),(2010,869298093987979409),(2011,1008919572671488031),(2012,1094503914685292717),(2013,1008919575893114927),(2014,11806425149670160719904),(2015,109412398870107956040917039),(2016,711652310853885985),(2018,1126034063570387131),(2019,1076485117055426698),(2020,869298093786661009),(2021,27808651491857247890653210),(2022,963857191340261423),(2023,963865988373282902),(2024,15975317252734481530905),(2025,101166211080327),(2026,64683435023644910116978774),(2027,87971601662038),(2028,109416568118032774990749770),(2030,123315045737123898500644930),(2034,1071977121797759115),(2035,117570471193471488694116358),(2039,16779141295),(2040,75566756128543770051977386),(2041,963817603619627039),(2044,720663362091032723),(2045,75566829861467523177136274),(2046,63145348290970494991996903881989120026),(2047,7896075762190894997590),(2048,16779190447),(2050,106115020087453),(2051,1067482319001608397),(2053,37782510797047329315872797),(2054,309514329630138465305336471574),(2055,1085473625216540847),(2058,106696485023899856126042138),(2059,16108036264),(2060,12765583798204147130397),(2062,11584825526706189361181),(2064,29319808793399880902377501),(2065,139104530170044),(2066,1418687215042822173),(2067,9335016377732847435862),(2068,963883575726694431),(2070,72846562308902718558191792),(2072,963849490866233375),(2073,64684652517721934894719004),(2074,1026944424931451074),(2075,106115490029728),(2076,14020088509750865256508),(2077,1026944424931246237),(2078,8412728721889943617693),(2081,14942159963120948469778),(2082,1085497268340654256),(2084,1085491220019667089),(2085,41543202663665025700566356593236000907),(2087,87421711761561),(2091,104576031414278396255363103),(2094,176478126473248),(2095,1445717609303105568),(2096,9224444022772263690413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62e2c784c12079 0x3fcc4408e930149 0x3f5a052c0a71216 0x20f40d6885f1846) (w 0x3fcc4408195014a 0x19ca052c0a71216 0x9f402a40a799c2 0x33c0688467007a)) (q (w 0x2e540b483650dd2 0x1cd4394871314b6 0x4641c587bd0f6a 0x3ffc7e488aa807b) (w 0x156052833f068a 0xf5c1ed82db1ffd 0x2fda02ac0a500aa 0x3f22068c34905a2))) (q (q (w 0xcfc1a288ab204e 0xb6c81341db814a 0x2940ed83d707b6 0x119e038889283b7) (w 0x326225dc2511e69 0xb1456044c184ba 0xdec14083be8987 0x1fc4ac44f386ee)) (q (w 0x14ce0668c5c89ef 0x274a2a1c2a70105 0x15e65d285ad0a22 0x26ba1c9c76d0725) (w 0x1aec4d1458f894e 0xb1415245938d7a 0x16fe03f89528b57 0x21b2302c07f0105)))) (q (q (q (w 0x1fc42746158d76 0x1d5e03888248cc7 0x20123b5c0711051 0x126c412476d80e2) (w 0x26b23f3ce21102a 0x1cc41348a98d76 0x257e08d8b6691af 0x49a4b4c07312ad)) (q (w 0x1fc4ab49d380f6 0x287621a853e942f 0x19da550c6c90a0a 0x2b0625c85ed05be) (w 0x203a594c01304d1 0xcec1004b1b9636 0x2d7603f883a9667 0x224a5b3c07f1121))) (q (q (w 0xb2c7b54bf580fe 0x8540088f80981b 0x321603888269863 0x32662ea85d31ead) (w 0x21e464ec071101d 0x332608d85789947 0x228266fc70f0cb9 0x257a16fc2d905be)) (q (w 0x2a344cc495f8ad2 0x4c00b8f8899c3 0x37be4cc8dee9b8b 0x2f5a646c5611919) (w 0x115c30c4bd7856e 0x39be03f8e029c43 0x261c749c6b91301 0x2f5c5aa8e589d4b))))) (q (q (q (q (w 0x39645aa8bba9d67 0x126c2e18e589d9b 0x3b8e21e8b9c8b87 0x3c1641485671031) (w 0x26ba739ce731125 0x27b27c0c86b0722 0x20627e1ce591446 0x4b42bc4fdb80e2)) (q (w 0x3f8624e8d309fbf 0x23bc7f1c07f10ed 0x3fae038880c9fd3 0x15e609685690af1) (w 0x21527f6c07f11dd 0x3f8c0414cc99992 0x20647828fde9fc7 0x3fde35e88209feb))) (q (q (w 0x2542801c6bd12e5 0x404603f90098d7a 0x2172795c3b31e55 0x2602809c9490246) (w 0x1cc40d501b8d7a 0xa5e14b8364a03f 0x40ae3bc87690792 0x3fea817cff7102d)) (q (w 0x3cd45fb503f83fa 0x1c0048156a083 0xf1c4f68f80a08f 0x4479a8f76a09b) (w 0x54c0a888a69eef 0x2c00a8fa0a0a3 0xfcc2d2855c9f43 0x15761f583f507d2)))) (q (q (q (w 0x57e003800902bd 0x3f7a829c37d0525 0x7ec7c750558ace 0x41661d18fb89f1f) (w 0x22a82dd01b12b9 0x1c8c099506380ae 0x10f443441338e0a 0x6d40de88048e47)) (q (w 0x2a5c2c98962a0cb 0x41a606c8784a0cf 0x41ae1d0839d1c05 0x41b64a9862112a9) (w 0x2564837c0751051 0x41ce03a8804a0e3 0x4400580150f7d 0x185630a885ea0eb))) (q (q (w 0x2eda83bc2fd20cd 0x162c37b4bb7826e 0x2c00a87b0a0f3 0x6d442e507b8022) (w 0x418e0199062a0fb 0x25d2439c23510e5 0x22283fc9ab0ace 0x4206086853d00b6)) (q (w 0x419c841c6a71ca5 0x421e2488488a10b 0x242a844c6ab0d91 0x215a845c9150d7a) (w 0x93455d508d833a 0x423e2b488569577 0x30c2848c28f0ce5 0x425611e909384fe)))))) (q (q (q (q (q (w 0x220a84bc07f1115 0x547fd509980fe 0x1d4410509b9142 0x426684c8948a13b) (w 0x427e1d683a91e65 0x42860ce81a71009 0x428e10783a91c91 0x3fea7b4cf69111d)) (q (w 0xc7c34d50a59142 0x3f8e7f188eea14f 0x42a647f824d134d 0x2bc63de824d15e1) (w 0x42ae105820f05c9 0x4468508111100d 0x2e526cccd9911fd 0x407c44250a1833a))) (q (q (w 0x42be1898bf6a15b 0xae440681191009 0x115c1014de39bc6 0x119c41450b187d2) (w 0x42ce255867488cf 0x223a85ac3971f91 0x3f7c66447578eae 0x42de08483329993)) (q (w 0x42e642481bb1231 0x42ee0d481a31069 0x42f60d481bb1059 0x321285fc6bd1229) (w 0x1c440150c18d76 0x5479990a4a187 0x4400588aea14b 0xb547be50c5802a)))) (q (q (q (w 0x431e0d381a31006 0x23ec433857912e5 0x68c0ce882a8af3 0x20b40d7884ea193) (w 0x265483d50cba192 0x254435c8956a0f7 0x1f9a867c07f219b 0x25c486250d183b2)) (q (w 0x434e0ec8dd4a18b 0xb547da50d587ae 0x23c45a78362a1af 0x20f40dc8816969f) (w 0x3e8640f8fa0a1b3 0x3ca441581b91009 0x20ec6f08b6e9e53 0x21742ba8958a1b7))) (q (q (w 0x1c45b78802a1bb 0x43867f5812d21bf 0x438e2d6807f21b9 0x21744ac88a50079) (w 0xb8483d50e580fe 0x43742d650e785aa 0x1576522855ca1d3 0x2d22875cf1f0ce9)) (q (w 0xf6a876c2db03b2 0x375416d90ef83b2 0x8f46528c48a1e3 0x43ce1a2820b0462) (w 0x252287ac30f0665 0xb407e50f780fe 0x69c0dc882ca1f3 0x201c0d18802a1f7))))) (q (q (q (q (w 0xd1451450fda1f6 0x400e801895a9453 0x25ac87fc6bd1349 0xef41898dc0a203) (w 0x21240d7886aa207 0x441e0b78e8aa20b 0x44264ac906d0dd1 0x5dc0be850d0191)) (q (w 0x2d1c1d38f828a1b 0x2282885c1d907ae 0x44367228bf717e6 0x1f9c83d81d91a9d) (w 0x1bf4886888f21c6 0x443e2d88295153a 0xb5c43383ab1955 0x223c86890e2a223))) (q (q (w 0x1b548878b472222 0x16c435e89510936 0x1f9a868c50f20ce 0x4342871c2d505ae) (w 0x434c1ec50d18aea 0x43a47c190e30756 0x438c1d58c86a1a7 0x12743318e6f1b9e)) (q (w 0x16c4868833f21a6 0x442c6ea46638aea 0x321e07c887f21b6 0x1fc4278e9521a9) (w 0xd243de8735190e 0x419a331c5750cc6 0x22826e7cb250daa 0xb544ea4e6f953a)))) (q (q (q (w 0xbdc73783ab07aa 0xe9c6f750d197ee 0x43040ec83d70756 0x1aec14a90d11122) (w 0x1af46e788670d7a 0x434633185750a1e 0x172c4c7875d11ed 0x1e2439f83ef03ea)) (q (w 0x84420184210826 0x2fdc1ef82f71cde 0x111426784df0a26 0x292c2ad855908a2) (w 0x1aec23f82950daa 0x7d47df43ef8d7a 0x347c67387c11352 0x240449f88c5135a))) (q (q (w 0x1ec6e783ef03eb 0x143c0698b6f022a 0x1af444586bd0d76 0x1ecc39a879f1002) (w 0x158486885b10f7a 0xd2433185730ae2 0xcfc6138e0287df 0x43ec0d188071e02)) (q (w 0xfbc209c1952196 0xb5461f43ef81f2 0x7640808f830056 0x321c6ea8337067e) (w 0x3e4069807f21b6 0x1ef439087351bba 0x2d1a015c3ef0b5a 0xbdc450810183b2))))))) (q (q (q (q (q (q (w 0x2a745fb8a991042 0x1aec35e8dcf03ea 0x1ec1a4850f052a 0x1ef439a8b6f00e2) (w 0xfbc2d687b31002 0x3e42098ddd0056 0x3f7c7f6402ba1fe 0x7d687b81a30ace)) (q (w 0x322c3de873521c1 0x400c2b38cc90b5a 0x43121f7c3490a1e 0x400a209c3ab074e) (w 0x104c67e44218ace 0x42847fa886103b2 0x1cd403888fb1fbe 0x143c21085ad0f7a))) (q (q (w 0x68c01586bd01a6 0x3752015c6bd134a 0x104e1ea83bd1916 0x108616d90ed15a5) (w 0xd14104820b1baa 0x19346738e7a8cc7 0xae4789473f85ba 0x2684410899f0ebb)) (q (w 0x108467386bd0346 0x1cfc1a282090416 0x1b8401586630dc2 0x41fc3ae89768cc7) (w 0x1cfe37085671e0a 0x1ef439a90e11fb5 0x43045e6873f0b5a 0xfbc21081a301f2)))) (q (q (q (w 0x8241a2866303ea 0x3e4370802b0416 0xebc47041f58346 0x10864508a7887df) (w 0x408c5bd83a9213e 0x1a9c55086638d4e 0x169c833898d0692 0x1f0635e850f01f2)) (q (w 0xd246ea83ef0af1 0xac3e086bd0346 0x3e6c21a8e7e91c3 0x1852569c809131f) (w 0x25e4860895f07de 0x143c0d1834915a6 0x1f0447086bb01a6 0x17bc29f402b8056))) (q (q (w 0x1fac2f7cf9b1a56 0x18563678ce720ce 0x2f3472483af0af1 0x185435e86cb0d4e) (w 0x404483386cb164a 0xac104834521fe 0x68c07c85a703ea 0xd2466d402b8a1e)) (q (w 0x143c14a906703eb 0x183c46345798056 0x230c056830116e2 0x2e5c19780f7001e) (w 0x419c180c2fd1ea6 0xa540158579068a 0x34aa015c50f01f2 0x10d4811853f213e))))) (q (q (q (q (w 0x1b2c3538f9b1542 0xa2c83c81e68af3 0x18561eb83d505aa 0x3da3e0c3971f71) (w 0xcbc350822309d2 0x17ba463c3450c72 0xeac42f45ef8d96 0x23c416b900b07aa)) (q (w 0x332a470c8ab12d6 0x14ac67b84030d82 0x15740f38ad38baa 0xb5c5a383d50756) (w 0x23847a185d51142 0x169c5fb82ed05ee 0xd2436a8aff0fd6 0x1a5c550855496f7))) (q (q (w 0x183636a860d0d1e 0x1244046852b006d 0x16420e80cd1456 0x79c0aa8ead05aa) (w 0x155408a856102da 0x3012347c5a70abe 0xfa422b820501ea 0x2a344508b470d1e)) (q (w 0xbdc17f902909c6 0x68c01586d517ee 0x1072347c29501f2 0x1a5e199851d004e) (w 0x301614a865711b5 0x321e0c3807f1bc1 0xac5bd868f1809 0xd2414a80f90346)))) (q (q (q (w 0x82c16e84128d1f 0x40a2209c3450412 0x42c45b44b7b8056 0x1a5c06680f501da) (w 0xd145b4c4e30daa 0x104c5bd8c051993 0x2d1a209c1a30d1e 0xbdc450900b2066)) (q (w 0x258414a8bf705da 0x1560ec80548d1f 0x402c42f8071102e 0xd2434788c705da) (w 0x25ac4788ce70fd6 0xb54046468f8daa 0x79c5868045006e 0x5b42ae81551d5a))) (q (q (w 0x138c36a8b010aaa 0x231e1f48b148abb 0xbfc2958cf70aba 0x2a346bb88a1168e) (w 0x15766bc86d509c6 0x157258ac6d51a55 0x169c5e687eb0692 0xf5416d81e68abb)) (q (w 0x82410583bd07ae 0x5b40b88cfc96f7 0x138c36a8b010aaa 0x2c542958b7b118e) (w 0x138c5468ce70fd6 0x1a3c2ae83450daa 0x68c07c85a70826 0x14ac2f844138056)))))) (q (q (q (q (q (w 0x42622aec3490d92 0x1cd4347cfe91386 0x76455385ad0f7a 0x3a0c34b80cd1baa) (w 0xbdc4508b470aba 0xa541a48a9d17ee 0xf52463c64b0b4e 0x96c30d828f0516)) (q (w 0x37dc2b38b7484b7 0x40a25bad0c51196 0x68c0158413118e 0x1c22f48c78dfa) (w 0x167c199847d1522 0xa3c28b8e3d0cca 0xf5436483ab051a 0x44345fb82d71d06))) (q (q (w 0x139c1a48a9d0dfa 0x1efa602c6fd0cae 0x227c4768945007a 0x204569801307ba) (w 0xeac55381e70b5a 0x2d1c17f80f507aa 0x2fdc34b869905ae 0x3e42d38e45221a)) (q (w 0xd2454e86fd0346 0x1bf42d38c050cae 0x227e0ec808e807b 0x40a414a88c70079) (w 0xf5201ec02b0826 0x231e37d82d72122 0x366c1ee90e511d9 0x2a9c0f385ad0102)))) (q (q (q (w 0x14841ed83d50756 0x1a34737855d05ae 0xd2454e8bf705ee 0x40a407c85a7052a) (w 0x1bec0d1802b0826 0x43c45bd403d807a 0x332e74186c895a7 0xcbc1998697046e)) (q (w 0xb6c8778b7a9b9f 0xd142d38ad29cff 0x270a01ec0f9007a 0x2d962b381a316ca) (w 0x4045108af5102d 0x238442f876912ce 0xbdc450900b1576 0x2d94066832f05da))) (q (q (w 0x25844788bcd12ca 0x23860d1895b12d6 0x16b4782873f0b1d 0x2aec411458f8b62) (w 0x1c4c0388819101a 0x25ea2c7c58f0f7a 0x1b9c39fc903025a 0x1ed439a8a5b030e)) (q (w 0x2a9c1be85ad0f7a 0x163c16a81011956 0xbb417b88a10d46 0xa545928bf70aba) (w 0x2a745e680cd0b4e 0xeac14790ea9e03 0x157416b8cab07b6 0x2fdc17b88a10d1a))))) (q (q (q (q (w 0xa5454e8f010df6 0x3fd614a8bf69e03 0x23840d180f91e01 0x3c060158413007a) (w 0x157283cc2b91591 0x2c9c34a8e83164a 0x3c0419783331522 0x104c015829511c2)) (q (w 0x2d9447848e1807a 0x309a5b2c95b12d6 0x10dc01b4c2783b2 0x424602c808c9e03) (w 0x2a8a470c34911c1 0x146435086fb1cf6 0x18e411887eb0a2e 0x39ea31ccbcd0b4e))) (q (q (w 0x163c84fc2dd0c9a 0x2d945e6863905da 0x104c01581a3019a 0x23841a28e7f007a) (w 0x142209c5a701f2 0x83465b858f8892 0x5cc0b590310026 0x8c474383db07aa)) (q (w 0xcbc19982ff0446 0x2dec73f82670826 0x3e42d38295179a 0xd14104803d0056) (w 0x31745a1403d91c2 0x2dc43de860f0e6a 0x2e5c06685170b5a 0x33241ea8399154e)))) (q (q (q (w 0x2f3466d8f2f0602 0xbf41a4832f0b4e 0xbf41a4832e8827 0x3b407a81fc8c73) (w 0xc042718c2891c3 0xd1419787eb16e2 0x7d617e841303ea 0x68c07c8295007a)) (q (w 0xc061a48ff4807b 0x25ac478900b2065 0x2d9657f855c8827 0x19bc333848d1ba9) (w 0x14642ae8b7b85c2 0x32ac67e86c90826 0x2bc1818313062e 0x68c1a4830105da))) (q (q (w 0x155a180c03d0056 0x3bfc62444138286 0x12744134c5d8692 0x2dec6554cc992ae) (w 0x2401383030626 0x3174187829519c6 0xd2454e832f0666 0x240c12689aa96f7)) (q (w 0xf41808b7a98bb 0x32cc7a08d908603 0x3a2c11b8c4896f7 0xc041a2803d0416) (w 0x3d0679190408603 0xa54819c349153a 0xbcc54d50418602 0x3cd47a88cd89537)))))))) (q (q (q (q (q (q (q (w 0xcb45318ee0a183 0x43d45fb4a63a182 0x3122770c349153a 0x2fdc17990c1a02e) (w 0x410414a90d18692 0x3d82820c301007a 0x2682869c3450416 0x436e4d690d58d72)) (q (w 0x15d476cced90b59 0x26c44d4886d21c3 0x267c8708866a1cb 0x436c87286b9134a) (w 0xdf41cc90cf1b3a 0x410486990f31956 0xf60d1803d0602 0x411a180c6b91349))) (q (q (w 0x3cda820c16d0a9a 0x3cde00882150016 0xf25efcbdf1725 0x257c42e50e18cd6) (w 0x43964f7849b1292 0x185681386151155 0x202432b8b690cc5 0x158487286cb149e)) (q (w 0x1cac3d985ad0b62 0x40a46ea83ef190e 0x1852331c0cd052a 0x1fac31986cb0bde) (w 0x217c1d78cd48c2b 0x258430a895b12be 0x3d0a30ac5a7124a 0x39224adc6cb0d4e)))) (q (q (q (w 0x30a434c4b69988e 0x25ca623c6cb0d4e 0x311a813c86712be 0x2f343f5861512b6) (w 0xd2430ac0cd0cc6 0x438401581a301f2 0xeb46724663807a 0x33967418e5292b7)) (q (w 0x4384874d0830665 0x198e1a48663007a 0xcb45fb823107a9 0x16b487285b0a1e3) (w 0x1a3c1f7872b0f66 0x148427750e59baa 0xc5c18150f5816e 0x15525b2cbf716ca))) (q (q (w 0x15845b290b10a2e 0x321c39587b30b5a 0x3b46ea90e507de 0x1b3414a80cd01ea) (w 0x1a5c4618b64990f 0xa543668c871b9e 0xcbc87a869696cb 0x195c53d90e5019a)) (q (w 0x419c1a4829516ca 0x198c870803d0346 0x1574359830296cb 0x292c0fb4c8797ee) (w 0x257c43650b183c6 0x42c481386b912f2 0x32ac1d786eb198a 0x82c7458e530462))))) (q (q (q (q (w 0x3d40768517190e 0x40945ea495f819a 0x24044bc886d190f 0x219c6438972998b) (w 0x3e9c66286b911f6 0x8c4655837d075e 0x2c9c0598a911482 0x32dc3598e830606)) (q (w 0xccc53882ed1ca6 0x3684833895f065e 0xd2414a81a3153a 0x438401e866316ca) (w 0xd147a981f88cc7 0x2dc461883eb1186 0x195c3e0860f0c66 0xbf41bb804b1932))) (q (q (w 0xa541cd8f270da2 0x41040fc47c19012 0xfac4618c3d07b2 0x9a45b8828504fe) (w 0x12c3e08bcd0fd6 0xa5417e8f2706ee 0x198c1cd86d121c2 0x5b461e47c1807a)) (q (w 0x79c13f828b1e96 0x3d446ea495f9e6a 0x89c5314b65865e 0x3d407682db1ea2) (w 0x32ac5b290291baa 0x326436882950692 0x8c479a4b658736 0x326472e832f0666)))) (q (q (q (w 0xac5b24c878736 0x257a015c03d0cc6 0x32643688bf714c6 0xe6c67e8cab0692) (w 0x165c5948c9292bf 0x298e1cd8c9902da 0x1914336846d0911 0x14ac28c8a63187a)) (q (w 0x257c10482db03ce 0x2a6c2d380f501da 0x32ac67e86d11b3a 0x165c61e46458736) (w 0x3d4414581e70a56 0x19141978a71190e 0xd246558cfd20ce 0xa541cd8c990b4e))) (q (q (w 0x198c07c90e10f82 0x1da2015c03d0056 0x2f54427803d9d76 0x3a64655837d1d2a) (w 0xa545fb82ed05ee 0x1916603888d0692 0x21dc07c85a715a6 0x399401583491126)) (q (w 0x43bc42746638056 0x2c0c65782ab1ed2 0x96a336c88f0c42 0x3d46b88403089e) (w 0x396c70186970a56 0x2fdc35586a91d06 0x22046ea8e7f0aba 0xa54369888b0d7a)))))) (q (q (q (q (q (w 0x39941a4887d1112 0x169c1a4866d111a 0x126c449887701f2 0x2a94015887f111e) (w 0x223c24d85b10f6e 0x96e015887f0cc6 0x157667e90ed1d29 0x169c1eb8e7f1d29)) (q (w 0x380a331c02b01f2 0x198c19f8345184e 0x432c87d88070056 0xac07c825b032a) (w 0x15760ec855c84b7 0x198e86590fb100e 0x224c603909f0c89 0xac43b888b1cc6))) (q (q (w 0xc84403464584b6 0x16b2190c88f1ed2 0xbb42ba838b15e2 0x39fc2ae8bf7109e) (w 0x169c14a86210642 0xd2443b889301f2 0xc860158645111e 0xc844468bcd1cc5)) (q (w 0x198c12d802b1116 0xd8a12dc02b01f2 0x1c4c44183219f0a 0x16c430f87bd116e) (w 0x21f4444849b192e 0x202c2f7455d90ee 0x21fc6d087eb188e 0xdf41d782ed0aba)))) (q (q (q (w 0x32ac1998e7d0be2 0x2fa48418f03086a 0x22242d386a71f36 0x132c447866310fa) (w 0x3e44458e630692 0x344207cc25b0056 0xddc1ba832f015a 0x1b5c17e8f5316d6)) (q (w 0x434c819425b90fa 0x3e412d8e648997 0x39f2015c3490056 0x2c07cc01503ee) (w 0xeac00882151142 0xe9c865425b86a2 0x169c4018e7f1efa 0x6541eb83db050e))) (q (q (w 0x191614582e48abb 0x3df21e9c3bd07a5 0x96c5c346639a9e 0x3645b9466d953a) (w 0x1cb43b28aae8f83 0x42ac18f8caa916f 0x298e01590c292bf 0x301c557c52f20cd)) (q (w 0x2bc65e68dd495a7 0x2ca654e8e551d15 0x82c770810918ad 0x298c5698af11652) (w 0xe9c67e4ad3852a 0x4040ec8f7d15e3 0x2fdc176900b1056 0x20cc426855d1cfe))))) (q (q (q (q (w 0xef22aec0810b4e 0xb6c16a825b215e 0x15740ef8cb919fa 0xac14a8a9d15a6) (w 0xccc20d8a9084b7 0x157607386970a3a 0x428238dc4510e35 0x4324415900b13ea)) (q (w 0x40473f866293eb 0xb6c1e9466383b2 0x3a2a1e9c20b0412 0x2b1c569cbf71da6) (w 0x298a563c3d317ee 0x198e01585a70cc6 0x20ac4fa8119116d 0x20cc42688470cc6))) (q (q (w 0x40c212dc25b0056 0xccc07386638d7a 0xf6c45bc231137a 0x19b24fac66d03aa) (w 0x7560ea83db05b6 0x2fdc336c2f71cdd 0x7544fa4b65852a 0x402c43341d584b6)) (q (w 0x198a4fac8fb134a 0xbb44fa825b0a5e 0x754088829517ee 0xef445b83d48223) (w 0x96c088820b0412 0xa1c5b2411183aa 0xf4c0ef83d707b6 0x96c0ea811103be)))) (q (q (q (w 0x4440ef8ac687a7 0xa5412d83d303aa 0x7562538b028223 0x20b4445852f1ccd) (w 0x446088825b8056 0x4421e9cc272185 0xf4c7be41118692 0x20b21e9c33f068a)) (q (w 0xac1f7880300e2 0xf4c08883af18da 0xac1d78c6d105a 0x19ac08843d38222) (w 0x1fac28785ee8cc7 0x17c41998da10c2a 0x1a9c21a8e5316ba 0x432408885a71f36))) (q (q (w 0x198c1e9802b105a 0x212c35c884487a7 0xf4e1a4802b07a6 0x2fa484190b71971) (w 0x4441e9866b068e 0x2e544e188608223 0x44455783d28c2b 0x7d435c884a8223)) (q (w 0x4440158295108a 0xcbc08483da83eb 0xd1c14a82fd1e5e 0x419a1e9c11103ea) (w 0x3954199866381ce 0x2a7426590d10416 0xf4c0888347052a 0xe6467e41f583ea))))))) (q (q (q (q (q (q (w 0x41d21ccc1952192 0x32e41ca839721e6 0xd1c1168a9d19fa 0x7d40ca819d0732) (w 0x7e430e41f58222 0xd1e7978e5c845b 0xe661cd8c991e81 0x324c683855d20cd)) (q (w 0xb94322827f187a 0x397414a83470732 0xb9608881f514c6 0xe6c1eb8109190d) (w 0x4441728a630412 0x339c41d42e583ea 0x98c195807f02ae 0x3df446983771536))) (q (q (w 0x77c16a82db1ea2 0x39741eb82e507de 0x3264368802b052a 0xd240fa81110736) (w 0x39bc5fb402b84b6 0xf5c1ed83ab05ba 0x44614a81c31de6 0x55e4cf86bd12c9)) (q (w 0x7d6410807512a1 0x2c940fa86bd0b29 0x1a5c2718c0484b7 0x169c592825b01e6) (w 0x96e0158295180e 0x55c5a78bd51d5d 0x14845388b4a85cb 0x1c4c17280f30d2e)))) (q (q (q (w 0x2a9c24885af0f7a 0x1bec36a86950cea 0x32ac1be828f04b6 0x169c54e8e6f05ae) (w 0x370417b82ed1e52 0xac14a8c070222 0x1c0ae8db884b7 0x1a5c19984e31522)) (q (w 0xb9661d850f01e6 0xbdc12d820915a9 0xac14a81111b82 0xfa42298f8e8223) (w 0x1a5a195c48b04b7 0x419c07990f516f6 0x2a4c1ea86c90cde 0x2b4c5fb8ec70626))) (q (q (w 0x444015829521a6 0xd1e57f86d90c96 0x3bcc1ed82dd15a5 0x3bc19543998386) (w 0x2cb434b432b96f6 0x1b7c195906701e6 0x1b24333866f0dfa 0xc4c1ea83171d8e)) (q (w 0xe646e08ad715a6 0xd1c088802b052a 0x19845ee8cdc8223 0x208c434838b0572) (w 0xcae47e89ab134e 0xd1e2ba907321b9 0x93446e8b031b4d 0x189c15881f28733))))) (q (q (q (q (w 0x1734185809f104a 0x2f541b28afb0dd2 0xaac1ea837d0dce 0x19ec12683470732) (w 0x41e204fc7130fce 0x203442a88ff0aea 0xcac83887e7013e 0x1edc3da8aa514b6)) (q (w 0x27e3f385b10f7a 0xac640284a710d5 0x3bd2185cafb12ed 0x1b24354853f07e2) (w 0x8c419980f30386 0x70c1ed8c57047a 0xa54088802b0b4e 0x268435e89668657))) (q (q (w 0x219c35e885e868f 0x394c22b8dba8733 0x1a8c3068af30c36 0x187c8018115048e) (w 0x1fe41b183610dce 0xbb42d3838b195e 0x296c3de87130da6 0xe6488085750f6a)) (q (w 0xa546e08e2d0b62 0x2f343f38bcb0056 0xf4e1958f290222 0xf4c0798dcf05c9) (w 0xa54015832b179a 0x1af42d9881687a7 0x15d41c58157068e 0x32ba158c9d50562)))) (q (q (q (w 0xd1c1cc83ef8c42 0x23fa158c2b102ae 0xac440688fd0eba 0x2a42158cf292202) (w 0x394c7418b2715de 0x27c15880f30666 0x370417b8f290222 0xf4c01582950656)) (q (w 0xf6c7788c56813f 0xac14a81c31de6 0xf52158c09f0222 0x2ca46e090ab0626) (w 0xa54088809f0562 0x3bc7c7409f8056 0x852088cc3b0322 0x4441ed8ef305b6))) (q (q (w 0x4060e681011846 0xb541de82f71b81 0x73414a83d707b6 0x406015809f0202) (w 0x1e3c53a86bb00a9 0x73476d8c551846 0x406080802b013e 0x33f41ed82d52205)) (q (w 0xac04f8101039a 0x7245ec409f852a 0x308a04fc02b013e 0x13438041018386) (w 0x5345468fb28563 0x2352195c6d509c6 0x10cc01b43d38292 0x27a219c089011e)))))) (q (q (q (q (q (w 0xeac542409f8692 0x10bc55e86788abb 0x3cbc2f6853f07ee 0x37c1a490331e46) (w 0x391431c8c1901e6 0x1b5c17e8b97180e 0x16ce3258c7e8b2b 0x10e2306c46b1d51)) (q (w 0x1b2c56c44398486 0x1a5636a8f428c8b 0x26d23aec6d71f89 0x3846c748b7852a) (w 0x26d606f8f7a91a7 0x2924fac2db21cd 0x1b344ad405580aa 0x298e0098f1492b7))) (q (q (w 0x3a7a542c98d1e19 0x1b5c5d54aaf8a1e 0x271632889c4958f 0x2b0256ac1bf1ff1) (w 0x7046114ac18c9a 0x2bbe1a18efe95b3 0x342596c6511e1d 0x431c85d40d18bda)) (q (w 0x2d3e33590d29697 0x3c425aec58d183d 0xc647644b658caa 0x18a62e5862896d7) (w 0x18b25b9cde31ed1 0x2bcc67645cb8b96 0x2e1e0ce900a8c5b 0x366a5d5c2111969)))) (q (q (q (w 0xd246244bdd8422 0x307e32690ea980b 0x3952636cf3f06f1 0x2a741874c97953a) (w 0x32660099080861f 0x298a053ced5014d 0x19445714a63802e 0x32d636a8fb295c7)) (q (w 0x40b25aec6ad16b9 0xb645ee4cc59daa 0x2f1e0da8bc697bb 0x3b7264cc1091931) (w 0xfe472b4cdd8caa 0x27c2ca84ca99db 0x132e14a85a70056 0x2d0402784890cad))) (q (q (w 0xfc4214842f1f1e 0x3d4c72986a90a7e 0xbf436b837b194a 0xcbc61d8189172e) (w 0xfc61a482fd0392 0x165666c827f1689 0x27c26583f120cd 0xfc614a85a70056)) (q (w 0x132e07780e903f1 0xa548338f2f07b5 0xfc61a483f1013e 0x2d160a78e37155d) (w 0xccc19782fb1402 0x27c015834901e6 0xfc4079863907e2 0x30c204fc02b013e))))) (q (q (q (q (w 0x48c69443f1850a 0xea48558ebe8c73 0x344612d855a99b3 0x17bc5fe86030fd5) (w 0xd2435385791542 0x202401585a70392 0x9a22bcc09f20ce 0xb6c5a4460384fe)) (q (w 0x34a619f8faa9693 0xd243358be907b5 0x15e604f90670af2 0x16526a7ceb50839) (w 0x267464382fb168a 0x16560798333065e 0x165418180b31401 0x33640798349065e))) (q (q (w 0xccc84181cd0cd6 0x27c14a83490cd6 0x29d4015857901e6 0x260a2bcc02b0af2) (w 0x15fc61545958c42 0x33660698b94990f 0x208a6c7c3eb0d31 0x366e12690a90572)) (q (w 0x20126d3c12310dd 0x2e644164dc1833e 0x224c0cb886e9733 0x223c0cb886a9b9f) (w 0x2e640cb8dc09bc7 0x2c00880f89b83 0xe5487982151cde 0x3e61438349153a)))) (q (q (q (w 0x380e105823d1809 0xc4c18f80d10d91 0x48c56e40d18692 0x219c09189729c6f) (w 0x10046438a4e9cab 0xa82527c6cb0baa 0x7ea643c32d06d2 0x359c6fd4e5785f6)) (q (w 0x396e3298bca9acf 0x21144338cd91115 0x41ea4b1c96311f6 0xf5c16482c3074e) (w 0xeac52a4e6387b6 0x378e6f1884894ab 0x37526e7cdcf1099 0xae44104e6783ca))) (q (q (w 0x8841504e7f9342 0x3a6603988209d2b 0x31fa74fc07312a9 0x7944144ea98ca6) (w 0x3ad615582b907b6 0x122a75dc6a30d29 0x7447334ec78ca6 0xd8c61b8d049ccf)) (q (w 0x302a61bc763145e 0xb0c1ea4c0b8416 0x194c0724ec98756 0x3b4e039889081cb) (w 0x3b7627186d50aa9 0x1f842b08aa70876 0xe2c08c862115ba 0x218c47a88851306))))))))) (q (q (q (q (q (q (q (q (w 0x3b861c5901c8fc3 0x213c441856f1c6d 0x38de4478877111a 0x1f864c487e11309) (w 0x239e47385791311 0x123a778c3451815 0x2fda77ac3e707d2 0x18423e4c439886)) (q (w 0x213c0d588069dff 0x39225cccdc11732 0x76480f4dc18d9e 0x39645188e6a9e07) (w 0x219a518c1230ad2 0x375a786c88b172a 0x309c6e44f0f9b4a 0x3c561d68fc89e23))) (q (q (w 0x30c2794c2fb1ed9 0xbfc7b64f3f84a2 0x3d0e7bc82a49e83 0x19227bdce710fd5) (w 0x42f443c4fab83f2 0x6e44074fb3a176 0x2440b9808c9f8b 0x23a40dd883282e7)) (q (w 0x23560e088d49067 0x386e7778b051c35 0x3f2617d80ed1669 0x185c245828b1555) (w 0x194c1308455054a 0x2aae51085e88c2f 0x1d027fcc04f0915 0x1b6469d41c7838e)))) (q (q (q (w 0x285481c474188a2 0x2dc659500b8ace 0x37c5d45025866a 0x40a60a1862ca04f) (w 0x156a4ecc9d91985 0x13c5638ffb0dde 0x2d041bb837b0fd6 0xde41d18f768ddf)) (q (w 0x360c6c04cc38da2 0xbf4377502d8caa 0x279c25984888ddf 0x114c2af855b0a36) (w 0x330c12b8f76a063 0x3c36886ee9987 0x3dde00990308ddf 0x40c620a8a410805))) (q (q (w 0xde41bb82fb03f1 0x2f4e0738bd2a083 0x1efa834c0df20d1 0xf22839c1470272) (w 0x310433047498e92 0x41d638789ec9883 0x44a7e2cfc51069 0x2f6a062c0c503a6)) (q (w 0x21e2089c4510ca2 0x36d453641d3a11a 0x37c4154bdb8292 0x13d43aa5079826e) (w 0xa823aac5490a8e 0x9843ee50818652 0x4236847890c8fbb 0x74c0da81a9109d))))) (q (q (q (q (w 0x24240d4887e83a7 0x24540d4888aa11f 0x243478b8908a13f 0x6a43c250b1922e) (w 0xaac80a50b7913a 0x430e1768b34a02b 0x3345178c7d0839 0x126c72c8a2b0f66)) (q (w 0xbfc2748d62a18f 0x1fce3f984829ac7 0x2762864c0310119 0x1ae448d49d985f6) (w 0x193424750d1922a 0x438667f841ca1a7 0x3daa0bdc1eb02f5 0x230c3504f6b859a))) (q (q (w 0x88415150e585fe 0x3daa873c64f059a 0x342c8204f6b8c9e 0x2fc605b8bf09a17) (w 0x36423eec6d90fb9 0xc5c69b50419186 0x21d42464d378606 0x43be3278a7aa1d7)) (q (w 0x43ce0f4808f1ba9 0x1be2116ca4b0459 0x193c59a50f58762 0x271e4e387bca1ef) (w 0x2f6e287814d17b5 0x43ee05980b50d41 0x200a87fc1c114e9 0x203a881c1bd0376)))) (q (q (q (w 0x442e83288570366 0x443644481a91225 0x3f9275bc6d91d6d 0x38ca887c64d0972) (w 0x1c6a888c765070a 0x3b465a471b8db2 0xf1c4ef8362a227 0x5724efc7790ed2)) (q (w 0x3bc0c95115838a 0x44661768bd4a22f 0x361a88dc4451655 0x1222508c24d1422) (w 0x1954568511d888a 0x8e479f511f844a 0x2c9a79fc2a70552 0x44860048d8909de))) (q (q (w 0x304e1fb86351825 0xdea891c14d0325 0x294c008512584ba 0x3240bf51279e16) (w 0xbfc27386a0a253 0x44b61da8e48a257 0x36de00781531b6d 0x149400b84dd15f9)) (q (w 0x2bf6226855489bb 0x44be0798bdb0325 0x4242898c0b51401 0x174c338509185b2) (w 0x191c33a51338ba2 0x35d60768d74a26b 0x44de22982e90ab5 0x446a89cc71306c9)))))) (q (q (q (q (q (w 0x2bf45be511b87d2 0x36de2298db695fb 0xa627ecc8011fb1 0x2a3458f45f58bea) (w 0x35f258fc6d509c6 0x6c4401449f893e 0x47409086fea277 0x4860708ba8823b)) (q (w 0x2ea60d681b71009 0x3eaa89dd13b1055 0xafc5654fab840a 0x3eae0fe8faa9597) (w 0x2bea76bced70ee5 0x23f447f89030722 0x142c34f513d90aa 0x52c3d844ff89fe))) (q (q (w 0x1174247450b828e 0x450615f880ca27f 0x100a8a1cc451605 0x3228a2c995127a) (w 0x52c5a851478156 0x452e3178e24a293 0x44ea8a6c3851f95 0x2b0c1e24ba99752)) (q (w 0x1fcc7354ac38a12 0x2564735897a8fe7 0x369c4bd513b9356 0x21541e688fe9b4f) (w 0x23cc47e880d1206 0x453e14482ea879b 0x151c185c30b12e9 0x454652d8a832276)))) (q (q (q (w 0x1cea8a9cad10105 0x9c42e6879b045e 0x13d426b8cbf1a42 0x16fa39dc3c70dce) (w 0x3b022dfcd23049a 0x242448e8ec18c42 0x246442b890d122e 0x213c760888ea2ab)) (q (w 0x455e441887f111a 0x45660d2819b1009 0x211c41d8ec1107d 0x378e8ab81971bc6) (w 0x151a760c0731031 0x270c3d3915b825a 0x457e0b68a00a2bb 0x44d25f0ca2f17c1))) (q (q (w 0x221289ac55d05c2 0x3e7687e88411f3a 0x252a87ec2d11bcd 0x6a448b508fa11e) (w 0x6a448651619306 0x1fce09687f2a2c7 0x228423884ff148d 0x2c79980111906)) (q (w 0x383c1209135002a 0x76476a8b370c8e 0x1bec1708c271916 0x35f2120c6d30d96) (w 0x243c4c2881b1dfa 0x24240de881489ff 0x3bf456546479296 0x26144c1881b070a))))) (q (q (q (q (w 0x308c44e4a47921e 0xc1c04d81f29597 0xd8c11782bb166f 0x1c4c65f83c71386) (w 0x44243ff877b0e6a 0x2524484812d070a 0x320e43f894d12aa 0xe146008a3715f5)) (q (w 0x25b44c18f9f110a 0x277a645c90f130a 0x44d60668e0f8f56 0x22328b1d1631105) (w 0x308c4535161a2c2 0x459e61188b2a2cb 0x1fc2ff8b630105 0x1ea403987cd1036))) (q (q (w 0x3e7c44286211802 0x2d8e4c2896d1306 0x197c622cc4515f5 0x45a631087db0fea) (w 0x20941a889f51971 0x223c0d181a71092 0x149c4a549f5832a 0x28bc5bc8e6aa2d7)) (q (w 0x45be5178e6aa2db 0x2f8424c81c11035 0x1e6c002840b0906 0x4bc27a84d70f32) (w 0x39ac2a286e70262 0x1dcc53f8a2f14b6 0x33141558cbf0ee2 0x243c2308471070a)))) (q (q (q (w 0x26244be892b1162 0x10f4293859f0b36 0x1bec33d85610a1e 0x4be365916b0a0a) (w 0x4be097852712d9 0x4bc36985271305 0x20c169880e825f 0x215c43c8d5d00e6)) (q (w 0xf22098c2ab197e 0x4c4437891d0706 0x39ac3d6877b0e26 0x2062098c2ab1f0a) (w 0x16fc039808305a6 0x220c4bd890d1f26 0xb4c411440b8556 0x245c2df80730106))) (q (q (w 0x3e14098888d1356 0x331409582ab0816 0x15842da85252266 0xaac3bd8cbe8263) (w 0x11c46008cc50f5a 0x260c4878f9f110a 0x4c42cd898912da 0x141437d8561025e)) (q (w 0x4be36586d322d6 0x13fa098c7a51cd5 0x167c4c4898321fe 0x4bc36586d30a4e) (w 0x126664589888817 0x1584097840b0a4e 0x2172097c6d30d96 0x1494095883b035a))))))) (q (q (q (q (q (q (w 0x252c4a789090a52 0x13fe0ca8a748817 0x244c09545bf825e 0x3e147e54799a2aa) (w 0x66c430479b887a 0x1e6e284879b1106 0x215c41a819710f1 0x1e6e126879a97c3)) (q (w 0x1e6c446819b10d1 0x2e64169808317c2 0x14948998cc50256 0x16d62b085b50a52) (w 0x3f2c169824d0105 0x11c41c2812d198a 0x243c7cf88851bb6 0x166c4c4896d1306))) (q (q (w 0x102c28285610b6a 0x16d60d0882a8817 0x1e6e6e78de322ae 0x4ac44481a11085) (w 0x14a429287990f36 0x4bc2df840b0932 0x1b4c36586fb0ac2 0x48c1c58fca825f)) (q (w 0x3bca24cc43d0817 0xb746e485bf8d8e 0x15742388b8d198a 0x167c2cd897f0386) (w 0x1b4c36586fb0a4e 0x3ed23ccc12f0a0a 0x3bf4041837d059e 0x1fd48b48aed15f6)))) (q (q (q (w 0x252c3d48a2f0f9a 0x3c48b3479b8c42 0x39ac08a818d01d6 0x260c4c281c30f36) (w 0x167c4c4896d1296 0x1b2c2b087990a4e 0x407a075c12f0da6 0x167c4a588850482)) (q (w 0x3ac09786cb0a4e 0x26245b1894a8f33 0x1bec2b087990a4e 0x3ac09786d30d96) (w 0x6ec297883a81d7 0x25644a48909199e 0x1a5a097c2ab0d96 0x151426786c701e6))) (q (q (w 0x32fc4868917087a 0x1ef43d9877b145e 0xffc5c685610b5a 0x169c2cd84710df6) (w 0x65450d47998a0a 0x1e6627f87988f37 0x172c19d852f1099 0xf2c89d835d0bfe)) (q (w 0xdfc3bd8a2f1002 0x14b43de87b30702 0x172e46489ab0b5a 0x3740708ab91471) (w 0x6ec414884d15b2 0x10f42e58195037a 0x1e644d5897b123a 0x196466282ab025e))))) (q (q (q (q (w 0x167c36986fb0ac2 0x169c2cd847108c2 0x4be36580eb0a0a 0x3740c6813522c9) (w 0x6ec56c883b11a6 0x28842d681950c8e 0x24241c291090ffa 0x2b22323c5a712b2)) (q (w 0x1e6666789190936 0x264c27a862711bd 0x40e4374822f1182 0xe146908cbb15f6) (w 0x2bec31089308c4f 0x15143cc86271232 0x1ef43bd8e6b087a 0x296c3d98801145e))) (q (q (w 0xc2a313c5ad0f6a 0x23a3ccc90d070a 0xaac3fec8230382 0x245c4d38ccf057e) (w 0x1ed452d87990c4e 0x45b43d948698b5a 0x1e6c85c849b0b52 0x126c3fb479b832a)) (q (w 0x1f62460c9770f32 0x2b6406e80e11572 0x6f40dd8823108e 0x654460879b122e) (w 0x457c8b6479b90d2 0x26bc24d85a90f66 0x191c3cd89ab12f6 0x1b4c33d8561025e)))) (q (q (q (w 0x166c23c84710b3e 0x1b2c07585050b4e 0x24248478cce825f 0x191e2d389591292) (w 0x243448b905710f1 0x1ecc3bd8a2f197e 0x3eca3cdc5ad0f7a 0x191c369879b0a5e)) (q (w 0x172a434c6cb0556 0x2474449843d0352 0x191c43489ab12f6 0x158432c8cc50556) (w 0x11c423086d30df6 0x3ac28285a70b36 0x320a2e5c12f0d96 0x1cea323c959211e))) (q (q (w 0x456c1c28365013a 0x22f448b812d1386 0x28bc52d8627111a 0x1ed43bd87350e26) (w 0x1cee2d687bd0f66 0x223c24d87f715f5 0x334a3fbc3850352 0x246443c88698936)) (q (w 0x1cec8b0843d0fee 0x21a239dc5a71182 0x25ec4d78893087a 0x191c39d87f79356) (w 0x1584287812f0b96 0x169c36986cb0cf6 0x16fc7ca412f81d6 0x157411e82d10106)))))) (q (q (q (q (q (w 0x1bec1208b8d198a 0x166c23883ff0da6 0x169c2cf81c30a0a 0xd4c7c145cb8d96) (w 0x8e41558ac921c6 0x44241be83d707b2 0x25642d687b514b6 0x3e0a323c95312aa)) (q (w 0x2054613900521da 0x191c297883b0372 0x2b22434c1c30ac2 0x126c45ec37d18de) (w 0x70c8b689770616 0x295403a808291a7 0xdf4351900a9327 0x435a50dc3d70d92))) (q (q (w 0x38fc4c988230756 0x70c2e185e31436 0xeac71f4993934e 0x264c15583db07b2) (w 0x1ed452d88d312ea 0x234e0e185ad0f66 0x309c80290ed20f5 0xc2a4c9c49b0fce)) (q (w 0x45b44bb8a1ba286 0x43b47bf4ab98386 0x211c0dc8823184e 0x234c55c852f200a) (w 0x296c3db8aa50f66 0x234e4c985a90f6a 0x234c4d5916d12f5 0x21a44c985a90f66)))) (q (q (q (w 0x1b4c2b081c30b96 0x1b2c07585a70b3e 0x43f466245cb825e 0x11c42cf86fb0482) (w 0x1b2c07585a70b36 0x9062e5812f0a0a 0x2a9432f82ab1955 0x5d40ec87b70fce)) (q (w 0x167c2b086470b5a 0x25544ac906d0b4e 0xc416d80928c8f 0x20ec61383511f06) (w 0x6540d381a3102a 0x11c42cf887f0c8e 0x14142d3859b08f2 0x25dc82b888e8063))) (q (q (w 0x10f44988e6a86a3 0x3b02323c801145e 0x126c8a1486983b2 0x2bec323888310d2) (w 0x1ecc51783510c42 0x1ed452d87b7154a 0x227a323c5610b5a 0x20c41188d3859e)) (q (w 0x191c446807f00e6 0x296c6228b028c8f 0x16a43db87b5154a 0x24c60ca89f50936) (w 0x22340d1852f108d 0x1fdc2b086471262 0x4bc2e582410062 0x167c2cd847108f2))))) (q (q (q (q (w 0x1b2c2b080eb0b4e 0x4ca075c5050da6 0x35c2036c06f00da 0x70456c818d01e2) (w 0x1fac34f806d101a 0x152408a80a10d82 0x35243d984cf145e 0x23ac44b85610b5a)) (q (w 0x149c47a8183087a 0x1b2c5c6816111fa 0x23e458686fb0da6 0x4d444c406d8dae) (w 0x20340c68bb701ba 0x65441981bd01c2 0x7048a0406f91d2 0x23fc8b6849b1592))) (q (q (w 0x1bc2d6806d0f66 0x1584293859f11ea 0x23bc36988fd11e6 0x1b2c075890311d2) (w 0xb1c041406d8dae 0xbdc3478b7500df 0x1fac34b869f019a 0x1cd41e583370d82)) (q (w 0x35243de84cf0ef6 0x149c47a81a90b5a 0x2e34662823d0556 0x23e458686fb0ac2) (w 0x1b4c47e88f3087a 0x21dc36588e911de 0x28636b806d01d6 0x215489e8a371715)))) (q (q (q (w 0x3f62070c90311fa 0x2b2404187b30556 0x6a424d8eb31cb2 0x18840708f2d11ea) (w 0x1b443b80a111fe 0x23e437d856111d2 0x23cc21e86cb1206 0x3ac47786d311fa)) (q (w 0x16fc2cf406d8dae 0x8f416b8df70a4e 0x1b2c37d8b8d198a 0x1b5c47c8b0d0da6) (w 0x126c8b691688143 0x149c2cf88f50386 0x23cc2b080a111fe 0x1b5c47e86cb1206))) (q (q (w 0x234c40640a18da6 0x11e47f480730106 0x21dc293859f0b36 0x23bc586806d0142) (w 0x1b2c28280eb11f2 0x684483406d8dae 0xfcc293859a8143 0x1b2c03680e187ea)) (q (w 0x3ae5c186fc80db 0x3aa097c24d0931 0x374c041413380fe 0x9062e78eca831b) (w 0xfd643c8073101d 0x30d22dfc06d2001 0x1b437e45cb949a 0x180461685448c8f)))))))) (q (q (q (q (q (q (q (w 0x1d8c21e824d17aa 0x260a347c801145e 0x32fc3b8868f199e 0x45450047f7870a) (w 0x10f41268fcb1067 0x1d487f880e91a7 0x21040db881a9263 0x6ec4594993a206)) (q (w 0xfd61fa890893eb 0x1dc43b987630b95 0x22ee23888ba8b97 0x236609688d922b5) (w 0x63255cc5790105 0x37220c6c2e105a2 0x2b26514855d15e2 0x11e423882e1113d))) (q (q (w 0x24241c29108913f 0xd8c32d86e696c7 0x28040b681908cb7 0x1ed472c4b7581e6) (w 0x2bec34787f4971b 0x30b65ba859e984f 0x39aa622c34f1e49 0x1ffa51bcafb146e)) (q (w 0x1d947194c6fa272 0x334e711888e9907 0x20a6e7c5791295 0x2fe46004dd38ca6) (w 0x38c40414de38352 0x16d60cd85b49c47 0xadc71fce5b0105 0x1cee39d8c8a9d83)))) (q (q (q (w 0x20ec5b181bb1429 0x261250ac94b1212 0x309c4c145958b2a 0x6ec6894b63930a) (w 0x2306460896c984f 0x260c51b81c116f1 0x2f12523c985148e 0x2de643f908f2222)) (q (w 0x20c34d87132231 0x16b480086a30f7a 0xe140dd8bc59786 0x20ec4a98a151917) (w 0x2f5250ac94b1212 0x133c17685451466 0x1b9c35186990d36 0xe1421e868f0fea))) (q (q (w 0x1ff2347c90f1306 0x6ec3fb82ab056a 0x1a3c1c288d3108e 0x38bc34b47f78fd6) (w 0x133c27f8d488ffb 0x245c21e80f30ffa 0x4004041868f0fee 0x291a3fbc7eb142a)) (q (w 0x31e23fec90f070a 0x1dec0798ee5066e 0x189c35187bd108e 0x13fc1c28bc30b5a) (w 0x211e297867b0ac2 0x211c48b84ff0c4d 0x167c33d87f70ffa 0x14142cd847908e2))))) (q (q (q (q (w 0x149c29787eb142a 0x2302313c56100da 0x24344b689751916 0x158450a8627107e) (w 0x1fac297852700da 0x25245bc89088c4f 0x1a3c07547f79296 0x133c63b888c8d1f)) (q (w 0x1b04041869900fe 0x28bc66286790c9e 0x16b43cd87b30556 0x15843fb868f1f66) (w 0x458c1c28bc48d1f 0x1a3c486896d12ea 0x1fac31387f70e76 0x1b433d85610a1e))) (q (q (w 0x14142cd847708e2 0x3312313c52f0a4e 0xadc6e9468f8c96 0x7c412386290c32) (w 0x1ba411782791922 0x1c4c52d8cbb1a42 0x1ef43da85cd0ef6 0x17cc2d6852d1786)) (q (w 0x149c61641f1870a 0x1a3c76089848c53 0x6842e58cbf0556 0x22144208385025a) (w 0x11c42b0896d121e 0x172e29785050b36 0x11ac23b846103e1 0x1fc71f41f18ac2)))) (q (q (q (w 0x172c7d981f110f2 0x14bc31386290fee 0x166c036867b0ac2 0x3eea0f8c5050a4e) (w 0xdf41eb83571e22 0x172e564894b16c6 0x20c52a8e811b91 0x172e0e190050b96)) (q (w 0x196c1be8f0319f9 0x28bc38987f50fd6 0x22140968c010f5a 0x260c21e85610b96) (w 0x167c036896d1296 0x20c0058f908b97 0x40042ae80150022 0x15761ff889f1452))) (q (q (w 0xc2313c1c314e9 0x38cc1be8cab031a 0x16b43de87b50e26 0x158441d887f0346) (w 0x227c8008de68063 0x41ec0ba8f3c831b 0x2c0a314cec91cc6 0x3cf46558f7f0556)) (q (w 0x196c0ba83ce8cb7 0x126c2d487b7154a 0x1fb47648bf30c52 0x20c1a485610dfa) (w 0x189c018818d0056 0x14142cd83ff0b3e 0xc6297806d0b96 0x1ed45528a5b1435)))))) (q (q (q (q (q (w 0x25dc24d85a90f6e 0x15840e190050aba 0x400455c418d92ea 0x126c43488bc879f) (w 0x296c1e789770616 0x220c0d185ad0f6a 0x252441f8975031a 0x15842e5852f0062)) (q (w 0x149c2cd859f00da 0x25da018c1f10a0a 0x407a0c6c9490936 0x2bc45a38dc921da) (w 0x189c44283491e06 0x7c4293859f1296 0xf3e7f78ab88617 0xc2a2e5c02b1c7d))) (q (q (w 0x7c4018806d079e 0x7c61a889a68063 0x3002185c43d1709 0x224a1a8c1a91746) (w 0x44ec08a812d1402 0x16b43d98a2f12f6 0x1584297884d0376 0x303470e88ca879f)) (q (w 0x133c329822517da 0x456c00388290106 0x4b4863807300fe 0x2bfc4d78b751126) (w 0x1ecc517859f12f6 0xd6c4ac81bb0b5a 0xf3c2b0852f109a 0x1b42938989123a)))) (q (q (q (w 0x45489d43cf8062 0x16a43d9818f145e 0x40142ae89af0936 0x15764ac85610386) (w 0x224c60081a31745 0x26ac21e85610aba 0x2134036895912f6 0x3fbc47341a38a5e)) (q (w 0x26242cd83cf0346 0x141401885270b3e 0x2c8c379403180da 0xa3437941a38cf2) (w 0x15761c189de879f 0x189e09183831f95 0x252c4a4901910b9 0x218c0cd88848c53))) (q (q (w 0x2d320e9c1d3121e 0x3f14487465b85da 0x3a3c041468f9326 0x3ebc12683668de7) (w 0x3e142a387ad0e26 0x1e6e2928a3c8e77 0x2a2a3fbd07d1211 0x1e6a3fec64b0482)) (q (w 0x28844ef48479486 0x246244fc5ad10d3 0x1fac53c48bd93e2 0x1eb4389836305da) (w 0x260c43181231cd6 0x1cea460c5271296 0xb9450381e90126 0xa1c80080830666))))) (q (q (q (q (w 0x68c1da86c70bda 0xbb418984cf1852 0x15843f58a790d32 0x2f8c295852f06b6) (w 0x11c403680310d4e 0x14142ce847908ee 0x126c85c40938a4e 0x68e2d685a90fee)) (q (w 0x34142a287230c51 0x28bc3f58699099e 0x14bc04981a30f66 0x14145f1837d1182) (w 0x1b401885270d4e 0x48c61b40938ac2 0x1fac6238ee48b53 0x1a9c33583490c53))) (q (q (w 0x4262049c0310126 0x17b4327808305ca 0x1674238835b198a 0xcdc7cd852d0556) (w 0x16b43de877b18f2 0x25b42b08861035e 0x1a9c2828be306fa 0x20fc03685270062)) (q (w 0x18a4172c90d0a5e 0x1ef43bd8c79066e 0xdf42b0890d0b5a 0xc4353850517c6) (w 0x20fc43081af00da 0x149c049896d0a5e 0x1fac62383328c53 0x43141ab8f9b046e)))) (q (q (q (w 0x18a433590a3075a 0x14140368be30126 0x24e01886a70a4e 0x15144898fd10f59) (w 0xcdc21e837d075e 0x26444218a61099e 0x25c44a78a8d153a 0x1584049859712fe)) (q (w 0x14bc293803100da 0x3a443b440938a56 0x91c18983650d3a 0x17b430c8aa91b92) (w 0xdf435384430c96 0x179421244438246 0x3ec3c384970812 0x26141e483c719e6))) (q (q (w 0x59c05f80c10886 0x6b461b87710e4a 0x218c4c0890f0246 0x24ac458894b1082) (w 0x14bc353852712fa 0x6ec29640c186fa 0x215c43580fb856e 0x3fbc04185a91056)) (q (w 0x30457f81a30f66 0x3061be852f0d4e 0x375c4a58da507b5 0x3a72212c94b0106) (w 0x3e6c5f484250ca6 0x256c3358dc906ae 0x15e437944258d4e 0x149c06083a9084a))))))) (q (q (q (w 0x420c0b783b48183 0x31e432983371552 0x1ef415b877b0106 0xb940d1852d12ee) (w 0x6bc1be835b121a 0x25b4297883f10c2 0x11c423b846b0182 0x14145f1859d08c2)) (q (w 0x1b401880930d4e 0x59a0d1c5270ac2 0x10c05f840f023a 0x1f4c3ea878d0e72) (w 0x2eec2e182790c56 0x1ca453f8aa50bc6 0x1ef43d987b71f36 0x126c72c822906ae))) (q (q (w 0x256c1d48977218a 0x25cc0d781a30cd6 0x25244b6883f10c2 0x304493896f115a) (w 0x11c423b846b06fa 0x15842ce8be308c2 0x149c28286e100da 0x17cc29780310d4e)) (w 0x438126 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3874275668825586860071),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,50180425894263872336332128754988285986),(21,106113476075567),(24,623995230197816030781236592699),(28,64987068548196707719053447),(30,1418702608608264221),(31,20771479611373918284407259527203119136),(33,601705660287977325182844108859),(41,8117504253868194504717),(42,963872585375948886),(54,9261360021222312304846),(55,132503030833198),(65,1425454),(73,601709589407585052917409267771),(79,138551417905199),(80,878307482668359705),(82,117660630597718),(83,623994626362158560821208547500),(92,63475173277808086433841299),(93,703177750965524787600633831443),(98,55616380669045303061651592),(99,73751411801025943633633427),(101,1013416029702004872),(104,1085473625753428145),(109,1071971074416648327),(110,87421443252359),(112,1135028616763728067),(114,15772377263),(117,16779190318),(124,1135013221654552753),(125,34155733486830477711368217),(128,106113543676043),(136,8965991419316360437898),(137,619041052373507220360624717962),(143,139104530219195),(144,118208171548817),(147,122407096840658888262115334),(149,8412728729037172129949),(151,309517351981630540618521763869),(152,11843291631065303212058),(153,137455127355423),(171,15705227370),(172,539802914745270832857835733131),(173,8412728724089973891266),(175,981886983952621703),(183,12685058214),(185,7674696811760307019912),(188,1026944423119003793),(189,37222846487516248237786056321920041104),(197,72846193360510444545245341),(198,8855419053355559501905),(227,842260551761551505),(229,123705729687702),(233,1008911880251736097),(234,111225787599529899735777297),(237,9335016373882610393174),(241,9224362949183415115915),(247,2089335797133173826439968242941962),(248,7018308004812538888719964559761467),(249,34458075442046894512341010),(250,113259362172975),(251,873790146729820294),(252,873792345753075846),(253,873796743799586950),(254,124804368777350),(255,155186539809360769894013406616960666820642),(256,14905419600110310195234),(257,873791246241448070),(258,873793445264703622),(259,873797843311214726),(266,107214464712872),(269,7932964744539193704592),(270,1324083581899038726),(271,8412728728487013326993),(275,869294245831622790),(278,41543202663664421016295617641596403846),(288,75566645434565230310572236),(295,747805852612901954708832616486),(301,8080606261020428746886),(306,619041959436878880846095171756),(307,1053944579064430763),(308,1053937981860438154),(309,1053944578930204810),(310,1053944579064422538),(315,7383693401798483610300883088785451),(331,11584825526706122383386),(344,8781614063215860342918),(352,2271877479334687806636249575604240),(367,8892357563211104788625),(371,1080969475564880016),(372,1071971074416271499),(376,1378164161628233746),(384,16912449651),(385,1089973376486105234),(389,109412398870107956041179215),(391,9298249016213182505127),(398,118208238706823),(400,94906506713487256108621874),(405,8966104026349407748235),(419,16107880560),(424,29319845736432572427624479),(426,7896075754493575372886),(428,1008893187613794337),(457,2515266397298923014271456770277404),(460,14362574876),(476,1135012671898730652),(477,106115422879917),(486,41875550224951558102990071812973871160),(487,9335178535360133439629),(489,120407261962387),(503,309519165923789306921090285597),(504,1067478468093370536),(506,927847086958968896),(509,125909115519128),(517,37782326473734976247775261),(518,16617114724944771795730637837180223498),(520,12027664488512367419398),(521,8117553796212875042955),(523,72846193301955953479401607),(526,968389382431228038),(527,7896143326083057836171),(528,76473524235190090077667496),(531,619041959141658907628417859738),(533,8597146622480107257990),(534,109412682498185),(536,1049453623887872168),(537,53198934889711963091337350),(540,128103306305670),(543,12175256455500821782538),(544,12175328513094859710474),(556,981897982156300426),(557,1053955576194228362),(558,1053962173263995018),(559,1053962173398212746),(563,1134993977180651567),(576,455589439917763151975300726815),(577,12322906976431257542726),(588,309517351981630540618521722909),(591,309519165923708233881460408337),(596,8412728722440572125337),(599,113813011087535),(600,132506990534857),(605,8412557569159909957800),(608,9224218816400803995787),(609,1071959527396843665),(613,873792346625597578),(619,12470512451469814947858),(622,68917073721254765286047891),(629,981902380739747986),(630,1089988771796639890),(631,1089990970819895442),(632,1089990970954113170),(633,623997344747949569275357003930),(635,1135020364116910111),(639,14429708321),(640,1103511116020621519),(644,1134992872366907451),(645,8855279415932480438384),(646,465519862336850895076083253388),(657,1026938926232256665),(662,3579082717203525926944),(665,1288114715712815135),(670,125358017364121),(673,130853696225326),(686,129360597014753848078868506),(700,12952805423),(701,8412728729038447247554),(706,8412710713539151020189),(711,7637875377908189593739),(713,1982551),(714,8855491120847081283680),(715,9335079443521531822237),(719,1135030266232520860),(720,1585329197751205905),(721,9298172442926029996188),(725,1071952930192834705),(729,16175161531),(730,702645109115854879),(735,73451135867647629213679791),(736,932347939015483531),(738,1982691),(739,125903880405126),(740,619038936716429399463579328666),(741,1094503915020599393),(756,1585329197751590944),(759,626471110460881253114662166680),(760,131957033337000),(762,91277921253052160548397094),(769,1053939631262097546),(770,11677589535),(773,130305752514731),(774,128657693171867),(778,86446239585456102966550550),(779,9298240006266692165771),(787,27808651491859996669722653),(790,75566276427611317466275994),(793,139104530219189),(796,3579078222949680152605),(801,1135039063399415980),(802,1130537113307701449),(803,8966189598044822626510),(804,623997346519066714172260974762),(813,1589869078779486234),(817,16241598615),(821,16980517057),(822,1094475876534681768),(839,1008911879848984609),(842,1099011914909573335),(843,968389382431506582),(850,1675403390463148084),(855,8412728721340187779217),(859,138554908754100),(863,224308023312470),(886,264946977058585753522872246294),(887,9335146993666778939531),(889,16980467758),(895,14351864145614343323654),(896,1071974372951539846),(897,14499438098204019736582),(898,14647012050793696149510),(899,14315123789751604543522),(900,14942159955973048975366),(901,15089733908562725388294),(902,15089887040847405711394),(903,3023169),(904,3514655),(905,3547451),(906,309519165923766794971811274812),(908,3318025),(909,596758131666370375412440481930),(911,3449113),(912,3547417),(915,3416349),(916,3547421),(917,3383583),(921,102815075917963),(922,3547423),(923,14499591230488700059682),(926,1126033512673509523),(927,9298140900131283918875),(928,1058466873409659027),(929,3219763),(932,19647258394225192691089440),(935,3481903),(937,3547439),(938,470970237928200221631537325737655631298570),(939,1080950781652107311),(940,14647165200672710262850),(942,134156727763131),(943,526983834202693650),(945,3383611),(946,3416379),(949,1134986279256449055),(950,702640709861367836),(951,80273610948675),(957,3547457),(958,3318091),(959,2028448957264014187361744988487686),(960,14942313105852063088706),(961,80273610948709),(962,711649014735487006),(963,15052993570294320398402),(965,80273610948710),(967,1089951383434608754),(969,34156139369251542462447686),(971,3481935),(972,7707909931336695836263705259753531),(973,9335079445721964536002),(975,3383639),(976,3449175),(978,2842945),(979,2842911),(981,3514715),(983,1139548160987381938),(984,1080944184179867760),(988,75566276427615165891543194),(989,986403780672577675),(991,702641815480746012),(992,101167217713299),(993,3383655),(994,29319845686888028321480733),(995,626473225306158197038409457805),(996,2974017),(997,3416427),(998,3481963),(1003,8153897765481631580192),(1004,1053922586415644778),(1006,8781708649257690849419),(1007,1139543212648267957),(1008,343045006025035666513286353274002941411375),(1011,1080977169931051089),(1013,1917155),(1014,16040878255),(1015,1058466873409683663),(1016,26296350451642499535708185),(1017,264946977058590268120166260767),(1020,11585118278274758623261),(1022,626473226634517442723405463746),(1024,3383659),(1028,16980533486),(1029,9335147001365508317378),(1047,684627416971264024),(1048,1071987017402409165),(1049,14429708315),(1059,5132068667753747089980160235487388),(1064,1418702609883955260),(1065,619043469044415206315850285190),(1076,106693237896980102620905498),(1081,11678310537),(1082,8892357580805304344770),(1098,71032804631083553853604034),(1100,837749804301860922),(1102,864771402066083904),(1103,371411331631233413754868989978),(1104,1026919683100868776),(1105,1071971074416681099),(1107,927821796849270862),(1108,133057014005847),(1109,963869287847886934),(1111,981864992377716826),(1113,1008886590141939808),(1114,11806208973589243494429),(1115,1080969473349263407),(1117,1085498366912733360),(1118,8855301932278463569979),(1119,1053937981860438171),(1121,14161395859),(1123,9261351020068693541037),(1125,1135006073687965820),(1126,125359158288584),(1127,15975290227836303171606),(1130,716158662750658705),(1131,1089950282311917599),(1132,27808651527886044909617183),(1133,16309403867),(1134,130873008645351149733797930),(1135,289712427268365146958739079202),(1136,124808999395466),(1137,1094503916765667467),(1175,75566497644411818020651146),(1176,64986847070169280325091375),(1199,9039985566143269421200),(1201,708166386865487349836331925536),(1204,1089984367171985425),(1223,9335147007412016709800),(1225,1008889889078911009),(1230,16980492475),(1241,8264925050529462878257),(1242,87421308977176),(1243,12322934001327489499206),(1244,125358554357963),(1245,130855776895177),(1246,79171682689055),(1247,2629919),(1248,76473782557161118972428500),(1249,10551947470165694996502),(1250,129206509478033),(1251,1589867979603378208),(1252,1292568830941724704),(1253,8264979067335235330075),(1254,3383599),(1255,1585320400517603359),(1256,981886980193509403),(1257,122407096840666035289055259),(1258,1080943082252017745),(1259,8855148803293056737310),(1260,842268797897433222),(1261,86871083106351),(1262,34156139261156903793066016),(1263,129360597014754399646646298),(1264,1071974922707353735),(1265,8781677116362912743618),(1266,1071970524526633158),(1267,9335079443522806939842),(1268,8412670175645416308881),(1269,129205167055014),(1270,11806425149669892284448),(1271,8855419025868775497821),(1273,10738720915),(1274,67705232969259177191153689),(1275,87971601784967),(1276,123159665287320),(1277,8965991420966902775942),(1278,123705729663121),(1279,1026942225505460374),(1280,14429708442),(1281,1135039612953682121),(1282,1130536013192077488),(1283,109962371203209),(1284,109413085282471),(1285,1085498363825463466),(1286,132506923163821),(1287,1139548161054187691),(1288,2170378777931900061016850704842769),(1289,123708011438233),(1291,1089984367172116511),(1292,3121505),(1294,1049461872842670232),(1295,963850593868234838),(1296,3514721),(1297,2892097),(1298,1445708812874547232),(1299,116009685147786),(1300,132504104542368),(1301,29319845686869884500394006),(1302,3121473),(1303,3383643),(1304,279806791223248854758038175773),(1305,2842939),(1306,2580767),(1307,309519165923766794971609792538),(1308,1134987379708313724),(1309,76169447916704787734986908),(1311,9224362949183213772954),(1312,1139531116141191322),(1314,878304192523108507),(1316,623994626214566603730171035842),(1317,137453719216323),(1318,1414228693312036890),(1319,9335147001915733975254),(1320,837755299443515453),(1321,1071953480082890891),(1323,76472970792326687528386754),(1324,2892119),(1325,3416445),(1326,12349259815),(1327,14315123807345938333762),(1328,139105000005820),(1329,13087531094),(1330,1126033512875180210),(1331,137455262802098),(1332,1139514072368496794),(1333,120409073901718),(1334,968356393055764614),(1335,102815008735371),(1336,14430003350),(1337,16778911919),(1338,14429716639),(1339,1085473625686343855),(1340,139104530219186),(1341,16980492507),(1342,986406526632845459),(1343,3383631),(1344,2892111),(1345,3416411),(1346,869293696008708198),(1347,8929061886975671803965),(1348,117661167575174),(1349,9335137998015148163266),(1351,1071959527463968907),(1352,95668787273862),(1353,1130538209128112274),(1354,130854837149865),(1355,16242098279),(1356,837756402579324955),(1357,9224425985283003424942),(1358,1876152),(1359,102816686530707),(1360,9003020035797189853336),(1361,8855509135251094421648),(1362,3481969),(1363,1135030266030686301),(1365,1932106369059119136),(1366,1080987070167130256),(1367,118210050646150),(1368,11806208971939372072977),(1369,34156139382775536758947882),(1370,1071974922774503559),(1371,968361341596418201),(1373,94904624852840169098043423),(1374,1135037413930401964),(1375,1126002723596443802),(1376,132505044066449),(1377,623968930305139101836910133274),(1378,19647258443769736931311642),(1379,134156727894203),(1381,58034343015764449656094784),(1382,1071971074416238727),(1383,1711502556964683836),(1384,8781704123664878059658),(1385,8929061902373264670888),(1386,87421711753363),(1387,76171218835662161023672476),(1388,87421711687819),(1389,118210050646163),(1390,309519165923766777377276010522),(1391,1715904447336824858),(1392,9224444022773874122891),(1393,129207314800838),(1394,1008885487811026975),(1395,1008893187614048303),(1396,130854568714413),(1397,1071985916481233065),(1398,109411771653779054783848495),(1399,15570739350),(1401,137453651910810),(1402,106390084321065885076029457),(1403,1080959577744744497),(1404,1080943079768596527),(1405,14020088508102268911676),(1406,75566497793053148128592011),(1407,16779190507),(1408,1094495120404332698),(1409,13577366650333239574576),(1410,101716503879814),(1411,7084252354570109820987),(1412,118211594215559),(1413,8412710711340798935190),(1414,125359158337730),(1415,114363102478511),(1416,936862535503896711),(1417,1071953480082743435),(1418,133605831172309),(1419,120407194779795),(1420,8855301946026721869968),(1421,927847086018789423),(1422,134703866200201),(1423,8966131050149953765570),(1424,113811198918822),(1426,16779190479),(1427,968389382498336903),(1428,9298249016213316763828),(1429,125359426732226),(1430,129206979256459),(1431,7084387452663326171179),(1432,1026942225236975816),(1433,1000285777286411091199117246489),(1434,97868213043334),(1435,34458075464564892649193495),(1436,515043509754858294182025461899),(1437,1071977121797759181),(1438,120407261962379),(1439,133603213492374),(1440,1094503914617913483),(1441,133603213525146),(1442,73147945028901710387699858),(1444,106114214789265),(1445,54408192786748712834834463),(1447,133057081778345),(1448,123705729695889),(1449,9039899997201130422428),(1450,3023201),(1451,1126033512673812693),(1452,7895927126909778968662),(1453,1013412731167121555),(1454,76473524289237686672859340),(1455,118211594494102),(1456,995408229403074696),(1458,932346289680801930),(1459,1089957978893312047),(1460,76473782561672416254722225),(1461,12685058198),(1462,1126020317460406426),(1463,10551929440923711389721),(1464,133605831098555),(1465,594267439737468380210417491995),(1466,121510464577693),(1467,1292566082363932698),(1469,599234917775169005539369861266),(1470,75566497793053148128592076),(1471,11806479192865420607517),(1472,9224358428539813773471),(1473,16175194158),(1474,13356005721448725102666),(1475,4612122900030191558685),(1476,1026944423790395545),(1477,104576695564619044209549341),(1478,15348200029416728420384),(1479,72846562326912168325677229),(1480,1126034609567867050),(1481,3579028655864109285398),(1482,10551803340134145040406),(1483,16309403835),(1484,711654513233231905),(1485,1139544862452711644),(1486,12765709902292852490266),(1487,113811198918825),(1488,14020354227077420752956),(1490,3579082731498653351962),(1491,76473782534648069174714573),(1492,702645114417717281),(1493,72846562236837976755011757),(1494,13577312604388663763017),(1495,102815075917981),(1496,120409476554909),(1497,120407194837137),(1498,9335178535360200933549),(1499,5866771764703841624203),(1500,3579028681705518579744),(1502,129207314849999),(1503,97318457368710),(1504,131957033336999),(1507,563003284097794077),(1508,11342651527),(1509,16309403883),(1510,16309379279),(1511,16779141327),(1512,309517654212968340240143351840),(1513,689133765377704022),(1514,11585037196439035723823),(1515,111225344855148633803726895),(1516,10738720921),(1517,986406526565703814),(1518,8892402616800571138193),(1519,4888650045271869461225964734464022),(1520,7084261378817700397089),(1521,626473226745148367570164220060),(1522,106113543618705),(1523,101167150760104),(1524,1139544312495145137),(1525,2974049),(1526,137455262646453),(1527,13356171399),(1528,14161477779),(1529,137455262777525),(1530,1134993975838105647),(1531,101167016558760),(1532,1562802403186180128),(1533,129206576603275),(1534,139104530301148),(1535,1026944424126046402),(1537,9224430503728185491661),(1538,1135040162575163572),(1539,16309428459),(1540,10671538203),(1541,1089973376754507945),(1542,130853629141137),(1543,1585320400517603353),(1544,8458383848191200402402401539301402),(1545,626471413319575002573314826434),(1546,1126033510123397274),(1547,932357836364963985),(1548,1126033512673747122),(1549,122408351372412926619615298),(1550,76473782561672416254984396),(1551,596758433196655324194147631256),(1552,4612172457219889520669),(1553,87971601817739),(1554,124805241299082),(1555,309514329630138468605683433497),(1556,14631461015),(1557,75566866831521262576779476),(1559,282280554205720108030715330578),(1560,1026919682631098536),(1561,76473782548160516921622733),(1562,8458383848191200402402953375744026),(1564,981886983818403975),(1565,133603012108435),(1566,1139540462862344379),(1567,6494033124652764766344),(1568,4169432588351288246304),(1569,101167016583342),(1570,14429864089),(1571,1139544311555899543),(1572,1135040162575089844),(1573,8892393620597372199057),(1574,9261229409685554659462),(1575,8781614063769106317451),(1576,19647258430245742634549270),(1577,76171182131347190535807180),(1578,10738720903),(1579,72542670448848202592682128),(1580,1445724207648178236),(1581,111225787599529900205940815),(1582,9298212957725321977899),(1583,5132068672287698587442025701376194),(1584,8377254202826782809875593961103402),(1585,235851754373152),(1586,34155991687204313848217632),(1587,14020088509201847386163),(1588,12765709898993713274909),(1589,626473226450018471840713294012),(1590,619036820284448719183235235996),(1591,1715904447336759322),(1592,544757697290793403921059741836),(1593,75566645439072129009819853),(1594,3579082717203525926941),(1596,11806353092076122865689),(1597,14020088509751939129436),(1598,1558361475721682970),(1599,15973834939),(1600,1126030213669077197),(1601,8458383848189244921429798760701983),(1602,1089950282311655455),(1603,6973711534159411142822),(1604,1085473625417711761),(1606,176486448111648),(1607,8966104026352293486731),(1608,6368958896100940945220405467365416),(1609,1139516821147566234),(1610,3579082717203458818077),(1611,9298249016213182513319),(1612,8412508015268746895499),(1613,1058449279075721355),(1614,864770297587687455),(1615,101165741334675),(1616,8892357587952868016288),(1617,864777999537930287),(1618,133603213639846),(1619,1126033512673747154),(1620,1089984369185931311),(1621,12953551024),(1622,87421711761553),(1623,37782916796570231252451357),(1624,9335178535360469369037),(1625,1089973375546343570),(1626,8966144560948835467414),(1627,125358755643586),(1628,106114684551321),(1629,11806479192865622130720),(1630,1094495670428213395),(1631,11806479192865622065184),(1632,16980443317),(1633,9335079424827686338699),(1634,8892402621749313159344),(1635,10671538209),(1636,8929151952371149709393),(1637,1044951124510441651),(1638,9335178535360469106861),(1639,37782510941170765541015584),(1640,16980517099),(1641,8855491084563197567006),(1642,76473524235172498428592285),(1643,1126033512673460374),(1644,86441406101644783734988825),(1645,1094477526137684136),(1646,70730204191756075540758662),(1647,1445717610041507888),(1648,137454323122290),(1649,1085495614979235974),(1650,8855387517168890831015),(1651,15772377295),(1652,129207314809039),(1653,9224218816399394660499),(1654,1008923428546789520),(1655,1139544862318485724),(1656,554655475059841308543908249744),(1658,13577312604388663779376),(1659,1126033512673763541),(1660,1094477525466398854),(1661,111230178284951948858630252),(1662,12953551008),(1663,133055538421906),(1664,8744783628215627874498),(1665,111611974123661),(1667,133055739748507),(1668,118208171556999),(1669,75565021909394468753326214),(1670,563003284097728541),(1671,9224430485583491883162),(1672,619036518643375192627225968774),(1673,309514329630138468605683433504),(1674,14020088505352482938909),(1675,94909458282657221672656922),(1676,8781677118012179792007),(1677,9224430485583491711115),(1678,11843372707404541722672),(1679,123615100291544634567647238),(1680,114859759342597481028821024),(1681,37781330205425513064038426),(1682,11806208973589042167833),(1683,1126002723327918234),(1684,139101174407328),(1685,137455262777557),(1686,9335178530961013301405),(1687,132502896590993),(1688,309514329630138468605683425297),(1689,87421510426771),(1690,119861130453138),(1691,76473782552654218662404242),(1692,34458075581661781965504552),(1693,1126020867820175507),(1694,1139540462862303419),(1695,1085498363825406097),(1696,1085496716772638891),(1697,123705729720474),(1698,123707608785053),(1699,71939720325195463474405514),(1700,3579082731498653696032),(1701,71032730812578761746538634),(1702,1013430876330262673),(1703,539806844639790440920661590166),(1704,7674741838960152158348),(1705,133605830910133),(1706,869295894964723857),(1707,9224218816400804126867),(1708,8892402629995650326701),(1709,226505905635360),(1710,94905289007702009469853725),(1711,968388282987135111),(1712,76472970792326687394119834),(1713,133605831172243),(1714,15973703867),(1715,71939831050681057122050216),(1716,1071974922707353801),(1717,8892357580805304238225),(1718,19647258443765338347929626),(1719,9224214303454790893719),(1720,873796744135131270),(1721,8781704123664878059675),(1722,986406529719754886),(1723,1094498968963571890),(1724,1094498968963571893),(1725,3367548648892260790728930442054176270729756678),(1726,309519165923712737481087778833),(1727,132502963740842),(1728,8781523973630522900614),(1729,13893132463),(1730,1094497868645744736),(1731,11806208973588706598929),(1732,968391031765778567),(1733,1135039063399309484),(1734,968361891486474387),(1735,1126034063570518211),(1736,8929061896873693036678),(1737,9261233907786281304210),(1738,309519165923789295375412863002),(1739,127555698335923),(1740,8855274904080005603375),(1741,594281947880267333963476230187),(1742,15772278971),(1743,72544330835984662687989904),(1744,16980467919),(1745,1008885487811289135),(1747,9298140883638609731611),(1748,1067464173972308107),(1749,1085497266528526512),(1750,8670987648569556943002),(1751,1135039063399170237),(1752,96718677547955175890878481),(1753,1139531115805270173),(1754,87421308977238),(1755,75566792936451978873495691),(1756,87421510303830),(1757,873799493921005706),(1758,1089992620221554834),(1759,1126034063570583730),(1760,76473561182725833689104556),(1761,1053963823470960778),(1762,16241942662),(1763,14362927238),(1764,1008905284121591904),(1765,9224444022773874532522),(1766,837756401773830202),(1767,1008919579181301807),(1768,86871082917935),(1769,16040943662),(1770,113260302041135),(1771,1008893184392683567),(1772,8264843975289668640829),(1773,1008911880251637793),(1774,10603913246),(1775,14362591262),(1776,7600896314770914394139),(1777,240188176272882659873069162527),(1778,1585335794820972573),(1779,113261375897744),(1780,864777995175854127),(1781,927847086958313519),(1782,8929021365024385925136),(1783,1089970077414260850),(1784,8412584591307564245127),(1785,564559297937638673671957897362),(1786,70729134154481968390389898),(1787,837768498281513018),(1788,986391134678106271),(1789,71939498793112749145948328),(1790,9224218816400468467851),(1791,71939498833647344882671784),(1792,1013423729169260689),(1793,1135040159957786793),(1794,864790096045736000),(1795,132502896615594),(1796,97868280176775),(1797,129205167063215),(1798,1085464278964977830),(1799,104879849167558158858846234),(1800,132502963740838),(1801,7084391984856363483200),(1802,9224443996382172651674),(1803,1126002723596443818),(1804,995415378779332754),(1805,783714306764202118),(1806,8781487944835316105354),(1807,990912328102273178),(1808,75566645439072128539639947),(1809,118209446469678),(1810,619041959436878880848242917580),(1811,9003105614084372316335),(1812,113811266068650),(1813,101716973633686),(1814,927843787483856943),(1815,1126033512673722553),(1816,118209446797447),(1818,8966086007002491936902),(1819,4868357726708106529163214493966366),(1820,75566497788544600430035082),(1821,968361340858089606),(1822,1026940575969542290),(1824,37222846487516248348453008865515143308),(1825,4624931667823237017415489095368844),(1826,16175194339),(1827,139104530301116),(1828,76473782561672416254722220),(1829,7195099482442733838508),(1830,8412728724089973784721),(1831,8892141388779454971934),(1832,10604142622),(1833,134156526223527),(1834,981870487519322139),(1835,873801144060690566),(1836,12987016787981905813536),(1837,16309379247),(1838,1139516821147680944),(1839,7490215850328657715346),(1840,139104060137653),(1842,16241639454),(1843,1013423178809352239),(1844,8043492043707663343646),(1845,12765628834750780792858),(1846,139104328523944),(1847,828761299496566952),(1848,129204428857483),(1849,9298140884736309698590),(1850,6511279955996864819152294406127648),(1851,8043694749126906568850),(1852,76473561164692741804105885),(1853,9298244511517398925481),(1854,12953469094),(1855,1080943082251624495),(1856,106114617516192),(1857,134704335896755),(1858,9298212923638247186507),(1859,675620217716523094),(1860,1139516820946280621),(1861,1089973376754548902),(1862,96768768655403),(1863,16980467887),(1865,15033327712),(1866,96768768688297),(1867,8818512056613516525702),(1868,79171682951199),(1869,9261355500028216901798),(1871,1080977167783026705),(1872,8781704141259211874442),(1873,1080994218401956011),(1874,16242180192),(1875,619028659481759488027248484486),(1876,15772115119),(1877,8929061897423448850567),(1878,837756402579759239),(1879,12482961466),(1880,91819959640199),(1881,279807093454708262015361998880),(1882,623989788998456924400863551535),(1883,71939757263726204841115802),(1884,235851754471456),(1885,1094498968963571829),(1886,139101174407344),(1887,106115490029744),(1889,8781677098768646135980),(1890,601696894136758918143689146432),(1891,1058460275534545071),(1892,869295894897729693),(1894,34156139369260889183739936),(1895,9039994569494434668694),(1896,968387179649744979),(1897,1089957978893312017),(1898,132507124932784),(1899,11843372707404541820988),(1900,37783101309056312685330464),(1901,87971601817747),(1902,1094495670428688586),(1903,8781614063216934084742),(1904,11585118260681968443421),(1905,104576695564622343550132250),(1906,134156526223510),(1907,7084265882967285121088),(1908,7084252339176946802713),(1909,7121168378859754864656),(1910,8412728721890547925152),(1911,101165808476307),(1912,1089977225179422889),(1914,15973605571),(1915,7158165459148681134218),(1916,8781523973631395422346),(1917,127556033904821),(1918,8265069165717538734161),(1919,71334740861516989502693515),(1920,92369178402950),(1921,67706967066797543782998047),(1922,9298140877039728304144),(1923,1071985918628978889),(1924,589328374629706489465985630342),(1925,8781677105915740168367),(1926,86444025976190899132301334),(1927,8265010628267090763823),(1929,37783101309056309732311057),(1930,1139516820207960209),(1931,12765628834200420999194),(1932,13355924648408021327914),(1933,9298023757610624966720),(1934,132503701938349),(1935,72845492303137862524829848),(1936,589328374592853540312551121063),(1937,132504104689837),(1938,118209849475225),(1939,133603280773290),(1940,118210050850963),(1941,9335178533709792256157),(1943,1094477526137708718),(1944,6936818046561747853482),(1945,124806650757288),(1946,1026923531391565992),(1947,1026919682631073959),(1948,8412526040113757872262),(1949,869297544769167533),(1950,106115489980585),(1951,71939498824642894675435686),(1952,133605092688019),(1953,73451025178174335816687755),(1954,309519165923789313519502458912),(1955,309519165923789306371401580573),(1956,1012654900665982928595003260938),(1957,75566276283478535056892058),(1958,842272647530389643),(1959,9224462037722743783594),(1960,8412584595155989176465),(1961,133603213639815),(1962,8412557571908487667847),(1963,1139544861982556347),(1964,7342515793650544427142),(1965,8781713157805590405290),(1966,130853696299143),(1967,1013396787711590534),(1968,9298249016762938327209),(1969,846779546632274067),(1970,1657454962584387632),(1971,9224430507025579237546),(1972,8855148803289835233310),(1973,16174669993),(1974,118209849475219),(1975,7121285486749288890539),(1976,118209849376903),(1977,102816350978078),(1978,15235227820),(1979,42041906533665731933978472886006063243),(1980,1094495120404078731),(1981,124806382346379),(1982,810742502202212376),(1984,9298239962829606625341),(1985,927840490828922958),(1987,80273610948723),(1988,133050705985670),(1989,101167217819795),(1990,14630674522),(1991,873799492578656390),(1995,6862891406993494630427),(1996,8633778846316015902747),(1997,139104530268344),(1998,1008893188151312417),(1999,8265123242997524987979),(2000,810742502202146832),(2001,837748700830187567),(2002,15704416362),(2003,16242262122),(2004,98967590600806),(2005,5111786262684194522481567974113414),(2006,837756401773658159),(2007,1053929183887835183),(2008,747786511718636819923165634598),(2009,864778000075071521),(2011,1008919572671488031),(2012,1094503914685292717),(2013,1008919575893114927),(2014,11806425149670160719904),(2015,109412398870107956040917039),(2016,711652310853885985),(2017,279803768724178326555694850080),(2019,1076485117055426698),(2020,968376735900000390),(2021,27808651491857247890653210),(2022,963857191340261423),(2023,963865988373282902),(2025,101166211080327),(2026,64683435023644910116978774),(2027,87971601662038),(2029,981863889644150815),(2030,123315045737123898500644930),(2031,29319845736439718850330655),(2032,309514329630133965006056054801),(2033,927843789497942074),(2034,1071977121797759115),(2035,117570471193471488694116358),(2036,927843788423381039),(2037,837748699420811295),(2038,927843781712404511),(2039,16779141295),(2040,75566756128543770051977386),(2041,963817603619627039),(2042,101167016509487),(2043,9664389136),(2044,1071971074416402571),(2045,75566829861467523177136274),(2046,63145348290970494991996903881989120026),(2047,7896075762190894997590),(2048,16779190447),(2049,14631485530),(2050,106115020087453),(2051,1067482319001608397),(2052,13825138766),(2053,4612208489316584226848),(2054,309514329630138465305336471574),(2055,1085473625216540847),(2056,113255536517151),(2057,8043708243427744768027),(2058,106696485019333034512883738),(2059,16108036264),(2060,12765583798204147130397),(2061,15033172055),(2062,11584825526706189361181),(2064,29319808793399880902377501),(2065,139104530170044),(2066,1089987120783999126),(2067,10671562897),(2068,75566276427611317466275979),(2069,129357461045743320324898842),(2070,932341339932147846),(2071,14362476560),(2072,5132014196578408429393584810639514),(2073,1085473625619153064),(2074,1026944424931451074),(2075,106115490029728),(2076,14020088509750865256508),(2077,1026944424931246237),(2078,8412728721889943617693),(2079,619043469929976010495881199750),(2080,8929174493463057711238),(2081,14942159963120948469778),(2082,1085497268340654256),(2083,981871590655615111),(2084,1085491220019667089),(2085,41543202663665025700566356593236000907),(2086,792357796324418850233786949664),(2087,87421711761561),(2088,8080601748622762098766),(2089,8707655931444491026493),(2090,37782510941182860168790047),(2092,1139544312159625389),(2093,15034138720),(2094,176478126473248),(2095,1445717609303105568),(2096,9224444022772263690413),(2097,62871558931740610635374731),(2098,702640713217089569),(2099,1982678),(2100,689133765377703966),(2101,6973711525362110013470),(2102,8855491110951476633678),(2103,1134986279256711215),(2104,1135020365459718191),(2105,6899798441129537486876),(2106,13614206068893428342816),(2107,14362828979),(2108,5866762756404336099352),(2109,1080962878159519856),(2111,9298212975316300472413),(2112,806241102068007063),(2113,1139544312495145127),(2114,1139542661482872999),(2115,113813011087441),(2116,133606233538741),(2117,14362869824),(2118,8043645193034236928064),(2120,8892267487367984668808),(2121,1026919682966642856),(2122,1049464069583937707),(2123,86868264345647),(2125,5071204108689120929057972063404200),(2126,79171682951215),(2127,864777996719628321),(2128,10551974491763392094230),(2130,619043470298928926162072993960),(2131,9224466535821725835442),(2132,8855491099955487432747),(2133,1080963428250927248),(2134,1008893187614048335),(2135,851281496790909096),(2136,856725237389638869256136818714),(2137,8892402629995583348912),(2138,869297544030847121),(2139,58034269170230913495998497),(2140,8855301930079440609313),(2141,864774697848676383),(2142,711652310518341665),(2143,12885614656),(2144,9298249016213182513320),(2145,95667579043891),(2148,7674638261116592070796),(2149,711654513232846881),(2150,16242032718),(2151,133054731771935),(2152,16241918016),(2153,132505044336838),(2154,16107069552),(2156,7895891089862395871265),(2157,16242311280),(2158,9298086840441269624910),(2159,708147646965437005387540979738),(2160,73148055835488382084071558),(2162,1126033512673427603),(2163,132502896591017),(2164,1139544312495145110),(2165,72846562308897770688790722),(2166,106114214764689),(2167,139104395944111),(2168,869298094525005998),(2169,37222603133264535107638522633937584175),(2170,9335151509363249029277),(2171,1085498913782415494),(2172,46528334586882875688620297865438298118),(2173,1126033512673271955),(2174,8892258491165993844880),(2175,118208171581585),(2176,16913186940),(2178,8855139800492855271457),(2179,1089975026156241062),(2181,864776900026572833),(2182,1031429878388105249),(2183,1085487920612253835),(2185,8966144560948835467411),(2186,557138910998504083376164716682),(2187,10671571079),(2188,11585361481450796834863),(2189,1026944424797135051),(2190,986402681496641734),(2191,8634008573885262413959),(2192,8929206034605582499975),(2193,120407194779787),(2194,9224214307853374275723),(2195,71939498851661743324987531),(2196,4462655056206179551408873255616652),(2197,1126033512673763475),(2198,42041906573286160752572356886630072476),(2199,120410952949894),(2200,118211661258899),(2201,132507124932816),(2202,104876713198547078530416663),(2203,75566645367005737670795403),(2207,71939720325195463877247114),(2210,1080980472493310064),(2211,954879131560116373),(2212,1013412731167056011),(2213,5132068672590077647826769537515724),(2214,309512818472836928721450778650),(2215,8855301943827094438029),(2216,69291121041790809157195973726378098714),(2217,8781704123664273850414),(2218,5111761502069282085085689812615227),(2220,702640711069343775),(2221,12765561280206010277919),(2222,27808651527885493341773846),(2231,15237492540627860709402)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xebc04180fb1225 0x29848a2865306fa 0x1ff44bf82411086 0x24c02185990b2e) (w 0x1414293852f0a56 0xc603685610062 0xfac34c86a701c1 0x1b4018804387da)) (q (w 0x24e71680828063 0x16d441681ad109d 0x28b47de40bf97c2 0x386293859e8183) (w 0x3ee17c82511141 0xdda08ec4c110a5 0x9a207dc37901f6 0x7e2031c05700c6))) (q (q (w 0x3c9c60a804b027a 0x9060058f088347 0x20c7f490ff0125 0x24e2df80e10062) (w 0xbf45b88c2919ad 0x1b43f5809304f3 0xb9609c8ab68127 0x20ba1abc13d03f9)) (q (w 0xf0c581440f95b2 0x200451087db1cb2 0xdd21e1c49b0f9e 0x4744fd813d03f2) (w 0x5041ab411d8982 0x10962ca898886af 0x110e48e8fbd135d 0x3422060c0c115f5)))) (q (q (q (w 0x177418544978272 0x1ecc53f8801136e 0x2dd443b81a91cb2 0x23f421e856111d2) (w 0x23d448188ff11de 0x3cf40ba8e808983 0x27c0418ec91bee 0x23d4260834917e6)) (q (w 0x27e3f588fb0a4e 0xdec260c25d03f1 0xbf471881a302e2 0x165432b8b968b2b) (w 0x24c04f87eb2256 0x27e036803101c2 0x1b4070912b0b29 0x1fac018809f11e6))) (q (q (w 0x27c32b8646813f 0x2dd47f440938126 0x3840188e5b0106 0x5c45a1409f8126) (w 0x31fc13c860f1e4e 0x27c036809301c2 0x27e38f87748127 0x38642781b1100d)) (q (w 0x9e643581b51309 0x2fa22cace691119 0x3ccc210459d8472 0x30540258f268843) (w 0x61c4df8fbc8b53 0x242443f89550b6b 0x170e0e88dd48b7f 0x1fac34c84cf1a91))))) (q (q (q (q (w 0x1a9c2b08855036a 0x23cc47e843d11d2 0x24c29388f511de 0x32da2eec03100da) (w 0x24c2ee85998b32 0x14b22eec03111f2 0xdf457f88ff056e 0x23d40da850517c6)) (q (w 0x1b42b08855108e 0x20c01888e90d4e 0x177604985dd1cb6 0xc42ee88f90b31) (w 0x30a419745998126 0x1fac82c8f750bbb 0x1a9c08f82fd0eba 0x311c7bd88e08c53))) (q (q (w 0x20c6fb8ee50592 0x391c2bc83a9075a 0x1e6c65b88f508ee 0x23e42cc83490cd6) (w 0xc404986a70c52 0x382018c06d0086 0xa940414043a2b2 0x2392049c07500db)) (q (w 0xea64ab80e180fe 0x446a23bc3ed1b1d 0x193425a848b2266 0x16e414786748b33) (w 0x1bec16b83db1956 0x177434f46298692 0x17b4314866d0bbb 0x18a636a83490d92)))) (q (q (q (w 0x10f4126856f0815 0x30ac355909a8817 0x191e5418b8a8c57 0x313424580071b85) (w 0x48c7e547238df6 0x30ac2e78b2a8e73 0x11dc2c685910afe 0x163629386cb0d4e)) (q (w 0x1646433838b11f5 0x2b4a39dc07f10f9 0x1e368198bf70626 0x222a3cdca4515e5) (w 0x219a3e9c82100e6 0x211447d888b0fe2 0x61c4e18f968fe3 0x25e453d89b08fef))) (q (q (w 0x1b9a3fec5690aea 0x1b444d848478722 0x21862b3897890a7 0x14a460c52720cd) (w 0x15240b486e90876 0x2a0c393811b0ade 0x234413405394b6 0x1346268875e91a7)) (q (w 0x168c59584bd1671 0x2dfc4298a86897b 0x32da429c86d078e 0x3dc2470c9411332) (w 0xd0c2978439140e 0x11ec31f808d1bde 0x17b42f5867511c2 0xbd47b648e18cee)))))) (q (q (q (q (q (w 0x15e415b891a91cf 0x2bba4adc8c1130e 0x16c6f7878f01da 0x281c2f8808d00ce) (w 0x14ac60682a7044a 0x256c041852f196e 0x25044cc88e1135a 0x7a4032808c93e3)) (q (w 0xd241a68f011402 0x3b420e8bf1016a 0xd3412e8c0a942b 0x23450380370542) (w 0x230450a878f00b6 0xa841a684ba942b 0x89471883331966 0x285425dc00901ea))) (q (q (w 0x26642978cb70a56 0x3c040464a159282 0xd0c1a78def00b2 0x285225dc9990976) (w 0x119432f4a158caa 0x12843d987db0b5e 0x105412d862c88cb 0x1b3c7bb425b8836)) (q (w 0x18fc77f4a1b9362 0x290e7448dee947b 0xccc197830f062e 0x23044c385790106) (w 0x2a8c4b44a478692 0x39f41678ded053a 0x20c18f83171956 0x261c32c891b0af2)))) (q (q (q (w 0x290c35b49699182 0x3cc28c889112d2 0x14ac2f886c9148e 0x261c2bc808320ce) (w 0x246c1a486591182 0x302c6438f3c92d3 0xd244b482210592 0x261c48d85790106)) (q (w 0x12fc47049699182 0x3c9465b80f303ce 0x37bc1d3900f065e 0xf6c32789990502) (w 0x32ac5a7894120ce 0x20c4b489ad05a2 0xd2446089870af2 0x193c16882a51236))) (q (q (w 0x15e40418969135a 0x238646089871236 0x2a1c3fe8119113d 0x32dc45d817f10da) (w 0x26641948313062a 0x23840d489011282 0x2f7a44fc8c1130e 0x25e436f812d0c76)) (q (w 0x145c45d90010aae 0x193c4a08999196e 0x261c47081a91202 0xcbc83380cd1182) (w 0x13c5008891113e 0x97413080470096 0x250483388e703ee 0x227e6bf82250c9e))))) (q (q (q (q (w 0x1be44368b871361 0x224458686c102fe 0x2cc05482ed1402 0x19cc48081f71eda) (w 0xa0c14082530cea 0x227c6f783f104a2 0x266411082251afe 0x250483388c1130e)) (q (w 0x3b43c7489f8c9e 0x193c44f82a69237 0x25a628c84ae913f 0x3b43c782a5009e) (w 0x3702521d06701ea 0xdf41c289b10d66 0x143ad82f106c2 0x494389897900fa))) (q (q (w 0x273c5c987bd025a 0xc1452189570936 0x98412989011bde 0x884152824704ba) (w 0xec462893f054e 0x3ecc07a80ed0f1e 0x23044c388e10782 0x419c079889101ce)) (q (w 0x1644f89ad019a 0x10bc3dc84690991 0x25e402b8433142a 0x4640968c0b10da) (w 0x3b43c7899906b6 0x2e4c08a86fb01ea 0x26b424d8073104e 0x1432a8957113e)))) (q (q (q (w 0x39c7d980cd1122 0x419c07988e10782 0xa82182c8c1130e 0x240412e875b9ade) (w 0x1e3c5c98115060a 0xf047d980f501da 0x3cc44880e711c2 0x126c37d80cd20ce)) (q (w 0x261c002865512ae 0x1644f89ad1182 0xc1612e81530eb5 0xc0c3adc3171ca5) (w 0x141978333113e 0x54c6614a15801e 0x28542e090e1061e 0x419c197889f1332))) (q (q (w 0x1419982250442 0x12444694a15801e 0x23044c385b10b42 0x2a1c721897891a7) (w 0x1c4c1b38361025a 0x14ac21688d30f7a 0x91c141851d0a5e 0x3a5c6f782a515d2)) (q (w 0x2cc17a80a91202 0x28540fb8f2917e2 0x23044c389990352 0x88444f89ad11c2) (w 0xcbc1768333044a 0x227e4a09067000a 0x19545b28b130325 0x2fc489790e0942b))))))) (q (q (q (q (q (q (w 0x227c4488a15083a 0x419c0028333044a 0x21b42489020800b 0x25e4870813705d2) (w 0x240464f8bdb0f1e 0xa748338aaf1402 0x23044c38333044a 0x419a44fc2ab11c2)) (q (w 0x1444f8a1581e6 0x26642248cb6913f 0x419c4b48a439282 0x246e07a891a92d3) (w 0x25a64b48a47a0ce 0x1c6452ac09721f1 0x9ec2f282010e12 0x1984186833b00fa))) (q (q (w 0xf241e580730cbe 0x1edc3bd8721154a 0x6a45c989cf0f7a 0x231449f89970936) (w 0x238444880050556 0xec4ab88c1130e 0x291c83380e71096 0x268c44f80cd12d2)) (q (w 0x26b416988d68cbf 0x144b489570cbe 0x60232fc89f1122 0x2a1c4d8805f0b2e) (w 0x25044cc83c9197e 0x122a02fc90111c2 0x28842d88cc91486 0x32dc0f5805f0ef2)))) (q (q (q (w 0x1e3c2f5866f0a5e 0x239c5778313062a 0xb4c1638def1e6a 0xaac1e089411332) (w 0x238444f88910352 0x88419788c1130e 0x14199829d044a 0xcca02fc65f20ce)) (q (w 0x17c32f832f0eb6 0xc0c4ce830e8303 0x60414e832f001e 0x1432f805f0666) (w 0x5dc29781ea91af 0x3ca405980a9150e 0x41741e488d703ee 0xa1c1448827094e))) (q (q (w 0x26b40c08def058a 0x884112906700be 0x6a432f8333065e 0x14155889f1122) (w 0xf0446089871282 0x3a5c70e400591c2 0xc8c812834d1bde 0xd0c1818009064a)) (q (w 0xcd202fd067000a 0x1b1c33940a9948e 0x193c163863d0303 0x1be464688528513) (w 0x1bf429586c51cf2 0xd0c6f783371282 0xd3c42581bb069a 0x23844608987000a))))) (q (q (q (q (w 0xd341a18d6720ce 0x318a32fc999000a 0x19ce4138779094e 0x197c15582c50796) (w 0xd3c42581bb066e 0x26b447088c1130e 0xd341a18def0512 0xa440bf465f800a)) (q (w 0x21b46f185610dee 0x2804518843d1122 0x2ac4d4849b12f2 0x194c4ab8d75016a) (w 0x197c37d86551d2e 0x7dc8338289135a 0x17c0548225064e 0xd341a18def1282))) (q (q (w 0x141a7884b0376 0x240447088c1130e 0x26b4518897880bf 0x195487b89571aea) (w 0x2ae83388c1130e 0x26a405587fd0b59 0xecc43681bb1d1e 0x28841a683431bde)) (q (w 0x212c1be8c790ef2 0x261c0028337069e 0xc8c0fb88e11182 0x24044a08225064e) (w 0x419a055c00500be 0xc0c81280091d2e 0x2ac05482a3064a 0x37bc02f82870502)))) (q (q (q (w 0x17e002834d0686 0x3cc2055ce750795 0x255c24d80ab0556 0xc8c70389ad1642) (w 0x9441d186d106ea 0xd0c6f7833700be 0xd3c42581bb069a 0x23844608987000a)) (q (w 0x11cc21784c880bf 0x209c02c84bb0526 0x126c05582ab057e 0x6ec19b864f135a) (w 0x23044c3834f1096 0x37bc02f825311c2 0x255c002834d0686 0x26b46648e748157))) (q (q (w 0xaac16382c50796 0xd341a18def066e 0x141a7884b0376 0xa2647088c1130e) (w 0xd341a18a531bdd 0x2ac8334291800a 0x29cc02f82890522 0xf2c33989ac8157)) (q (w 0xa9415582c7058a 0xd341a18def066e 0x141a7884b0376 0x1bec47088c1130e) (w 0x37bc02f82530156 0x2ae002834d0686 0x7a47698089104d 0xf044ab90e1225e)))))) (q (q (q (q (q (w 0x195483388e11182 0x2ba415083271e02 0x2ac14383b3051a 0x17c003800f04a6) (w 0xd3c1a683431bde 0x1954505405f800a 0x2042538cc9135a 0x209c16284ba8157)) (q (w 0x23044c384910156 0xd0c6f7825320ce 0x261a144c005069a 0x212c47088c1181e) (w 0xa261448005069e 0xaac480837d1e61 0x1dec1e58cbb078e 0x6ec19b82890f7a))) (q (q (w 0x23044c3834f1096 0x94c02f89b111c2 0x141a683431bde 0x26b46648d1c8513) (w 0xaac16382c50796 0x27ac7988b211352 0xd0c6f7833704a2 0xd3c42581bb069a)) (q (w 0x23844608987000a 0xa46112805f1362 0x141a183030151 0xa82151c78f044a) (w 0xa8c1288291050e 0xd0c6f7878f044a 0xa461448005069a 0x296c6ba886115f5)))) (q (q (q (w 0x1dcc83389ad1352 0x31e432a864f0ca6 0x23044c3837d15d2 0xd0c6f7833711c2) (w 0x141a7884b069a 0xa44004805f1362 0x35d44308e588547 0x24460898712ae)) (q (w 0x339c4d444bba0ce 0x2ac57a8b0312f2 0xa9415582c5104e 0xd0c6f784bb0caa) (w 0xd3c42581bb069a 0x23844608987000a 0x2a94148805f1362 0x2ae3bc8a210eee))) (q (q (w 0x32ec1558f311201 0x381c4d680ab0796 0xd341a18def066e 0x141a7884b0376) (w 0x26c447088c1130e 0x26b2055c2a300be 0x148436388d3171e 0x2a414f90671e02)) (q (w 0x1d8c510836105da 0xe1465d87710ef2 0x9fc12882831202 0xa4400480ab048e) (w 0x250402f89b10512 0xd341a18def066e 0x141a7884b0376 0x1647088c1130e))))) (q (q (q (q (w 0x302a02fc1451e95 0x141d440a98472 0x9fe28c848e8157 0x255c833891b009e) (w 0x224400288e500fe 0x3c07b4289942a 0x37c4254291800e 0x261c0d481bb1122)) (q (w 0x382151c8e11182 0x49c21f40e1800a 0x180413d82010efa 0x3ddc4bc43a98bfa) (w 0x188410089b1024e 0xea42eb865d04f6 0xf2c1e4830d0676 0x1dc43ed8465030e))) (q (q (w 0x1d444e687cb0e22 0x24fc4cb89990e96 0x23844608987118a 0x246c025803b0df6) (w 0x268c331884b20ce 0x1c441386511352 0x19344d6895b00f6 0x91c14480e112ae)) (q (w 0x1447280cd0546 0x24042cb8d2c84f7 0x14ac08d812d10da 0x18844d88f7712f2) (w 0x1bec4a089990c3e 0x19344d686511352 0x35442cb81e88753 0x12441be84890dee)))) (q (q (q (w 0x2a943b886610792 0x61c398872b0a56 0x187c31083a91362 0xa642ef85db1566) (w 0x256c038882704f6 0x19344d189a9135a 0x13c07089570ca2 0x419c48d80470096)) (q (w 0x23044a089990306 0x1447288e10782 0xa2437d8247019a 0x2242070c6630546) (w 0x386070827b942a 0xa62144ca691361 0x12b465b422b8456 0x255c83389411332))) (q (q (w 0x9ec00288e500fe 0xd7408b83928753 0x2c0c1868d7b04e6 0x2a941e583c90532) (w 0x176c2f3877b0ea6 0x2e4c62087bd0f6e 0x2954821435d8b62 0x240221fc07b0e32)) (q (w 0x8041c0838f0512 0xcec1be8115087e 0xf2c1e48187061a 0x265c3bd87350e42) (w 0x239447088c5127e 0x38415180cd000a 0x419c073884b0102 0x33d42fe40e184f6)))))))) (q (q (q (q (q (q (q (w 0x25e2124c2490c4a 0x26640938c1b1436 0x454462893f132e 0x13e404b877e8513) (w 0x27b404f80fe88cb 0x27c19c8b32813f 0x24fc4cb828908ca 0xec06688e1118a)) (q (w 0x1fc4ab807b1236 0x256c07087bd0b5a 0x39c425800511ca 0x23044c3827b20ce) (w 0x2f407e409f8546 0x1c648218781005a 0xf2c19c833b0402 0x1cbc395871f0ee2))) (q (q (w 0x1f94124809f030e 0x128c25080e10fa2 0x24fc4cb895b06ba 0x23844608987118a) (w 0x212c04082a3019a 0x2fec4d4807b01ce 0x255c833891b0752 0x9ec00288e500fe)) (q (w 0x193428c848c813f 0x255c4d1809f135a 0x9ec00288e500fe 0x9ec64283a920ce) (w 0xcf204fc00511ca 0x1cdc37f8761019e 0x231449f89970e0e 0x9cc52e829881c3)))) (q (q (q (w 0x9ce04f800511ca 0x8a42468a090665 0xf2c19b809f000a 0x9ee32688e10ef6) (w 0x419c36e825b0919 0x25408b897910da 0x1bfc09381151202 0x1c1c1008b931fce)) (q (w 0x12e4139827b01c2 0x1fc03b89570c9a 0xc34038882700f6 0x26641e583c9066e) (w 0x2384462893f132e 0x1d4c3bd800511ca 0x23044c385b10f7a 0xaac4f89066822f))) (q (q (w 0xad441384b90c9a 0x96e470800511ca 0x144728117142e 0xa2631d8cb6822f) (w 0xa8e4808d6512f1 0x8040c38fe7024e 0x1dc13d80e10e0e 0xcdc186827300f6)) (q (w 0x1cd412d852d0796 0x16b43de877b0ea6 0x261c462893f132e 0x1447288e11182) (w 0x2ac32681170922 0x19c436086f884f7 0x25044cc82890c9a 0x32fc151430da0ce))))) (q (q (q (q (w 0xdf418689b10ace 0x238446089870792 0x2ac32681170922 0xa8e448827b0ac2) (w 0x93463085df0531 0x239489b871b1352 0x268c2e289cd000a 0xea63268d651202)) (q (w 0x26a400490c317a9 0xe141d486d916f6 0x159c4bc8d651202 0x239447088c1130e) (w 0x1584326809f000a 0x18f46ac43a98ec6 0x17b45b58dee88cb 0x1934232809f0ce2))) (q (q (w 0xea44d8830d0512 0x15844a0899920ce 0x124415187710513 0x224413d80ab022e) (w 0x2ae44880ab04b6 0x45e3de877b1561 0x14544618d9316f5 0x16b415a828884b7)) (q (w 0x1de40e08a21104e 0x2dec65d8e1b0ee2 0x96c59388e51202 0x14844a088750dfa) (w 0x14055864d1332 0x2f1c4369067013e 0x9ee460898711c2 0x1b22144caaf20cd)))) (q (q (q (w 0xcdc35b8dbb19c6 0x2dec13d800f05ea 0x96c5938b350512 0x266432688750dfa) (w 0x2ac04f80051282 0x96e37090670a42 0x9ee00488c30839 0x4ec5108de510d9)) (q (w 0x2c2408a84ef13be 0xe146c88cb30326 0x238446089871202 0x419c12d827b0a42) (w 0xa26002809f0156 0x21b41998337178d 0x261c0c98497168a 0x2ac04f88e11182))) (q (q (w 0x96c13d8289155e 0x419c055809f000a 0x3644537878e84b7 0x36aa144c09f000a) (w 0xccc19a8d6b05be 0x64424b8b4503da 0xf044608e610326 0x18ec290809f11c2)) (q (w 0xa244a08999196e 0x419c297825b1362 0x1b1476742a38156 0x13bc68386cf1962) (w 0xa8c65981931612 0x1484055809f0512 0x419c4a08999196e 0x2b4a055c25b1362)))))) (q (q (q (q (q (w 0xbd433885ed0d8e 0x9ec59a864d10ea 0x18ec055800913b2 0x148465b825b1362) (w 0x144a0899920ce 0x8ac00e40ab813e 0x3f9c38881868457 0xa6438380e10ea2)) (q (w 0x24fc4cb824d0702 0x26b44ad88e1118a 0x96e00288e50156 0x128c144c43f030d) (w 0x9242d8820101c2 0x1c7c3888a210fb6 0x1d343a889cd0f96 0x231449f89970e96))) (q (q (w 0x26b44ad89a300e2 0x1ec46089870156 0xce400288e500ee 0xe4a151c8e10676) (w 0x61c2d681631fba 0x1c74390872b0f7a 0x1e1c01680bd01fa 0x38438c835d0946)) (q (w 0x9cc6bd870d0402 0xccc10b825b0546 0xf2419b83390676 0x231449f89970796) (w 0x1ec230809f11c2 0x209c4e289a900ee 0x256c4d1884b00e2 0x1447280ab135a)))) (q (q (q (w 0x266465b88c1130e 0xa2205ed0671282 0xce419d820101c2 0x2384462893f132e) (w 0x239403b807b00e2 0x30c08140e1800a 0x80438b8787005a 0x1ec82187030e16)) (q (w 0x25c0c3402d80ee 0x197204bc0cf01fe 0x86420885e10bea 0x1c0c01687890bce) (w 0x16c425180e1012e 0x1c7c5528a210492 0x1cac4e687c31002 0x1dc43ba87770ef2))) (q (q (w 0x209c4e289a9017a 0x265c038807b00ee 0x23044c388c5127e 0x239405589ad12b6) (w 0x11fc4d186bd000a 0x266465b84611096 0x357a016c94120ce 0x15a44bc8bdb088a)) (q (w 0x124441381c110da 0x261c2d885ad0b42 0x419c05589ad1182 0x2d145778302812f) (w 0xccc1978c9f1782 0x1ef43bd83cb066e 0x22445008191012e 0x256c04f88e1005a))))) (q (q (q (q (w 0x1447280ab135a 0x419c4cc8cb70a56 0xb6833852f1282 0xb44ab8b6711c9) (w 0x2d145434097800a 0x28040c883330382 0xf2c1e48ca9066e 0x9ec2d887bd0ef6)) (q (w 0xb44ab849b012e 0x2ac4d6895b20ce 0x239447088c1130e 0x1e3a002c09f000a) (w 0x2edc827813501ba 0x2244425886d104e 0x6a40dd81b5037a 0x261c470809f000a))) (q (q (w 0x1b6c68d40059182 0x194c575402d8296 0x27e1c88fbc812f 0x3d3a055c6511e0d) (w 0x53c70f40bd98da 0x3862b385448187 0x3f617d80ad06f5 0xcbc11282fb03ed)) (q (w 0x1bec79f41038666 0x92636d8d0e82c7 0x3fec1df81750ab5 0x305417e87eb0dde) (w 0x73c58d425b8dae 0xa261a6832e84e7 0x1832151c0870999 0xc3624684890ca2)))) (q (q (q (w 0x51c7a98b450665 0x202c623435d81e2 0xea65f5830a8727 0x1162208c7a70a95) (w 0x2834120443f88d6 0x9ac0038ede88b3 0x11ae08a854688cb 0x14225dc3a306f1)) (q (w 0x114c17484c99ff2 0x17d6365869889f3 0x2ba2306c6cf16f9 0x39342dd46258c9e) (w 0x1b2c4e0465f839e 0x4c00b80188cc3 0x1bec3588bdc8ce7 0x1ac631e8f2b1cf2))) (q (q (w 0x23ea35bc6b91f51 0x1fdc47946ef8d72 0x1c89f46f98c2a 0x1c0e3268ce3004e) (w 0x1c1e00480ef1965 0x1c5e30984691c49 0x16aa38cc13d1ff5 0x40244a345ab84aa)) (q (w 0x1c760d08b6e8e37 0xe841e3819b10b9 0x14440c3471f86fa 0x1cde6e880828a23) (w 0x157a3a6c6d71829 0x32e4052477588a2 0x217c6a288808efb 0x2b640e38a1e8eff))))))) (q (q (q (q (q (q (w 0x452450f41c781ba 0x25744408b5b01ba 0x257429d883c8f03 0x65e42f819d032e) (w 0x20c41e82cf0ef9 0x15442f8579035e 0x2cf425e477d832a 0x3bbc50f8b51008a)) (q (w 0x257429d8c550692 0x76c0cb88810efa 0x6544b0892500aa 0x1541ca903680ab) (w 0x2d244554197832a 0x65402a90b5032e 0x66c3c0883c80ab 0x242c05281ad036a))) (q (q (w 0x3514052419780aa 0x76e0cb885f00aa 0x242c0ed8ff31101 0x71c44041db80aa) (w 0x25740dd81a9107a 0x242c0cb885f03b6 0x3f5202ac055014a 0x69c440819515aa)) (q (w 0x436440b81b310be 0x22044fb805512ba 0x6544ae90d9034e 0x27da0cbc055102e) (w 0x14ec0cb41a7832a 0x242c1aa8fce838f 0x205c0d38881034a 0x27dc44041a780aa)))) (q (q (q (w 0x6540d3885f0332 0x22020d3c055102e 0x69c41e819f1fae 0x15440b8195000e) (w 0x6ac5ac885e834f 0x15440b80cb107a 0xf6c11d81a7032e 0x20f2065c195068a)) (q (w 0x32c440819f038e 0x20f2065c055102e 0x6640d588811426 0x205c0658fff10be) (w 0x65467e819700aa 0x6c40d2877e8197 0x65c06580a51216 0x16b202ac055102e))) (q (q (w 0xcdc7e140cb8ace 0x69e18c8efa832f 0x22020e3c3532111 0x382a0edc81700e6) (w 0x2ef462f43458516 0xd4e2c183fd07f2 0x39221aac5690a91 0x75225ec20f0d66)) (q (w 0x22fc1ba41d5857e 0x3914853837786ee 0xbe410786d70c96 0xd56091835485f3) (w 0x160e2aa8e5f0ab1 0x436a3bec19b1169 0x12f4618477f9e4e 0x26543bf825f04a2))))) (q (q (q (q (w 0x41ea3c0c6d10442 0x1e043c4c39f0746 0xc6419747818442 0x8844ca8f3520f6) (w 0x436c6bb83468f1f 0x25544d38b8b12ee 0x2ba432a86530fda 0xcdc5bf8771145e)) (q (w 0x142c447819b065e 0x1e044d7822506d6 0xe8443583971232 0x194c7ad47818f1e) (w 0x1e045a190da8f4f 0x436a3c0c78f0502 0x1dfa3c7c7810e9a 0x1dfa3fbc78104a2))) (q (q (w 0xd0c08147fd8096 0x24f43fb907b0ffa 0x40e3c787810442 0x40e0818b3f21b5) (w 0x3bc3d8850b2249 0x41ea3c0c10301d2 0x31423c7c343069a 0x223c1be81150342)) (q (w 0x3343c0837506f6 0x9440818325066e 0x21241a489190f1e 0x26540b14781869e) (w 0x1e3c1078103064e 0x1fac5b841638f02 0x97412f8ca5144e 0xc9c07e87b0864f)))) (q (q (q (w 0x58c08186d71ea6 0x3b407a87b08f03 0x1e3c35d89668f1f 0x1e063c089ad0206) (w 0x22a23c7c31f1ca5 0x3cc28589671686 0x1e0412e80070206 0x58c65290da8a17)) (q (w 0x26bc323872c8fef 0x41ec0cd83a3030e 0x5044bb831f10d6 0xc1472989a7022a) (w 0x1bec329895506f6 0x58c06682a50b82 0xca4447878104ba 0x24643fb82210206))) (q (q (w 0x1e3c83d43058a16 0x8840b18305050e 0x1e0412e877f0fee 0x255413f82b0860b) (w 0xb3c026882500e6 0x2e4475f83730df6 0x3cec729907b072a 0x1fdc1948221060a)) (q (w 0x1c12e850b111e 0x40e08181630f02 0x58e102820305c5 0x9fe29c88cd1a99) (w 0x22c244802f1b8d 0x87c2948b8908f2 0x23fa13fc27f096e 0x243a171c977025a)))))) (q (q (q (q (q (w 0xadc14c4305a176 0x33f407c83da88f3 0x28d477040f98692 0xba402584308a17) (w 0x10ac12e84648863 0x1c2188a01165a 0x83c105834316ca 0xf942fd89368863)) (q (w 0x1ae400245fb87c2 0x1dfe10590168c8f 0x152a3c0cb290d92 0x1c3c5eb47f7899e) (w 0x11541308f668e1f 0x209e228904a8ffb 0x3ef241ec0ad19d5 0x38c5e9470f8e1e))) (q (q (w 0x214e1318dfc9097 0x177242fcb0d1989 0x4302430cbf30daa 0x2282436c2f305fa) (w 0xbcc8738e0d058e 0x7ec17e8dc49123 0x2d3c819489f85f6 0x227c07a90769153)) (q (w 0x22ae7a883da913f 0x210444281a10609 0x3e7445583059f66 0x28b481c48ab832a) (w 0x316c44948b58792 0x22fe446887f111e 0x23066f98f6f0541 0xa4c16c86471379)))) (q (q (q (w 0x330c78e80450106 0x82431e83a304ae 0x193486748c3953a 0x12fc33c48c58dfa) (w 0x43458e80350c76 0x20a01ac245086e 0x1b2401a82cd118a 0xbf446188a10bda)) (q (w 0x4c003832905e6 0x3dcc1928a9d113e 0x97444840358da2 0x32dc29e80f6821b) (w 0x198c8798082848b 0x1847af88a90742 0x199432685ed1142 0x4c12286fd0cce))) (q (q (w 0x1c1948a9d021a 0xd462482fb113e 0x198e179832505fa 0x199c331863f0525) (w 0xbec12280610dfa 0x228412b8013000e 0xbf401a8c490bda 0x227c1798325153a)) (q (w 0x28f42248dd48cc7 0x167c5ee82930cde 0x3d7c1fe80610c7e 0x4c00382fb048a) (w 0x31242f688a104ae 0x2a7408680350106 0x3a6c36e86fb113e 0xca419282fd0cc6))))) (q (q (q (q (w 0x163c6ea406185e6 0x1c12283fd17ba 0x18402e8a9d0026 0x20c33186fb06e2) (w 0x31242f688a104ae 0xbcc17d82fd006a 0x227c1928a9d021a 0x3cc83b40358652)) (q (w 0x2a8a01ac03500bb 0x1f4a030c48d0b72 0x228416590cd0c8e 0xc9454e82fd050e) (w 0x974150805d05e6 0x222a086c329113e 0x42b424d86471726 0x39922c7c2cb219a))) (q (q (w 0x4334856849b1456 0xa2c1628d3d0ac2 0x4542c788a110da 0xa8437d810d1d4e) (w 0xca406682f30552 0x2a7402e8013000e 0x227c12e8103064a 0x2a74455803505fa)) (q (w 0x3dc293805d064a 0xbec02e889f000e 0x39c83b410d8106 0x8f4436410d821a) (w 0xbcc17e8c490542 0x97401a8329064a 0x14ec05f458f913e 0x2f613180bc8b3f)))) (q (q (q (w 0x198e4d782b71239 0x4348668647212d 0x2212086c2fd00ba 0xadc45a46659ce6) (w 0x221443c88931106 0x37644874667911e 0x22a6886897e9123 0x15c121823d0111)) (q (w 0x74c6ed81411e96 0x2612121c5d1032a 0x376a461c7e71dfa 0x2a9a462c1950112) (w 0x74a469c1530282 0xbec7af48d78b3e 0x238602e889f000e 0x50402b810502ed))) (q (q (w 0x238445581d31bb6 0x2a7402e889f07ae 0x90a082c195064a 0xbcc17e8c4911c2) (w 0xda402e889f064a 0x235a0bbc10506da 0x41402e8177074a 0x5dc64980f882ef)) (q (w 0x654082836906d6 0x20c0158ea4820b 0x17446080071ebe 0xca444f8013153a) (w 0xbcc19282fd05f6 0x5de08481e68057 0x90e00381531a21 0x31aa455c5191511))))))))) (q (q (q (q (q (q (q (q (w 0x1124455848908e6 0x4c003824507ee 0x17408686d1153a 0x230617d8325113e) (w 0x144470c4750911 0x9141fb84491156 0xdac54e8013000e 0x17408688c106d2)) (q (w 0xbee17d8325113e 0x49c028845312e5 0x741008057048e 0xe341c781151042) (w 0x61c038807b10ce 0x1d4c39a809f0792 0x188432e87e50ef6 0x24cc45c898b056e))) (q (q (w 0x3e9c48a89a51116 0x21b4114864721b6 0x178c082889f019a 0x20c17983251892) (w 0x367417e805d0056 0xd417d858f021a 0xae2c98fcc803b 0x16421940358106)) (q (w 0xd347b0405d800e 0x27c1878332813f 0xbcc17e88a1069a 0xd3c1fd409f803a) (w 0x97c3d34105953a 0xbee35e895c821b 0x3a2a1b4c34917cd 0xc82219c2310b3a)))) (q (q (q (w 0x22144b68cd9146a 0x23d4420895d10c6 0x252c09788628643 0x23d44b689831312) (w 0x1af44c6412f954e 0x46c2888c688f4f 0x222c288ca2f0e56 0x237a44fc6bd0ee2)) (q (w 0x3484374827d09f6 0x1fd40b48167108e 0x262c08d85110e4a 0xf2411788b91116) (w 0x1af435d839116fe 0x1af444f89150ade 0x30543f587188237 0x143c1cc83a11f72))) (q (q (w 0x15042c982fd0dae 0xb14041427d8236 0x2c4144862a89f7 0x2dc47fd8c190baa) (w 0x144617e86d7158e 0x9241cc822506ad 0xbf428787eb13d6 0x1aa43ae42498b26)) (q (w 0x5cc5a089e9144e 0x254411a81a306ae 0x336c1978f2f1042 0x1c403f8ca51ea6) (w 0x143c1cc888b1eea 0x164c17e86d70d7a 0x20c3f585cf07da 0x2afc61841738492))))) (q (q (q (q (w 0x5cc28842358466 0x15042c9850f04fa 0x1aac2ee411b8236 0x17720b9c34305ee) (w 0x46c47d42498d82 0x17c40e3411b8d7a 0xf6c74082d1150a 0x16e4029427d8692)) (q (w 0x16dc0ee83990b22 0x164c29b8b2b04fa 0x143c35e898d126a 0x31a426886e680a7) (w 0x16442b780bb1dc2 0x1aec287835b0732 0x2a0c3b287270d7a 0x4b45b7872d14b6))) (q (q (w 0xdf45268c428177 0x2ec0ee83d707b6 0x2dbc396876500a6 0xd6c1a4853b108a) (w 0x1af482a8981025a 0x144c203844080a7 0x1a943c386e50bee 0x456c2a5856b0ada)) (q (w 0x1e443f4800309aa 0x8bc138870d03e6 0x1dc465d8cbf1a4a 0x1cac5418a5b0f42) (w 0x34c5b7872d0e5e 0xe1c2812d0d76 0xc05dc53b1089 0x262c49988b906ca)))) (q (q (q (w 0xe1482a8981025a 0xe35e8053122a 0xcf417887430ec1 0x32fc06a822f060e) (w 0x1dc44e18b6f1976 0xc3b487630e22 0x14c48a812d0d76 0x2dbc05d40038d7a)) (q (w 0xc1b187690e22 0xe1482a8981025a 0x222c35e8053122a 0x36c44a40038d7a) (w 0xcca029c15b0ca2 0x96c0c740bb9622 0xe6c07c40d5809e 0x2cb477c40db99fa))) (q (q (w 0x3e632a8d8301e6 0x1b246e3850713c5 0x9c600382b084b7 0x19546c1843104b5) (w 0xd245b28007153a 0x9f632a82b084b7 0x1954589808705d1 0x4247ac8060810f)) (q (w 0xac601182cf00c3 0x2672178c5191b8d 0x88479a43078caa 0xcf6199832f1e76) (w 0x1074203c6bd128d 0xc3c3468a7312a2 0xc5c7418e6f1d12 0xcbc7728221044a)))))) (q (q (q (q (q (w 0x21fa220c3490666 0x1cd40798d770c2a 0x1b9435e87ff128e 0x420473e8e530d46) (w 0xa0472d906d0fd6 0x25640ca895106fa 0x3b241ed83d51652 0xd2410782c31d12)) (q (w 0x13464778441019a 0x25447c186ab0c8d 0x13441a482211ca6 0xc5c80b86c889ab) (w 0x2a741648df30a23 0x39f405789210692 0x156427184068adb 0x1f9c80689490daa))) (q (q (w 0x7740ba887f1296 0xef40ec81c302d6 0x16460ca88ef12b2 0x1fac2c88393080d) (w 0x25440b791071cb6 0x13542b683db07aa 0xd2454e892109a2 0x2692268c441019a)) (q (w 0xe35e90030006 0x1fac0b98ae91d85 0x29cc54e8e5b0daa 0x13561a483d50caa) (w 0x394c375831f1651 0xd241ea84d5220e 0x3cc12d44d594e6 0xfa46e389e284b7)))) (q (q (q (w 0x19541a48a9d0e02 0x15b47b680608adb 0xc7c35a8cfd04b6 0x8c1948e531652) (w 0x18616786550692 0x39f474583170f01 0x3a2a030c34900c2 0x3c2a12dc3491cda)) (q (w 0x18412d8e530d66 0xb2432a8349153a 0x394c3558f0a80c3 0xb0c030866d1cfa) (w 0x134432a84d50592 0x1861a48a9d0882 0x3a9212dc9e5091d 0x43b40f283bd2106))) (q (q (w 0xbea164c3db0412 0x2b94442844181e6 0x135604184d19302 0x77429390850779) (w 0xf6c10482c909aa 0x89c8788bbf17ee 0x8c04185790692 0x19b488342278652)) (q (w 0x73416d82d519fa 0xb2673e83491aaa 0xf6c88382870cd9 0x39f41a48b4919fa) (w 0x441c5ea8d8489ab 0x3a922b6c8f506fa 0x32ac16d82d50cda 0x2e5439687650ada))))) (q (q (q (q (w 0x76477588f510c6 0xb2426a819503ca 0x3342bc83490102 0x2da216dce7d05da) (w 0x33ea2c8c6cb0d4e 0x23743f287ff159e 0x218c4c484250716 0x93403888850386)) (q (w 0x23d440d89851306 0x32ac15585790692 0x38dc2db85828bbb 0x142e2858b948be3) (w 0x3eb40ca85f10eda 0x30a47568a3e8be3 0xfac7af8b2b0b6e 0x3341a48a9d0be2))) (q (q (w 0x7440ee80af05da 0x3401289e28be3 0x185637d8f5f0a62 0x17740e884670be2) (w 0x42ac7458bcd0b22 0x2bc1a48a9d1956 0x20c11382db1cfa 0xd2454e86148bbb)) (q (w 0x17c42334615815e 0x156a233c1d10c2a 0x3d7c2db911b1d5a 0x18543f58467188e) (w 0xd2454e81dd03a2 0x441c2688bcd015e 0x39f42bc83490bba 0x119e041822705b6)))) (q (q (q (w 0x15b44c4842510a1 0xdf473e82ed0af2 0x13461a49107179a 0x1b941a3862102ad) (w 0x24e22b6c7630fea 0x16ec5ff893d0c42 0x177637386e50ac2 0x2c0c47684912079)) (q (w 0x2a941a3815717aa 0x149c2b685dd0ff6 0xef426885272202 0x2f343648f9b0d46) (w 0x5bc14382ab047a 0xf6c62b837d220e 0xbb416d846719fa 0xd2454e82271cfa))) (q (q (w 0x3ad414c42278106 0x26bc1b087670e9e 0x206216dcc5d1206 0x16f43728fcd1d76) (w 0x3efc3108cd90ade 0x208c402880315ba 0x1c443fa8071104a 0x1d9c3b487630f9a)) (q (w 0x36646cd8b7306c2 0x3e6444644679ed2 0x1d2c3b28bd506c6 0x119c7d684d19f62) (w 0x6540f281dd03a2 0x15b61438e6e88cf 0xb6c23383db0462 0xb6e176821706fa))))))) (q (q (q (q (q (q (w 0x25aa233c76d109d 0xe2c426889319b2 0x1d44388846709a2 0x7740e88fad1f62) (w 0x33f4155819503ca 0xc3a233c53b1956 0x20c233831305b6 0xcbc1768333042e)) (q (w 0x89c293853b0692 0x205c15c84d085b7 0x1c4486f446792ce 0x366c5b9835f0ed2) (w 0x2e6423384d11ed2 0x7741d78cfc86bf 0x32ac2c8802a875f 0x85c041835f06fa))) (q (q (w 0x149c29d832f05da 0xebc1a482270666 0x34a4737402b85b6 0xd7e0f28b491e2a) (w 0x119e1ed823118ad 0x119c0e8802b1f59 0xcbc04182db06be 0xae11383490666)) (q (w 0xac6d08bcd061d 0xd24113832f0666 0xd841c589888057 0x1d2c32387652106) (w 0x260410b824d0532 0x36845e68b2885b7 0x394c18b82db1306 0x119c4d981c310c6)))) (q (q (q (w 0x89c19782ed0666 0xac4c288f50692 0x89c5f280830af2 0x2d24189856c85b7) (w 0xd7e1a48cfd07b6 0xb5611882d51cdd 0x25745698bcd0fc1 0xeb44c4850b01a6)) (q (w 0xcbc17680831cde 0x119e47a888510c6 0xef44c08f9b0c8d 0xf542338209046e) (w 0x65416d833305aa 0xd7c0ef884103b2 0xac1a48227065e 0xccc3ad80830af2))) (q (q (w 0x2b941a48227065e 0x15e401582db110a 0x170c4a5402b8106 0xb56293871a844f) (w 0x20c2bc802b1296 0x7447af402b80c2 0xb6e4c78ad280c3 0xd247448e6d1f05)) (q (w 0x39f421a8bc086bf 0x12320e3c2f7038e 0xf5a233c7071156 0x39ba1ebc33f02de) (w 0x13461eb83db05ae 0xeac4c08441183d 0x1a4c6558629051e 0x15e4737830305ae))))) (q (q (q (q (w 0x2bc54981090692 0x18545734441964a 0x32ac170866f08ce 0x1344220816f05ee) (w 0x2bc54986c90bd6 0x15e41a48e7d0666 0x11060158b250c9a 0xbdc577866f16f5)) (q (w 0x310c326832905ea 0x42bc65544678692 0x1c0a233c34908ce 0x19d45e686d50956) (w 0x39bc463828f0f1a 0x2c943268cab17ee 0xb5c79b44d18692 0x119c1a48a9d09a2))) (q (q (w 0x110601580830882 0x39ea233ca090919 0x110416e8b4f179a 0xac335802b0c9a) (w 0x34416b8f8285bb 0xd245148cfd07b6 0x20c0158e6705af 0x20c16e8dcf05ba)) (q (w 0x1106341903885bb 0x2174809803d1a2d 0x28aa01ec1950386 0x124419784d1819a) (w 0xa9422c8d41201e 0x159c01e887f025a 0x193c76a86d91292 0x40041a4894b1242)))) (q (q (q (w 0xb5c0ca866b12b2 0xf61688cab06fa 0x3b5436f81731bfd 0x32ac33590010c9e) (w 0xb44477803d0fd6 0x433201ec02b05ba 0xb74800803d0daa 0x17b4053403d8056)) (q (w 0xd24335803d0412 0xac16e864f05a2 0x123201ec2d51242 0x10c408488ab1e3e) (w 0xe9c112832f0bd6 0x193c0b7900f034e 0xb441a483db14ee 0x29dc3278ed51bfe))) (q (q (w 0x193c54a82d10692 0xae01582dd007a 0x3af4179833f1885 0xc1c79e835e807b) (w 0x3a92053c02b0736 0x15e41a48cab1e5e 0x29c041802b0736 0x3cbc701886c814f)) (q (w 0xb561a48cab21e2 0x325c5b8851705f5 0x372404f8289065a 0x26043f582d5072e) (w 0x36741a48a9d1536 0x301216bc0830af2 0xe546e4832d046e 0x1b5c1a4839706da)))))) (q (q (q (q (q (w 0x15e44a582d705aa 0xb5601580a70106 0xdcc0c482b12199 0x71c14e829b1ec6) (w 0x89479c83951d7e 0xcf404f832d0442 0x2a7406d82d51e76 0x29e01580a70692)) (q (w 0x3afc14d8f6300c1 0x8841128f39072a 0x3cec19e801d065a 0xac1a48a9d01b6) (w 0x79401a4189814e 0x149c0c480db03a2 0xcca01ac02b014e 0xd2473e829b803a))) (q (q (w 0x2b46ce892e8563 0x149c03082270522 0x1b5c17e8f53065e 0x14ec0f281d1006a) (w 0x624041834901b6 0xd601580a70b4e 0x2dc44a88517080d 0x27c197864d1c8a)) (q (w 0xd47918a9d0cd6 0xac5cb83490056 0x3afc53b8c42814f 0x29c5a78f39072a) (w 0xac4791809f1eaa 0xac1a48a9d0cd6 0x1b1434d402b806a 0x8245fb8e45006b)))) (q (q (q (w 0x2e5c36b900105fa 0x251c28b8288814f 0x29c7c189510d7a 0x39145b8900105f2) (w 0xbf436b8b970c9a 0x6e44da8190814f 0x654003880f1bb6 0x9c0128b3e8313)) (q (w 0x3f4140883c8373 0x8d47998a64844f 0xbf436b8b430502 0x2dc211ac3190466) (w 0xa260fc81fd07d6 0xb5636b8f27107a 0x21e433390bd1109 0x89c7e38b7085af))) (q (q (w 0x3c36b80fd0162 0xcd411a874c844f 0x33e211ac2fd065e 0x89c11a90fb0fda) (w 0x20ea113c6d70012 0x61c04480cf021e 0x1c1443f8dd50336 0x25240208747029e)) (q (w 0x27346088479049e 0x1dcc4ac885d0e56 0xe8414682870ee2 0x3ccc1e2826f20b2) (w 0x3c9c70b82b706fa 0x247c45289551212 0x6c2f98d9d0c1e 0x20c58287eb10e6))))) (q (q (q (q (w 0x1b5c1ad802b0fda 0xcdc10b8b97014e 0xbf419a832f0466 0x201200dc235022a) (w 0x206c40788291a1a 0x1040388ddc8083 0x27a40ad88b71f9a 0x1b5c01a40418912)) (q (w 0x6e00d82fd065e 0x1c7c82883371ea5 0x1cac60887711292 0x21fc0cd81870e5a) (w 0xdf4484885d12b2 0xbf41d084f3022a 0x1b5c015820f0746 0x411c2a88040806b))) (q (q (w 0x1b5c60c81b901ea 0x1fac5b883eb05fa 0xb5c5158ae48083 0x12444f4815b11a6) (w 0x54c026851b0912 0x2fc020820501ee 0x30641f586a3069e 0x1fac5fb8b710d36)) (q (w 0xd432a86510106 0x8241be80cd044e 0xe8427981150422 0xac10783a305fa) (w 0x3cc81f40358dae 0xd40a5814f01de 0x83c1d183a109e6 0x89c17e86d70056)))) (q (q (q (w 0x11dc7138a90806b 0x136105831f02de 0x2d0c17e802d01a9 0x40fa06acb430512) (w 0x13406a814b029e 0x1b5c01580ef01e6 0x6c01a822705fa 0x24206ac0a7172e)) (q (w 0x41c085801913d2 0x20c0b18f8f00e2 0x2dc460c865507d6 0x171c3c281fd114e) (w 0x3dc17e86d70056 0x420c6524107844e 0xefc7fd8f330696 0x3dc083814102a6))) (q (q (w 0x6c01a82270056 0x2e5c02680d5014e 0x16fa083c6d705fa 0x1fb43f580831b3a) (w 0x5041df80bf023e 0xd41be80cd0056 0x2e5c02680d5014e 0x39c08a86d705fa)) (q (w 0x20a085c01b020e 0x20bc32a81a10b6a 0x22743d88785114e 0x45408380e70216) (w 0x2e5c11380a70056 0x3541be801b019a 0x85c1a68ca4820f 0x22dc7ce8ca30e92)))))))) (q (q (q (q (w 0x146c24489e902b6 0x1624122410b81ee 0xd2c7fd824316a6 0x1754618810b01ce) (w 0x195c5b8869b1832 0x2d0412e87eb0106 0x91c144804f0026 0x89c01581071686)) (q (w 0x29c00d803506fa 0xbf45cb804d01aa 0xd347c1404d8dae 0x17541a6800a81ab) (w 0x35432887eb0d36 0x3567a982fd0dae 0x352083c6550e35 0xd40268f530632))) (q (q (w 0xd600d8b97014e 0xb5407a8107172d 0x6c01a86d70b52 0xddc6ce8f82809b) (w 0x1fac0a28ffa81ab 0x89c17e86d70082 0x1c72020c0ef01ea 0x251c15b81a11392)) (q (w 0x2554484887f1076 0x3ee41428e470082 0xd341a180d50422 0x3bc19b804d0106) (w 0xb547a980e301ea 0x1d342d48f27022a 0x29c5cb801b006a 0x6e01586d705fa)))) (q (q (q (w 0x53c88b4035a0ce 0x13632786768083 0x3582053c29b0659 0x13206ac3f909b2) (w 0x3d468c404d8bda 0x88c1a680a6820f 0x58e2e983f08217 0x119a121c7eb1aed)) (q (w 0x664407424f8446 0x10e021885710f2 0x1f720ccc0e320d1 0x52c839429b8ca6) (w 0xb7636b85a885af 0x1dd2179c6a70be9 0x193c17c43078db2 0xc6636d885285f3))) (q (q (w 0x2d7219fc6dd1701 0xd043e0435f87fa 0xdb60048fc88683 0x26d21bbc13511a9) (w 0x246ba4397a0f2 0x101e1298e0687e3 0xb52218c64b1fe1 0x173c52742d585ba)) (w 0x15b61ff8c128aa3 0x2c8c1e315f9 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3874275668825586860071),(1,76170370379994962885828640),(2,1982578),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,16308985934),(14,12550824087),(21,1581134),(22,1058448728715944075),(24,1094496220117393614),(26,14362828878),(28,64987068548196707719053447),(30,1139516821147656366),(31,20771479611373918284407259527203119136),(32,120409073901703),(33,864778000343892001),(38,1085481871218172073),(41,71032804631083553853554823),(42,14362001441),(46,53199119393185895722131595),(47,75566276427603069115891869),(48,8301904116418201403526),(49,8633859946850014077069),(54,130853696258094),(55,132503030833198),(65,1425454),(67,7637740264971633303691),(73,1071953479746576401),(75,129205167055017),(79,1135032462973755564),(80,878307482668359705),(82,117660630597718),(83,12550865062),(84,1089973376284745897),(85,129207314800841),(92,63475173277808086433841299),(93,7674777890849062830215),(94,41543283795781435821396075209481748619),(95,864778000343957537),(96,309519165923766780676683456544),(97,990912328102273183),(98,55616380669045303061651592),(99,73751411801025943633633427),(101,1585335794821455904),(104,1085473625753428145),(106,76472970792329437045604506),(109,12953542816),(110,87421443252359),(112,12765709902292852555850),(114,15772377263),(117,16779190318),(124,1058459723630895255),(125,619043470298793803329509327002),(126,1126002722589565075),(128,106113543676043),(129,131953946124400),(130,15369765078),(131,1071982070069846151),(133,12550742151),(134,1062978719843836079),(136,8965991419316360437898),(137,619041052373507220360624717962),(139,13023694080804202479633),(141,58034269075629479643529248),(142,619043469044415206317259726982),(143,139104530219195),(144,118208171548817),(147,122407096840658888262115334),(149,8412728729037172129949),(151,5111746643766496111482519551737903),(152,11843291631065303212058),(153,137455127355423),(171,15705227370),(172,539802914745270832857835733131),(173,8412728724089973891266),(175,981886983952621703),(177,130304208887976),(183,12685058214),(185,133605831164085),(187,8264866511433774588048),(188,1026944423119003793),(189,37222846487516248237786056321920041104),(192,1085498367919202480),(196,67706930096736108137676833),(197,72846193360510444545245341),(198,8855419053355559501905),(203,458071970269077539887304269856),(204,84122774093854),(209,75566829717335840614752390),(211,15570804917),(220,133604018970759),(227,133606770483381),(229,123705729687702),(233,1008911880251736097),(234,111225787599529899735916561),(237,963857191340261455),(241,9224362949183415115915),(247,2089335797133173826439968242941962),(248,7018308004812538888719964559761467),(249,34458075442046894512341010),(250,113259362172975),(251,873790146729820294),(252,873792345753075846),(253,873796743799586950),(254,124804368777350),(255,155186539809360769894013406616960666820642),(256,14905419600110310195234),(257,873791246241448070),(258,873793445264703622),(259,873797843311214726),(266,107214464712872),(269,7932964744539193704592),(270,1324083581899038726),(271,8412728728487013326993),(275,133606703325331),(277,50180425894265383641185104880162127906),(278,41543202663664421016295617641596403846),(282,133603213394070),(288,71939498856165342952390824),(289,1094503367010082994),(290,68916298863401135718416518),(292,8966167082795464589490),(295,8781587041619371417735),(301,130855776919750),(306,619041959436878880846095171756),(307,1053944579064430763),(308,1053937981860438154),(309,1053944578930204810),(310,1053944579064422538),(312,1071974372951154827),(313,68009678276660909224493103),(315,7383693401798483610300883088785451),(316,8855446047466539458593),(317,968387181260488851),(318,7896138804888224227462),(319,68917073685218818488737937),(324,8965959886971203567750),(328,963857191877664907),(331,11584825526706122383386),(333,1058470171944280203),(337,72543814259587258091184289),(344,12953542822),(352,2271877479334687806636249575604240),(356,869296993805262993),(362,1094478076094636166),(363,842260551895662620),(365,626469900833914210405741609128),(366,133603280773259),(367,8892357563211104788625),(369,8855419042361449373723),(370,968376734893449369),(371,1080969475564880016),(372,1071971074416271499),(376,13355901062),(377,139104530219218),(380,1094507216642728117),(381,123159664451680),(384,16912449651),(385,1089973376486105234),(386,1008911880251703329),(387,1058466323049865370),(389,109412398870107956041179215),(390,995409880751325339),(391,9298249016213182505127),(396,1058449279075737739),(398,118208238706823),(400,304929226564942218855117852717004932661280),(403,8965959894119975575703),(405,8966104026349407748235),(414,8412584595156324704406),(415,986391685037965471),(416,12147957907),(418,1067482316853862573),(419,16107880560),(424,29319845736432572427624479),(425,626473226597592429928820367554),(426,12765583798203610259485),(427,1022419930287661190),(428,1008893187613794337),(430,7932942225991166812295),(431,9335147007963584798933),(436,106114953085096),(438,118210050769043),(443,87421711704209),(457,76473524235190092426657943),(459,716157563036729368),(460,14362574876),(468,106692315775975040398090319),(471,139103321989277),(476,1135012671898730652),(477,106115422879917),(481,7362824205291480153206371719323709),(486,41875550224951558102990071812973871160),(487,9335178535360133439629),(489,120407261962387),(491,106115020144800),(503,309519165923789306921090285597),(504,120410953334931),(506,927847086958968896),(509,125909115519128),(515,132502896615563),(517,37782879876059936313434141),(518,16617114724944771795730637837180223498),(519,48060594291948071934803992),(520,1292583126337929242),(521,8117553796212875042955),(523,72846193301955953479401607),(526,968389382431228038),(527,7896143326083057836171),(528,9335147001362890719400),(530,9298240005718076661856),(531,619041959141658907628417859738),(533,8597146622480107257990),(534,109412682498185),(536,9224457533572286881962),(537,76473413365551373726654633),(540,128103306305670),(543,995415378242396298),(544,940872213031940002235445379123),(545,792357796324581012256233742368),(556,596759038692817004960511549608),(557,1053955576194228362),(558,1053962173263995018),(559,1053962173398212746),(562,71939720307181064159592619),(563,8781587041619371425959),(565,1558330689396105298),(571,137455330025667),(572,11142342363015744405542),(576,455589439917763151975300726815),(577,12322906976431257542726),(587,968376734893449351),(588,309517351981630540618521722909),(591,309519165923708233881460408337),(596,8412728722440572125337),(599,113813011087535),(600,132506990534857),(605,9335178504019824165018),(606,9335178533160976089269),(608,7158178969948368552070),(609,1071959527396843665),(612,71938761044961282944499851),(613,873792346625597578),(616,45640528773177699329105946),(618,869296993805271185),(619,12470512451469814947858),(622,68917073721254765286047891),(629,981902380739747986),(630,1089988771796639890),(631,1089990970819895442),(632,1089990970954113170),(633,623997344747949569275357003930),(635,1135020364116910111),(636,8781636581767242678411),(637,97318390079534),(639,14429708321),(640,1103511116020621519),(644,1134992872366907451),(645,37781108803955435071840278),(646,465519862336850895076083253388),(648,1080965077786845352),(657,1026938926232256665),(662,3579082717203525926944),(665,1288114715712815135),(670,125358017364121),(673,130853696225326),(680,1139544311757283542),(686,129360597014753848078868506),(694,76473561196237182729822402),(700,12952805423),(701,8412728729038447247554),(705,619036518643388704525888225426),(706,8412710713539151020189),(710,139104530211037),(711,1135009922448482455),(712,9224426000128558121099),(713,1982551),(714,8634058098081557733406),(715,9335079443521531822237),(716,132506252435663),(718,1139544312495087785),(719,1013415479879106593),(720,1585329197751205905),(721,9298172442926029996188),(725,1071985915675910289),(729,16175161531),(736,932347939015483531),(738,1982691),(739,125903880405126),(740,619038936716429399463579328666),(741,1094503915020599393),(756,1585329197751590944),(759,626471110460881253114662166680),(765,199027308986435),(769,1053939631262097546),(770,11677589535),(773,130305752514731),(774,76473192157764120009621708),(779,9298240006266692165771),(786,132503836156077),(787,27808651491859996669722653),(790,75566276427611317466275994),(793,139104530219189),(796,3579078222949680152605),(801,1135039063399415980),(802,1130537113307701449),(803,1982567),(804,623997346519066714172260974762),(813,1589869078779486234),(815,68917073743775511530954897),(816,9335147000265929572564),(817,9298239982621621100591),(818,9298167939323516395550),(821,16980517057),(822,1094475876534681768),(825,107212048482320),(839,1008911879848984609),(842,1099011914909573335),(843,968389382431506582),(855,8412728721340187779217),(856,626470505776502419528648728721),(859,98967590600819),(863,224308023312470),(886,264946977058585753522872246294),(887,12483190842),(889,16980467758),(892,86446239720617418101612566),(895,14351864145614343323654),(896,1071974372951539846),(899,1089973375546417287),(900,14942159955973048975366),(901,15089733908562725388294),(902,15089887040847405711394),(903,279807093454649707523289243680),(904,3514655),(905,3547451),(906,309519165923766794971811274812),(907,619041959436878880848242942158),(910,10551929459065653248025),(912,3547417),(913,621516630036151136766173765832),(916,3547421),(917,3383583),(921,102815075917963),(922,3547423),(923,95668115996751),(924,27808651491857247890653213),(925,107212987555887),(926,1126033512673509523),(927,9298140900131283918875),(928,1058466873409659027),(932,19647258394225192691089440),(934,133603280773274),(937,3547439),(938,470970237928200221631537325737655631298570),(939,1080950781652107311),(940,14647165200672710262850),(943,526983834202693650),(945,3383611),(946,3416379),(949,1134986279256449055),(951,80273610948675),(957,3547457),(958,11806208973589243486237),(959,16108036277),(960,9298258024515707027640),(961,80273610948709),(962,711649014735487006),(963,15052993570294320398402),(964,9335133469124001595504),(965,80273610948710),(967,1080967826767257767),(969,34156139369251542462447686),(971,3481935),(972,7707909931336695836263705259753531),(973,9224358432388037197980),(975,3383639),(978,2842945),(979,1876055),(981,3514715),(983,1139548160987381938),(984,1080944184179867760),(988,75566276427615165891543194),(989,986403780672577675),(991,702641815480746012),(993,3383655),(994,29319845686888028321480733),(995,626473225306158197038409457805),(996,2974017),(997,3416427),(998,3481963),(1001,86871083106383),(1003,8153897765481631580192),(1004,1053922586415644778),(1007,1139543212648267957),(1011,1080977169931051089),(1013,1917155),(1014,16040878255),(1015,1058466873409683663),(1016,460561452940104994336547504170),(1017,264946977058590268120166260767),(1019,1558361475654434842),(1020,11585118278274758623261),(1022,9224430507025914781835),(1024,3383659),(1028,16980533486),(1029,9335147001365508317378),(1043,5071191731404422082588666576257163),(1047,684627416971264024),(1048,1071987017402409165),(1049,14429708315),(1061,84122774093910),(1064,1418702609883955260),(1071,8892402625598476271792),(1072,9003105606936875671730),(1076,106693237896980102620905498),(1081,11678310537),(1082,8892357580805304344770),(1096,8265006121920630620221),(1100,837749804301860922),(1102,864771402066083904),(1104,1026919683100868776),(1105,1071971074416681099),(1107,927821796849270862),(1108,1031447472856350753),(1111,981864992377716826),(1113,1008886590141939808),(1114,309520072249192106574746091552),(1115,1080969473349263407),(1117,1085498366912733360),(1118,8855301932278463569979),(1119,7464550728467797728603775821422622),(1121,1080987069696835665),(1122,67706930240863943483523105),(1125,1135006073687965820),(1126,125359158288584),(1127,15975290227836303171606),(1129,9298167922280885215325),(1131,105563720744993),(1132,27808651527886044909617183),(1133,16309403867),(1136,932357836365152397),(1137,1094503916765667467),(1139,118209849499795),(1176,64986847070169280325091375),(1199,9039985566143269421200),(1201,708166386865487349836331925536),(1225,1008889889078911009),(1230,16980492475),(1242,87421308977176),(1243,12322934001327489499206),(1244,125358554357963),(1245,130855776895177),(1246,79171682689055),(1247,2629919),(1249,10551947470165694996502),(1250,129206509478033),(1251,1589867979603378208),(1253,8264979067335235330075),(1254,3383599),(1256,981886980193509403),(1257,122407096840666035289055259),(1258,1080943082252017745),(1259,8855148803293056737310),(1261,86871083106351),(1262,34156139261156903793066016),(1263,129360597014754399646646298),(1264,1071974922707353735),(1267,9335079443522806939842),(1268,8412670175645416308881),(1269,129205167055014),(1270,11806425149669892284448),(1271,8855419025868775497821),(1273,10738720915),(1274,67705232969259177191153689),(1276,123159665287320),(1277,8965991420966902775942),(1278,123705729663121),(1279,1026942225505460374),(1280,14429708442),(1281,1135039612953682121),(1282,1130536013192077488),(1283,109962371203209),(1284,109413085282471),(1287,1139548161054187691),(1288,2170378777931900061016850704842769),(1292,3121505),(1294,1049461872842670232),(1295,963850593868234838),(1296,3514721),(1297,2892097),(1298,1445708812874547232),(1299,116009685147786),(1300,132504104542368),(1301,29319845686869884500394006),(1303,3383643),(1304,279806791223248854758038175773),(1305,2842939),(1306,2580767),(1307,309519165923766794971609792538),(1308,1134987379708313724),(1309,76169447916704787734986908),(1312,1139531116141191322),(1314,878304192523108507),(1316,623994626214566603730171035842),(1317,137453719216323),(1320,837755299443515453),(1323,76472970792326687528386754),(1324,2892119),(1325,3416445),(1327,14315123807345938333762),(1328,139105000005820),(1329,13087531094),(1331,137455262802098),(1333,120409073901718),(1334,968356393055764614),(1335,102815008735371),(1336,14430003350),(1337,16778911919),(1338,14429716639),(1339,1085473625686343855),(1340,139104530219186),(1342,986406526632845459),(1343,3383631),(1344,2892111),(1345,3416411),(1348,117661167575174),(1349,9335137998015148163266),(1351,1071959527463968907),(1352,95668787273862),(1353,1130538209128112274),(1354,130854837149865),(1355,16242098279),(1356,837756402579324955),(1358,1876152),(1359,102816686530707),(1360,9003020035797189853336),(1361,8855509135251094421648),(1362,3481969),(1363,1135030266030686301),(1365,1932106369059119136),(1366,1080987070167130256),(1367,118210050646150),(1368,11806208971939372072977),(1369,34156139382775536758947882),(1370,1071974922774503559),(1373,94904624852840169098043423),(1374,1135037413930401964),(1375,1126002723596443802),(1376,132505044066449),(1377,623968930305139101836910133274),(1378,19647258443769736931311642),(1379,134156727894203),(1381,58034343015764449656094784),(1382,1071971074416238727),(1384,8781704123664878059658),(1385,8929061902373264670888),(1387,76171218835662161023672476),(1388,87421711687819),(1389,118210050646163),(1391,1715904447336824858),(1392,9224444022773874122891),(1393,129207314800838),(1395,1008893187614048303),(1396,130854568714413),(1398,109411771653779054783848495),(1399,15570739350),(1401,137453651910810),(1402,106390084321065885076029457),(1403,1080959577744744497),(1404,1080943079768596527),(1405,14020088508102268911676),(1407,16779190507),(1408,1094495120404332698),(1409,13577366650333239574576),(1411,7084252354570109820987),(1412,118211594215559),(1413,8412710711340798935190),(1414,125359158337730),(1415,114363102478511),(1416,936862535503896711),(1418,133605831172309),(1419,120407194779795),(1420,8855301946026721869968),(1421,927847086018789423),(1423,8966131050149953765570),(1424,113811198918822),(1426,16779190479),(1427,968389382498336903),(1428,9298249016213316763828),(1429,125359426732226),(1430,129206979256459),(1431,7084387452663326171179),(1432,1026942225236975816),(1434,97868213043334),(1435,34458075464564892649193495),(1437,1071977121797759181),(1438,120407261962379),(1439,133603213492374),(1440,1094503914617913483),(1441,133603213525146),(1444,106114214789265),(1445,54408192786748712834834463),(1448,123705729695889),(1449,9039899997201130422428),(1450,3023201),(1451,1126033512673812693),(1455,118211594494102),(1456,995408229403074696),(1458,932346289680801930),(1462,1126020317460406426),(1463,10551929440923711389721),(1464,133605831098555),(1467,1292566082363932698),(1471,11806479192865420607517),(1473,16175194158),(1474,13356005721448725102666),(1475,4612122900030191558685),(1478,15348200029416728420384),(1481,3579028655864109285398),(1483,16309403835),(1485,1139544862452711644),(1486,12765709902292852490266),(1487,113811198918825),(1488,14020354227077420752956),(1490,3579082731498653351962),(1491,76473782534648069174714573),(1492,702645114417717281),(1493,72846562236837976755011757),(1494,13577312604388663763017),(1495,102815075917981),(1496,120409476554909),(1497,120407194837137),(1498,9335178535360200933549),(1500,3579028681705518579744),(1503,97318457368710),(1504,131957033336999),(1507,563003284097794077),(1508,11342651527),(1509,16309403883),(1510,16309379279),(1511,16779141327),(1512,309517654212968340240143351840),(1514,11585037196439035723823),(1515,111225344855148633803726895),(1516,10738720921),(1517,986406526565703814),(1518,8892402616800571138193),(1524,1139544312495145137),(1526,137455262646453),(1527,13356171399),(1529,137455262777525),(1530,1134993975838105647),(1531,101167016558760),(1532,1562802403186180128),(1534,139104530301148),(1535,1026944424126046402),(1537,9224430503728185491661),(1538,1135040162575163572),(1539,16309428459),(1540,10671538203),(1541,1089973376754507945),(1542,130853629141137),(1543,1585320400517603353),(1544,8458383848191200402402401539301402),(1547,932357836364963985),(1550,76473782561672416254984396),(1552,4612172457219889520669),(1553,87971601817739),(1554,124805241299082),(1555,309514329630138468605683433497),(1556,14631461015),(1557,75566866831521262576779476),(1559,282280554205720108030715330578),(1560,1026919682631098536),(1561,76473782548160516921622733),(1562,8458383848191200402402953375744026),(1564,981886983818403975),(1565,133603012108435),(1566,1139540462862344379),(1567,6494033124652764766344),(1568,4169432588351288246304),(1569,101167016583342),(1570,14429864089),(1572,1135040162575089844),(1573,8892393620597372199057),(1574,9261229409685554659462),(1575,8781614063769106317451),(1576,19647258430245742634549270),(1577,76171182131347190535807180),(1578,10738720903),(1580,1445724207648178236),(1581,111225787599529900205940815),(1582,9298212957725321977899),(1583,5132068672287698587442025701376194),(1585,235851754373152),(1586,34155991687204313848217632),(1587,14020088509201847386163),(1589,626473226450018471840713294012),(1591,1715904447336759322),(1592,544757697290793403921059741836),(1593,75566645439072129009819853),(1594,3579082717203525926941),(1596,11806353092076122865689),(1597,14020088509751939129436),(1598,1558361475721682970),(1600,1126030213669077197),(1601,8458383848189244921429798760701983),(1604,1085473625417711761),(1607,8966104026352293486731),(1608,6368958896100940945220405467365416),(1609,1139516821147566234),(1610,3579082717203458818077),(1611,9298249016213182513319),(1612,8412508015268746895499),(1613,1058449279075721355),(1614,864770297587687455),(1616,8892357587952868016288),(1617,864777999537930287),(1618,133603213639846),(1619,1126033512673747154),(1621,12953551024),(1622,87421711761553),(1623,37782916796570231252451357),(1624,9335178535360469369037),(1625,1089973375546343570),(1626,8966144560948835467414),(1627,125358755643586),(1629,11806479192865622130720),(1630,1094495670428213395),(1631,11806479192865622065184),(1632,16980443317),(1634,8892402621749313159344),(1635,10671538209),(1637,1044951124510441651),(1638,9335178535360469106861),(1639,37782510941170765541015584),(1640,16980517099),(1641,8855491084563197567006),(1642,76473524235172498428592285),(1645,1094477526137684136),(1646,70730204191756075540758662),(1647,1445717610041507888),(1648,137454323122290),(1649,1085495614979235974),(1650,8855387517168890831015),(1651,15772377295),(1652,129207314809039),(1654,1008923428546789520),(1655,1139544862318485724),(1656,554655475059841308543908249744),(1659,1126033512673763541),(1660,1094477525466398854),(1662,12953551008),(1663,133055538421906),(1664,8744783628215627874498),(1665,111611974123661),(1668,118208171556999),(1669,75565021909394468753326214),(1673,309514329630138468605683433504),(1674,14020088505352482938909),(1676,8781677118012179792007),(1679,123615100291544634567647238),(1681,37781330205425513064038426),(1682,11806208973589042167833),(1683,1126002723327918234),(1685,137455262777557),(1687,132502896590993),(1688,309514329630138468605683425297),(1689,87421510426771),(1690,119861130453138),(1691,76473782552654218662404242),(1692,34458075581661781965504552),(1693,1126020867820175507),(1695,1085498363825406097),(1696,1085496716772638891),(1697,123705729720474),(1698,123707608785053),(1699,71939720325195463474405514),(1700,3579082731498653696032),(1701,71032730812578761746538634),(1702,1013430876330262673),(1703,539806844639790440920661590166),(1705,133605830910133),(1706,869295894964723857),(1707,9224218816400804126867),(1709,226505905635360),(1710,94905289007702009469853725),(1711,968388282987135111),(1713,133605831172243),(1716,1071974922707353801),(1717,8892357580805304238225),(1718,19647258443765338347929626),(1720,873796744135131270),(1721,8781704123664878059675),(1723,1094498968963571890),(1724,1094498968963571893),(1726,309519165923712737481087778833),(1728,8781523973630522900614),(1729,13893132463),(1731,11806208973588706598929),(1732,968391031765778567),(1733,1135039063399309484),(1734,968361891486474387),(1736,8929061896873693036678),(1737,9261233907786281304210),(1738,309519165923789295375412863002),(1739,127555698335923),(1742,15772278971),(1743,72544330835984662687989904),(1744,16980467919),(1745,1008885487811289135),(1747,9298140883638609731611),(1748,1067464173972308107),(1750,8670987648569556943002),(1751,1135039063399170237),(1752,96718677547955175890878481),(1753,1139531115805270173),(1754,87421308977238),(1755,75566792936451978873495691),(1756,87421510303830),(1757,873799493921005706),(1758,1089992620221554834),(1759,1126034063570583730),(1763,14362927238),(1764,1008905284121591904),(1765,9224444022773874532522),(1766,837756401773830202),(1769,16040943662),(1771,1008893184392683567),(1773,1008911880251637793),(1775,14362591262),(1776,7600896314770914394139),(1777,240188176272882659873069162527),(1778,1585335794820972573),(1779,113261375897744),(1780,864777995175854127),(1781,927847086958313519),(1784,8412584591307564245127),(1785,564559297937638673671957897362),(1786,70729134154481968390389898),(1788,986391134678106271),(1789,71939498793112749145948328),(1792,1013423729169260689),(1793,1135040159957786793),(1794,864790096045736000),(1795,132502896615594),(1796,97868280176775),(1797,129205167063215),(1798,1085464278964977830),(1799,104879849167558158858846234),(1800,132502963740838),(1801,7084391984856363483200),(1802,9224443996382172651674),(1804,995415378779332754),(1805,783714306764202118),(1806,8781487944835316105354),(1808,75566645439072128539639947),(1809,118209446469678),(1810,619041959436878880848242917580),(1812,113811266068650),(1813,101716973633686),(1814,927843787483856943),(1815,1126033512673722553),(1816,118209446797447),(1818,8966086007002491936902),(1820,75566497788544600430035082),(1821,968361340858089606),(1822,1026940575969542290),(1824,37222846487516248348453008865515143308),(1826,16175194339),(1827,139104530301116),(1829,7195099482442733838508),(1830,8412728724089973784721),(1831,8892141388779454971934),(1832,10604142622),(1833,134156526223527),(1834,981870487519322139),(1835,873801144060690566),(1836,12987016787981905813536),(1837,16309379247),(1838,1139516821147680944),(1842,16241639454),(1845,12765628834750780792858),(1846,139104328523944),(1848,129204428857483),(1849,9298140884736309698590),(1851,8043694749126906568850),(1853,9298244511517398925481),(1854,12953469094),(1855,1080943082251624495),(1856,106114617516192),(1857,134704335896755),(1858,9298212923638247186507),(1859,675620217716523094),(1860,1139516820946280621),(1861,1089973376754548902),(1862,96768768655403),(1863,16980467887),(1865,15033327712),(1866,96768768688297),(1868,79171682951199),(1871,1080977167783026705),(1872,8781704141259211874442),(1873,1080994218401956011),(1874,16242180192),(1876,15772115119),(1877,8929061897423448850567),(1878,837756402579759239),(1879,12482961466),(1880,91819959640199),(1881,279807093454708262015361998880),(1883,71939757263726204841115802),(1884,235851754471456),(1886,139101174407344),(1889,8781677098768646135980),(1890,601696894136758918143689146432),(1891,1058460275534545071),(1892,869295894897729693),(1894,34156139369260889183739936),(1895,9039994569494434668694),(1896,968387179649744979),(1898,132507124932784),(1899,11843372707404541820988),(1900,37783101309056312685330464),(1901,87971601817747),(1902,1094495670428688586),(1905,104576695564622343550132250),(1906,134156526223510),(1907,7084265882967285121088),(1908,7084252339176946802713),(1909,7121168378859754864656),(1910,8412728721890547925152),(1911,101165808476307),(1912,1089977225179422889),(1914,15973605571),(1915,7158165459148681134218),(1916,8781523973631395422346),(1920,92369178402950),(1921,67706967066797543782998047),(1922,9298140877039728304144),(1926,86444025976190899132301334),(1927,8265010628267090763823),(1929,37783101309056309732311057),(1931,12765628834200420999194),(1932,13355924648408021327914),(1933,9298023757610624966720),(1936,589328374592853540312551121063),(1937,132504104689837),(1939,133603280773290),(1945,124806650757288),(1946,1026923531391565992),(1947,1026919682631073959),(1949,869297544769167533),(1952,133605092688019),(1953,73451025178174335816687755),(1954,309519165923789313519502458912),(1955,309519165923789306371401580573),(1956,1012654900665982928595003260938),(1958,842272647530389643),(1959,9224462037722743783594),(1961,133603213639815),(1962,8412557571908487667847),(1963,1139544861982556347),(1966,130853696299143),(1967,1013396787711590534),(1970,1657454962584387632),(1971,9224430507025579237546),(1973,16174669993),(1974,118209849475219),(1978,15235227820),(1980,1094495120404078731),(1982,810742502202212376),(1984,9298239962829606625341),(1985,927840490828922958),(1987,80273610948723),(1988,133050705985670),(1989,101167217819795),(1990,14630674522),(1991,873799492578656390),(1997,139104530268344),(1998,1008893188151312417),(1999,8265123242997524987979),(2000,810742502202146832),(2001,837748700830187567),(2002,15704416362),(2004,98967590600806),(2005,5111786262684194522481567974113414),(2006,837756401773658159),(2007,1053929183887835183),(2011,1008919572671488031),(2012,1094503914685292717),(2013,1008919575893114927),(2014,11806425149670160719904),(2015,109412398870107956040917039),(2016,711652310853885985),(2017,279803768724178326555694850080),(2022,963857191340261423),(2025,101166211080327),(2029,981863889644150815),(2030,123315045737123898500644930),(2031,29319845736439718850330655),(2032,309514329630133965006056054801),(2033,927843789497942074),(2034,1071977121797759115),(2035,117570471193471488694116358),(2037,837748699420811295),(2038,927843781712404511),(2039,16779141295),(2042,101167016509487),(2043,9664389136),(2044,1071971074416402571),(2045,75566829861467523177136274),(2046,63145348290970494991996903881989120026),(2048,16779190447),(2049,14631485530),(2050,106115020087453),(2051,1067482319001608397),(2052,13825138766),(2053,4612208489316584226848),(2054,309514329630138465305336471574),(2055,1085473625216540847),(2056,113255536517151),(2058,106696485019333034512883738),(2059,16108036264),(2060,12765583798204147130397),(2061,15033172055),(2062,11584825526706189361181),(2065,139104530170044),(2067,10671562897),(2068,75566276427611317466275979),(2069,129357461045743320324898842),(2070,932341339932147846),(2071,14362476560),(2072,5132014196578408429393584810639514),(2074,1026944424931451074),(2075,106115490029728),(2076,14020088509750865256508),(2077,1026944424931246237),(2078,8412728721889943617693),(2080,8929174493463057711238),(2081,14942159963120948469778),(2082,1085497268340654256),(2083,981871590655615111),(2084,1085491220019667089),(2086,792357796324418850233786949664),(2089,8707655931444491026493),(2090,37782510941182860168790047),(2092,1139544312159625389),(2093,15034138720),(2094,176478126473248),(2095,1445717609303105568),(2096,9224444022772263690413),(2097,62871558931740610635374731),(2098,702640713217089569),(2099,1982678),(2101,6973711525362110013470),(2102,8855491110951476633678),(2103,1134986279256711215),(2104,1135020365459718191),(2106,13614206068893428342816),(2111,9298212975316300472413),(2113,1139544312495145127),(2115,113813011087441),(2117,14362869824),(2118,8043645193034236928064),(2120,8892267487367984668808),(2121,1026919682966642856),(2122,1049464069583937707),(2126,79171682951215),(2127,864777996719628321),(2128,10551974491763392094230),(2130,619043470298928926162072993960),(2132,8855491099955487432747),(2134,1008893187614048335),(2136,856725237389638869256136818714),(2137,8892402629995583348912),(2139,58034269170230913495998497),(2140,8855301930079440609313),(2142,711652310518341665),(2143,12885614656),(2148,7674638261116592070796),(2149,711654513232846881),(2150,16242032718),(2152,16241918016),(2153,132505044336838),(2154,16107069552),(2158,9298086840441269624910),(2160,73148055835488382084071558),(2162,1126033512673427603),(2164,1139544312495145110),(2165,72846562308897770688790722),(2166,106114214764689),(2167,139104395944111),(2170,9335151509363249029277),(2171,1085498913782415494),(2173,1126033512673271955),(2174,8892258491165993844880),(2175,118208171581585),(2176,16913186940),(2178,8855139800492855271457),(2181,864776900026572833),(2183,1085487920612253835),(2185,8966144560948835467411),(2186,557138910998504083376164716682),(2187,10671571079),(2188,11585361481450796834863),(2189,1026944424797135051),(2190,986402681496641734),(2191,8634008573885262413959),(2192,8929206034605582499975),(2193,120407194779787),(2194,9224214307853374275723),(2195,71939498851661743324987531),(2196,4462655056206179551408873255616652),(2197,1126033512673763475),(2198,42041906573286160752572356886630072476),(2199,120410952949894),(2200,118211661258899),(2201,132507124932816),(2202,104876713198547078530416663),(2211,954879131560116373),(2213,5132068672590077647826769537515724),(2214,309512818472836928721450778650),(2215,8855301943827094438029),(2216,69291121041790809157195973726378098714),(2217,8781704123664273850414),(2218,5111761502069282085085689812615227),(2221,12765561280206010277919),(2222,27808651527885493341773846),(2231,15237492540627860709402)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576109 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68a08ec6d70239 0x1b5c07d41a38dae 0x12662b7849881f7 0x17a27cc65509f1) (w 0x78413f405f8dba 0x4361a2810c83c3 0x17213fced510bd 0x36c26a405d8412)) (q (w 0x35620080d4868b 0x2a5a26aca6118d5 0x8fc78045a98cf6 0x16d60048e1a847f) (w 0x452a1f3c3e72061 0x85412045bf8d9a 0x90632a8d46842b 0x11622e1c651104d))) (q (q (w 0xbdc43044598c96 0x2f664d80bc8bbb 0x14a124c6c70491 0x17343aa4053801a) (w 0xbc601282f08be3 0x12dc24481cf0322 0x10c636c84308beb 0x36da1f9c3f30ad9)) (q (w 0x1b64089456d8dba 0x16fe32585be8227 0x9f22e1c0130b85 0x3b413d427d800e) (w 0x177635585dc84f7 0x117205ec3190179 0x15fc823431988da 0x18560a991248c1f)))) (q (q (q (w 0x122a314c9e91569 0x3baa315c9bb1a02 0xc45cd466780fe 0x19be2ea85d31332) (w 0x10ce10583490865 0xfcc13582a10cad 0x3d7c59580071012 0x2bc36586a708ee)) (q (w 0x11fc73e83331d16 0x7441a48a9d0056 0x1a0e65583ad1d7a 0x42421a83930a7d) (w 0x1b2c7cd8d2b0666 0xda477882210fd6 0xd2454e8e891d1e 0x1b2c35384768727))) (q (q (w 0x394c1eb43938726 0xf6c1438369063e 0x44221accfd0692 0x4272088c3491846) (w 0x3f32346c02b0d7a 0x2d2434689250222 0x82c74080831476 0x149c1a483db1c06)) (q (w 0xaa088c0db086a 0x1af43e941db83b6 0xac0f281d103b6 0x32aa088c1110a4e) (w 0x1cc01541db877a 0x32ac1ca8368886b 0x89c5cb43958776 0xda41108de68777))))) (q (q (q (q (w 0xeb40e881e50d06 0x32ac1ed8ebd1cba 0xac23f81110692 0xda47448ad28d07) (w 0xd245f484331cda 0x2efc30786f68867 0x424c744828b1926 0x8c40e886b306d2)) (q (w 0x36c1cd86d11ca6 0x2a743418433014e 0x44608883af0692 0xf6c04185791e1d) (w 0xebe01583490222 0xda41d783931815 0xf6c75e8e5d075a 0xe4e08883491956))) (q (q (w 0x153c21f43ad8866 0x30f432b8f4f017a 0xda46498f270516 0x1bf414e803d2126) (w 0x29c1cd86d10462 0xac23f8393075a 0xbea01ec349153a 0x282434883290a3a)) (q (w 0x83c1048c9717ee 0xf404185791302 0x2f61a48e530222 0xd245fb866d061d) (w 0x3c0c1de4393807a 0x22cc61d88850776 0x88c64b8cab07b6 0x2f41c9820b0462)))) (q (q (q (w 0x20c2bc83490056 0x375a05ec111007a 0xd2401580bd1b76 0x4440418579125a) (w 0x3fbc5498780817b 0x2f401e86531796 0x39f419980af0562 0x3bc428843938692)) (q (w 0x2f401e83491652 0x32aa1d6c2b11cfa 0xe4c6f883af9bea 0x71c1588349153a) (w 0xeba1c9c0bd075a 0xb0c72542b18562 0xe4c72d8f8f0562 0xccc05783ad038e))) (q (q (w 0x2be05e83491cfa 0xfba158c3490e79 0x1f6444c87bf0936 0xac44598a390f62) (w 0x32ac0ca8ae90df6 0x3b241618f3b1476 0xd2401581c706d2 0x2bc1128221007a)) (q (w 0xac605e81110fd6 0x1ec43ec8f130031 0x419a1c9c8b31472 0xb3c1c983ad9eda) (w 0x33f41ea81950556 0xac464b830f063e 0x4441a48e53007a 0xac605e80af044a)))))) (q (q (q (q (q (w 0x2f2c01e830f0759 0xd2405782b10ca6 0x2f2c1128f89017a 0x2f405782b10ca6) (w 0x419c0798d4e815f 0x11fc5948cff200a 0x3c01e83490056 0x339420e40bd815e)) (q (w 0x3cc158c32f0666 0x1c1a4802b08fe 0x396c4b24393815e 0x23c42bc8a310106) (w 0xeb6088802b12ba 0x28c40418e5b133d 0x1af44c088fb0af2 0xd1c088802b075a))) (q (q (w 0xeb40808398875b 0x2f41c980af2006 0x23ec35e88f0817b 0x55c1f791008203) (w 0x419c1a383991cb6 0x15e43f380830202 0xe4c015847f007a 0x2ec41c9811120b6)) (q (w 0x44485640bd817a 0x33c2080c0bd0056 0x37cc07384030b12 0x33dc20e852b0b22) (w 0x71c36a84e31aee 0xd2454e802b08fe 0x3c00980070222 0xac20e3c7eb015e)))) (q (q (q (w 0x1c1a4802b08fe 0x71c40b42b1815e 0x20c05e86470d7a 0x39441081010af2) (w 0xe4e08085790106 0x3f7c06682b1102d 0xe4c40c8f05201a 0x11fc3f384351052)) (q (w 0xac601e81010056 0x22fc44685d90905 0x191c53f8aa50b96 0x220c2d787b30f6e) (w 0xf4015847f1ce6 0x172c0e388808727 0x15e404186470d7a 0xac444583931116))) (q (q (w 0x11fc08087e7017a 0x2f40158dcd0056 0x40639b802a817b 0x8841b48f4d02ed) (w 0x40412e833d1e76 0x44406d80af153a 0x4061a480bd014e 0x8841b983d10729)) (q (w 0xf4537825d0b1e 0x52c06d8349014e 0x2d0432b4177815e 0x5dc4af8c97172e) (w 0x29c72981010296 0xd24015847f017a 0x199a05ec0af007a 0x20401580830af2))))) (q (q (q (q (w 0x40605e80db039a 0x40411082cf0729 0x40605e8349014e 0x26e429f8edd02b1) (w 0x3c04046842f161a 0xda4354829f00b2 0x88418f8b29224e 0xf40888a9d1ca6)) (q (w 0x2bc0808013000e 0x77c0ec8d551956 0x2f41a482cf07b6 0xa8412983bc80b3) (w 0xf6c0ec805902de 0xf41a482cf1956 0x16608080bd015e 0x764775850b10c5))) (q (q (w 0xd1416482ed019a 0x2041a48e7d0666 0x43b40ed415991ea 0x2a445df820b0412) (w 0x20c2bc898902b2 0x44405e810100b2 0xf60578007007a 0xa74118831f224d)) (q (w 0x1c54e8e53177e 0x20c2bc8da280b3 0x39f41a283d71be6 0x65467e83db00b2) (w 0xd2454e802b007a 0x2bc00780130222 0x1666d1802a807b 0x10bc55e8c430cf1)))) (q (q (q (w 0xf4335834907ee 0x14fc0798dd6815f 0x4243648507015e 0x3d54015829519c6) (w 0xcbc06d80a70b66 0xf43358f23013e 0x29da057c349153a 0x2a7432782d11e42)) (q (w 0x2f61a480a7007a 0x2f40418579015d 0xf6c787802a815f 0x16205ec5790692) (w 0x15e405e803d05c2 0xf46038ea480b3 0x26042ee8646817b 0x36e1a480bd0fd6))) (q (q (w 0x39ec06d8ae906d1 0x29dc327866b017a 0xf402c808305a2 0x189453b40bd8692) (w 0xf41a480590106 0x32dc25f808c81b7 0x4060098291008e 0x1ef439a86f91cc9)) (q (w 0x301c0728aa70b5a 0x3c040f3810104d6 0xe9c19780cd0212 0x2a541128c31201e) (w 0x2a7406d82a7054a 0x65453b864f0cd6 0x16404182d107b6 0x2f41a4803d015e))))))) (q (q (q (q (q (q (w 0x350455e8674817b 0x3cc29f83fd19da 0x403c0d3832f0bd6 0x11fc1528ae91862) (w 0x29dc3278a9d0056 0x70c56b81c9039a 0x20c16883db017a 0xd2433580af00b2)) (q (w 0x7946444059807a 0xa1c0688368815f 0xd2467e8a2907b6 0x11fc87e40bd807a) (w 0x7441a480af0056 0x34601e8059017a 0x32ac1408e070079 0x3c8c04f40db81a2))) (q (q (w 0xf43358349153a 0x7440578de68203 0xd2406d802b08fe 0xc4c0ee8101077a) (w 0x2f40688cab0cd6 0x19da015c03d00b2 0x16e403083bd044e 0xf433581a7180a)) (q (w 0x32ac02c80bd03ba 0xcbc196802301a2 0x9aa030c3490056 0x3d7c2dc800f1a82) (w 0x338c1ca864f054a 0x74401e80610bda 0x8c0688059017a 0xd24015832f065a)))) (q (q (q (w 0x82406d8bf68047 0x8e1a4802b0046 0x16c41e482b51035 0x1da43b18a210ee2) (w 0x260c69889748057 0xf65ea89ab1046 0x23cc15a85670a59 0xf447a8903101a)) (q (w 0xc757402b8056 0x1af4531873a807b 0x425433840599242 0x372c31887170cea) (w 0x2be261808280c3 0x203c4148d131031 0x344c43c40bd901a 0x34644188771126))) (q (q (w 0x1bc206dc12d1e2d 0x3a144bd4101976a 0x2ff414788a08213 0x16fa088ca792046) (w 0x375c041406180c2 0x24a0bbc94b02b3 0xa3c5fe4093848e 0x1f9c05e41c3a046)) (q (w 0x233c3e841c79036 0x223c15f88068393 0x2562068c0d110f2 0xe4448141cd8ace) (w 0x25220ecc50910aa 0x3c6c48641cd839a 0x7760e08c5483b7 0x77e2ad8dbd0abd))))) (q (q (q (q (w 0x2b2a0f2c38517a1 0x3bb42fa41e79db6 0x40a2118c5a3096e 0x52444e428f88a6) (w 0x6240f34291829a 0x6cc42b8ddb032a 0x2920c4c90f101e 0x6c440d40a58046)) (q (w 0x6c68858863121e 0x6ce48c849b1211 0x23fa0f3c457191d 0xb34026429d8936) (w 0x16c424a8fdc809b 0x1054875429f8b5a 0x9a479342b18c9a 0x3d4c67c426985ba))) (q (q (w 0xbe0178c3e8593 0x1a7a167cc6f0dd1 0x1fac17f8f410d8a 0x149c6ef42d189ce) (w 0xc4e35c893485c3 0x29218fc6bb0149 0x3034041433d8d7a 0x33419b8c50868b)) (q (w 0xa0c7934349865a 0xc246174283851a 0xf1c1e482750132 0x1ca43bd816902ce) (w 0x59e0048e348133 0x6b40d8853b1005 0x203c0b0881d0132 0x1fd43fc86e70d02)))) (q (q (q (w 0x39ac3d68a2f0e26 0xe442b784990246 0x3ada04cc023101e 0x2a0424141698ca2) (w 0x21040da88348363 0x6b443142759056 0x408c08f83b4851b 0x64a184c6330386)) (q (w 0x14e42bd436985d2 0x18bc63985be8727 0x2a821cac64b0d9a 0xeb6353853d1656) (w 0x267c50180c11341 0x40d21d7c9a519d2 0x3f4a1ddc98d126a 0x1b2c0ed43bd869e))) (q (q (w 0x8c84541db8daa 0xcb45508d3687a3 0x315418243d5814e 0x1fba1ebc023032a) (w 0x5a426f8ead0b0a 0x4b42a543db87f2 0x4b488b88788867 0x219a21ac023022a)) (q (w 0x2ea1c8c9a50722 0x3d7221fc489004a 0x11fc01a44838caa 0x19d431f845c806b) (w 0x130e32680070916 0x8c0ca8c551bb5 0x142e0e78c548a13 0xd470e81050015)))))) (q (q (q (q (q (w 0x144632a8225000e 0x2a9c0ec852d0641 0x76435e87f08643 0x2384035453f814a) (w 0x57c29f850d1a06 0x3e6c0f58ae3076e 0x2a46068ef717de 0x8c288823d0472)) (q (w 0x387400483d1001a 0x91c003803515a2 0x195411282a71642 0xd0c6cb832c80d7) (w 0x5ea11ec22500d6 0x8c3bf8d3f1542 0xcb418a831702de 0x2b445f78ae302be))) (q (q (w 0xd0c77b82250caa 0x1c004800d00d6 0xf4411e8321006a 0x3bdc1eb82a70556) (w 0xcb41768009001a 0x1ac1a18bef15c6 0x89432a803515a2 0x1b341ea417b800e)) (q (w 0xcb417b831702f6 0x2b44004806b0686 0x1c1128655006a 0x292035c225077a) (w 0xf4052417b8006 0x376c0bd8fac847b 0x14f20bdc67505be 0x9c006825b020a)))) (q (q (q (w 0xdf40154315877a 0x11d423985550526 0x100c28482e708e2 0x1244242842f13d2) (w 0x1bec041800d0046 0x19441368a9d0c9a 0x6fc62a402b800e 0xb9c149823d0772)) (q (w 0xd4003826d0046 0x6fc06e823c837f 0x11bc2368445006a 0x654045850881bb) (w 0x194400f846f01ba 0x325c354802b087e 0xc5c16d8a9d1e6e 0xbb43268e531d06))) (q (q (w 0x88c18a80e3065e 0x1ac1e88035077a 0xd3c54e853d069e 0xfc4d2401f801a) (w 0x24cc4c5898111f6 0xd1c0ab86bd0057 0x2a947b240dd814a 0x158439885e30de2)) (q (w 0x270c35386cb1f36 0x164c80180031fbe 0xd4c50e41bf8306 0x276a149c6d51f36) (w 0x37467483db13d2 0xadc4c681bf0526 0x164c1e8800d0cb2 0x20c00f81830d7a))))) (q (q (q (q (w 0x29406985a700d6 0x65411e41bf806a 0x10fc29b88cd0b76 0x1a9c00685d502b6) (w 0x3a8439142938d52 0xf216dc0070df6 0x1b14149403d832a 0xb6c01e85ba8527)) (q (w 0x14c3f586990cc2 0x242758293014a 0xf6298800d02b6 0x14e65d89bf1385) (w 0x232c0d080d3066e 0x2a74444855112e2 0x83410888f91086 0xf4429d803d0426))) (q (q (w 0x24755403d814a 0xf601e90668527 0xf462a9115222d 0xf62938009000e) (w 0xbb435e8ac311f5 0xd3465983350222 0x2c4457b83370686 0xf4488d8b0f0176)) (q (w 0x142c07780a50012 0x1fac88b8115038a 0x31542db85b919ce 0x149c01a803d0b32) (w 0x149c01a80a50f4e 0x1abc52887f08177 0xeec0388821043e 0x26345398083049a)))) (q (q (q (w 0x377c0ab86d511f6 0x2ec05285930d7a 0xf4673800d07a2 0x105a01ec527006a) (w 0x193459d9133001a 0x2ec58a85928177 0x11443f58035014a 0x7fa05dc64d0916)) (q (w 0x24cc45c89a5070a 0xaac35e815711f6 0x20245e5800b0986 0xcdc1a1834d0cf6) (w 0x12340138bef0e0e 0x2941e8864d2266 0xf40358083006a 0xc640bd42db8176))) (q (q (w 0x32cc19a88091796 0x8c1a1834d08ce 0xd400380092266 0x2ec01e806b0106) (w 0x1934566848b05b6 0x2ec12783328177 0xf4035864d159a 0x2ee3269133020e)) (q (w 0xf5c2d88337138d 0x244c4bf8a9d1daa 0x8c0068cb70a5e 0x12ac248864d007a) (w 0x2ac47fb417b8176 0x2ec25c87bd0ef6 0x20c01a80a507a2 0x5ec00f83d700d6)))))))) (q (q (q (q (q (q (q (w 0x124480d85b1007a 0xf5c01a80a50176 0x93e01e817b003e 0x36c43348bfd1349) (w 0x1aa44108aa10d92 0x1dec75785930d7a 0xcdc80d85b10f7a 0x20c1eb8875049e)) (q (w 0x294035801f07f6 0x12e40bd803507a2 0xf400680bb0922 0x420c76786c88177) (w 0x222c19b80ef1b76 0x1ef43bd89bd0796 0x1c62085b10bc6 0x268414a8af7001a))) (q (q (w 0x36c20bdc0bb13aa 0x5ec3de89a50ef6 0x275441088fb0b62 0x1044ed417b8176) (w 0x2c9c6c4801b09de 0x11fc0bd803501ea 0x11fc00d417b8012 0x1c487480bc849f)) (q (w 0x213a05ec6470046 0x21dc068838319aa 0x332a16dc37d1112 0x36ec173c32f1782) (w 0xcdc05e82db062b 0x1ef43bd83cb0792 0x8c00680070b62 0x14ac14a80bb15ee)))) (q (q (q (w 0x29407a8b2709c6 0x5ec32386bd049e 0x340038314817b 0x19446df42db8176) (w 0x1b1418ac3230df6 0xf416d80391546 0x2c9c20d824f0176 0x119a16dc52b01ea)) (q (w 0xd343628039062a 0xcca18ac0f50836 0x2f4248831505ce 0x29407a8b270a56) (w 0x2ec35e8647049e 0x447205ec17b052a 0x191c4c68cb713d2 0x3d420d8d892242))) (q (q (w 0x5ee83380bd001a 0x3740658ce92005 0x12442b081c3134a 0x3ea451085b10b5a) (w 0x2944f686bd0ef2 0x2ec01e8035068e 0xcdc0bd834d0686 0x1de42488c62849f)) (q (w 0x265422e89ed1abe 0x414a173c00707fe 0xc561e583c70556 0x2f5447980cb1205) (w 0x7740af817f06fa 0x28842d68aa720fe 0xc543b887790ec6 0x2cc423682ed0386))))) (q (q (q (q (w 0x1bec0338d5f0d36 0x2c3148cb713d2 0x2f343f5826d05ce 0x14ac36284e30192) (w 0x3d45938d890036 0xd0c1a6817b049e 0x1c23f8337069e 0x2ec01e800d0012)) (q (w 0xcba0afc0bd052a 0x3d4593833319ca 0x2b8c61c417b8176 0x222c88b81dd17de) (w 0x1af442288fb037e 0x5ec00f8347014a 0xd20dfc0bb007a 0x2a7432881bf020e))) (q (q (w 0x6fe0af8a9c820f 0x19041d185870ded 0x3d541878d93196e 0x2fdc5f780f52242) (w 0xd40858f53014e 0xd605d800d0012 0x17bc3198aa10221 0x7c83380dd0d4e)) (q (w 0x1fac0df803502f6 0xa5405e815f020e 0x123201ac0bb007a 0x106c5518029010a) (w 0x894153806b01ea 0xa605d803d0caa 0x93465d87c90bfd 0x23d44c48425066e)))) (q (q (q (w 0x33fc00d8bfd02f6 0x10ec466844508da 0x27a44e28d5f1306 0x362459380bb0012) (w 0x25fc65b852b01ea 0x11fc0148083006a 0x2b9a035c00d007a 0xd40048cff05b6)) (q (w 0x2c9c0148083007a 0x191a035c06b01ea 0xd44c0806b09c6 0x2c9c01e80290106) (w 0xd44c082fb01ea 0xd60148083007a 0x1ae48986511a31 0x444111834d0665))) (q (q (w 0x2e942b08567123a 0x1ac3f58173086a 0x6c27188e9121a 0x243c489847f0c8e) (w 0x133c0118915007a 0xd41e880f5164e 0xf5c297801e806b 0x246200fc03d006a)) (q (w 0xd6487880f0b42 0x2c9a01ec007223d 0x4041da406b81ea 0x2c411a40858dea) (w 0xbf45b88ffb016a 0x11547fc86188177 0x2b418340bd8ca2 0xb1c70641018162)))))) (q (q (q (q (q (w 0x2192083c22504a2 0x14a405f415f8336 0x57c444417b83a6 0x8c0bd415f9226) (w 0x10c00b81e082f7 0x8c0af80bf03a6 0xf440cd87be837f 0x112402d84c88337)) (q (w 0x340f0422385d2 0x66c00981e0849f 0x2fc0e981bf049e 0x5ec011815f0086) (w 0x66e0dd839682bf 0x7620dfc20b1631 0x1efa127c37d05ba 0x27b216dc0e901de))) (q (q (w 0x43432442e7a0be 0xbee25485ba821b 0x32ea187c8db0009 0x4c45bf43159446) (w 0xc5e25588a28263 0x64a18cc5671301 0xfc44e4321826e 0x1ec43c1876f0fb2)) (q (w 0x35f440d43239472 0x26440243539186 0x71476d40999032 0x97c329810c872f) (w 0x170c089410d8db6 0xaac13f41138db2 0x1b0c37d8ccc84ff 0xee631e86790cea)))) (q (q (q (w 0xcba1eaccc50b75 0x13c12043d7869e 0x13c75043db895e 0x2e721fdca890e02) (w 0x280220bccbf0f4a 0x227221ac0231c26 0x10fe01180f501da 0xac222ec12310ad)) (q (w 0x159c8a642b187f2 0x158c2b28a5e88cf 0xc746c6882e88db 0x3b6c20744a995b2) (w 0x9d40ca90bd18aa 0x9d64c988410782 0x40da1e0cd770009 0x103e13a8835032a))) (q (q (w 0x6548768b4b07b1 0x654254882d081e 0xf664208275106a 0xe9c1d590ed1ef9) (w 0xe9e13a883507b2 0x20d41d38bb11f39 0x29f441743a784ea 0xe9c8658b3d063a)) (q (w 0x1218ec841032a 0x1b5c00243a79906 0xf6635080048757 0x12207c8090009) (w 0xc45fe44a98f5e 0x59e0b380048987 0x20d2264d0bf0149 0x4554474450984ea))))) (q (q (q (q (w 0x201c0d088028a17 0x6dc0d2882c8a1b 0xe141b1450d8a1a 0xe747994511825a) (w 0x136452b86168a7f 0x26ec4c680070e02 0x153e49a84530caa 0x104a0cec19d07dd)) (q (w 0x222a209c4530b0a 0x6bc0ce831d0242 0x267c209886707de 0x295c47d89a50a9e) (w 0x12444f484d90f76 0x2604380848b1376 0x263449a8e010caa 0x443c4d08453000e))) (q (q (w 0x222c1768b86835f 0x14040a685c50d3a 0x267c0b486d918a6 0x23ec1fe89a11b2a) (w 0x136452b89a50f76 0x24d422983f9131a 0xc7428f8980863b 0x279c62f431da21e)) (q (w 0x222c47d819d134a 0x12dc0a681531302 0x1bec24487b90922 0x2cb43808a89133e) (w 0x24d41fc83fd063a 0x26842298007131a 0x6760d78083221e 0x27a424480071b8d)))) (q (q (q (w 0x24d44c68867033a 0x44a0d7c95108a6 0x1218ec6d90ffa 0x19ec18144b789c6) (w 0x138e36a80048607 0x1217bc2f70009 0x1a6400245018d36 0x153e34e80048a3f)) (q (w 0x122a8c69f0009 0x27ec00245658da6 0x163e34580048af3 0x12277c67b09dd) (w 0x1a9c00245938d96 0x169e35680048b43 0x1226dc4db0009 0x138400244df89be))) (q (q (w 0x13b633d84ec89c3 0x12278c67b09e1 0x139c00244e989d2 0x16de33d86de89cf) (w 0x1217ec2fd0009 0xbfc00245b98d52 0x16ee580800485ff 0x122dfc67b0b89)) (q (w 0x2e5c00245c396e2 0x172e5a080048b8b 0x122eecbfd0009 0x2cfc00245ed9736) (w 0x18665f680048c1f 0x121afc35f0009 0x2d5c00246259876 0x18be60380048c53))))))) (q (q (q (q (q (q (w 0x12320c80b0009 0x336c00246479856 0x19a669580048ccf 0x12335cbcd0009) (w 0x32f400246458c8a 0x1a0633d8d908cdb 0x32ca341cd790009 0x47c002468b8cf6)) (q (w 0x1a366a98004823f 0x325a348ce2f0009 0x29e400246938cf6 0x1a6e76280048d33) (w 0x1234ac6950009 0x2b1c002469d9ea6 0x1a8679380048d3f 0x12352cca50009))) (q (q (w 0x19ec76746a79c8e 0x1aae5e580048d53 0x12356cf9b0009 0x3ee400246af9ef2) (w 0x1b0e65a80048d6b 0x12365d0230009 0x2fcc00246338c66 0x1b567fd80048da7)) (q (w 0x419a36bcc350009 0x19ec86646df8cf6 0x1bc672d80048dd7 0x122f7c5ef0009) (w 0xcac00246f5a106 0x1bde33d8c0a8657 0x1237cc67b21a1 0x4394002470399f2)))) (q (q (q (w 0x1c1e89580048e0b 0x1238bcd630009 0xfcc0024719963e 0x1c6e33d904087e7) (w 0x448238fcf410009 0x19ec87047238cf6 0x1c9e7a180048e4b 0x15b2394d1130009)) (q (w 0x43ec002456d8cf6 0xc601880048e5f 0x1208ec11d0009 0xb7400247319dba) (w 0x68e0d1800485bb 0x1207dc0fb0009 0x16740024737a0b2 0x1cee5a180048b3b))) (q (q (w 0x12054c67b0151 0x1984002473da14a 0xbce17980048cc3 0x1223bc4770009) (w 0xc9c002458d8b1a 0x1d0e3a68004864f 0x1217cc2f90009 0x19ec624401b8036)) (q (w 0x1d3633d8cfe8e8f 0x123a7cc110009 0x8d400242898512 0xb5616a8004846b) (w 0x12121c2430009 0x299c0024227844e 0x5ce0b980048eab 0x12124c2490009))))) (q (q (q (q (w 0x329c00241b98372 0x77e33d81de8eb7 0x120e1c1c30009 0x44400244218842) (w 0x9a613480048223 0x120f3c1e70009 0xb2400242d185a2 0xa0e14180048593)) (q (w 0x12127c24f0009 0x76c00243ad875a 0xa4e33d829283b7 0x1233dc8e30009) (w 0x2ec00243098612 0x1626180048177 0x23fa10fc393043d 0x2aec48b4393917a))) (q (q (w 0x130e486887911d2 0x89424b821b0665 0x3c40c881cf03a2 0x8c1de81ec83a3) (w 0x8940788191092e 0xb1435b41d183a2 0x42c1a1836f0542 0x744199860f1c62)) (q (w 0x3c60788d09044a 0x52c07881471c75 0xe2c7fe40f19402 0x420e8c1230ade) (w 0x16b210dc2cb058a 0x17fa165c52d202a 0x222c21e8fc10392 0x1ae44b9891511f6)))) (q (q (q (w 0x19f442883608393 0x319c1b0436f8d0e 0x1f4440087130fea 0x26941c2836f0bfa) (w 0x245436e86cf11f6 0x1c921b7c6b90046 0x12c50081c9019a 0x9ac2978007001e)) (q (w 0x72601182470dd6 0x159c2a2867f0dc5 0x1b444d285271302 0x20043d587f50392) (w 0x25cc21e85ff0f9e 0xa1435c86df06de 0x187c12386090dd6 0x215a0e4c6091f4a))) (q (q (w 0xdbe48b89090932 0x58c1c5c7eb02e5 0x2af43218473009a 0xeac271859304ce) (w 0x58e14286090392 0x1bec55e84ab1061 0x7260b182850c12 0x1c02133c6b910cd)) (q (w 0x182c0038013196e 0x724368863b04d6 0xa1430485d30df6 0x3fe413541c982c6) (w 0x3a8c32184730da2 0x182414281630392 0x82c73641638df6 0x25cc35c85928393)))))) (q (q (q (q (q (w 0x6ec13a42858d9e 0xef67028dc904eb 0x350a24cc49b1771 0xa1c1db45fd8276) (w 0x4ec27185c8876f 0x131462545c9838a 0x165c35844c58bd6 0x131631e8211098a)) (q (w 0x24322ffc2531c51 0x18ec859445d88ba 0x4c85b892c8c13 0x3684018460b801a) (w 0x10de21b808a8c87 0x243a146c1bb0519 0xa36284828d1dd2 0x19f67de82b719bd))) (q (q (w 0x2e8233fc4ab1675 0x1edc5528c5b0c42 0x2272343c7b514b6 0x1ac600c88b3037a) (w 0x1b8e0ec8b071239 0x1d7637083851dce 0x3ea435e852712c1 0x1d86108820d0426)) (q (w 0x84c108820d0d6d 0x17542e7869f0d6f 0x6f482e8cbe8ecf 0x124415582d3103e) (w 0x174432786711daa 0x1d844bf8e050ba6 0x84c108820d1196 0x210a3b6c76711f2)))) (q (q (q (w 0x1de41a78a21181e 0x25fc54e8337078a 0x232c70283850ec2 0xaac1098211041a) (w 0x17443388ed50922 0xf163b388f90ba6 0x1dc419b8c791085 0x2f543b18a9d069e)) (q (w 0x1d844bf875505da 0x84c1068e05070a 0x3ea435c88f90422 0xf1437d864b1322) (w 0x232c3b3876d0106 0xf161088213041a 0x162c3238b250cdd 0x164c2f68a61076a))) (q (q (w 0x173c109835b0d6e 0x174c20082110baa 0x1d9c47c43c5878a 0x280444443c5878a) (w 0x190c4c8824d11b2 0x5c42c589710c8e 0x29842b0837d076a 0x173c10980830bda)) (q (w 0x174c20082110baa 0x164c67084cf11f2 0x162c337864682e3 0x19542f68a61076a) (w 0x8442ea85cf0426 0x5c42c985d30802 0x3d41494171881e 0xef40908fa08527))))) (q (q (q (q (w 0x83470281bd1152 0x1d844bf82110426 0xed62b08e588243 0x1c8a0b8c6b702e1) (w 0x309c4b843bd81ea 0x41429786951086 0x994328894f0936 0x174c2ea85cf0aca)) (q (w 0x232c47c876112fe 0x381404182b702e2 0x26541088213041a 0x3892082c6b7078a) (w 0x1af401489610d2a 0xbfc1308fa90b8e 0x1adc2b287550c92 0x173c10981050ca6))) (q (q (w 0xffc10885d5041a 0xa60b883c50ba6 0x25c42b381211db1 0x3ea435e89610d2a) (w 0x1d844bf85d50b9e 0x232c1c283c5132a 0x84c1068e0502e2 0xa44c888f90422)) (q (w 0xa601187670d6e 0x41652285811495 0x13c2090d0b71165 0x5c623f801b0ada) (w 0x3e92106c9e90911 0x1ae447d831d049a 0x1042108c0290b7e 0x3da109c9c3025a)))) (q (q (q (w 0x99628b80b1003e 0x212c18ec6bd0f15 0x996058826501c6 0xf1625789db0105) (w 0xf12106c0290419 0x137c229820d0d7a 0x2c40b880a507d6 0x1aec1328c290a2e)) (q (w 0x2c41328171014a 0x946e342658a2e 0x20a012c2650a36 0x76447442658eae) (w 0x194420741d98dc6 0x19541ed82a8878b 0x20c35e83ae87b7 0x1224014911a875f))) (q (q (w 0x3cc0588d3505e2 0x5c46da43ff804a 0x9407980b1014a 0x10462ff84648803) (w 0xfac1ff84fd02b5 0x104471443ff8052 0x138c21344118caa 0xfac27584ed08a6)) (q (w 0xa8c20f44658052 0x104423283f907fa 0x3e40b8827d031e 0x2c41f586551b02) (w 0x9407980ef07fe 0x23a41f7891c8547 0x215c48789171232 0xfac27e89e88823))))))))) (q (q (q (q (q (q (q (q (w 0x534232441f8052 0x2c420f8aad09d6 0x107e01280f307fe 0x36cc35e80dd1229) (w 0x1ee40ca84b303da 0x30a4014814d031e 0x107c37d8651090a 0x8c1ff80b102e2)) (q (w 0x100401280f301be 0xc720b8c2a30106 0x100401280ef0162 0x144a0b8c1710547) (w 0x122220fc5b114b2 0x5c4614845305e2 0xcdc19641718546 0x2440e082da8547))) (q (q (w 0x3fc155801902ca 0x16b41e58c791562 0x1e7c3bd87210f66 0x101421685130f46) (w 0x80c06f84cf019a 0x6ec200902d0106 0xf441f58d710546 0x3bc51389b501e6)) (q (w 0x193424680b1004a 0x45c00c409182e2 0x24424884b90b62 0x35c404181bb0546) (w 0x40b451389b507a2 0x3cc07780b107d6 0x16c200cc171004a 0x313a048c1bd0922)))) (q (q (q (w 0x3fe7f284eb07f2 0x19343bc8a210122 0x1242818e408123 0x122c2758e19031e) (w 0x21d208bcfe505d2 0xf241be811709fa 0x2040de82b50122 0xa4326802307d6)) (q (w 0x3fc25c8ff68123 0x193420080f30162 0x3fe012801902e2 0x114c3f584f102e5) (w 0x11941fc8a8921a6 0x3dac13e8407042a 0xffc048808301f2 0x5c432680ef01be))) (q (q (w 0x2c401280f30032 0x3522048c02901fe 0x13c4486840f1e36 0x8c267843b08a6) (w 0x101420f41178c9a 0x45c245848f0922 0x3fc04080910d1e 0x2c426780cd0032)) (q (w 0x3cc06f802307fe 0x5c43268401004a 0x661ff84012036 0x129c5818b5515e9) (w 0x15943f585508103 0x3fe27780308123 0x148a08bc0290805 0xa44ff41658052))))) (q (q (q (q (w 0x6f601489e682e3 0x2caa0adc02902b5 0xa400a42038052 0x460148010802b) (w 0x2922005c0290015 0xa465b42a38052 0xf46014864085b7 0x14f21ffc0290b09)) (q (w 0xa45ff44018052 0x10b601485968807 0x1ee2232c0291a31 0xa421344858052) (w 0x123e01488a0884f 0x3932259c02914ad 0xa443a44eb8052 0x13be0148e3c89db))) (q (q (w 0x3cd2278c0291bf5 0xa47aa44fd8052 0x144e0148b0a8a07 0x40ea28dc0290d85) (w 0xa481e45238052 0x15460148c308a7b 0x18b22c2c0291931 0xa426e45978052)) (q (w 0x171e014872889bb 0x3ea1f3c02907cd 0xa416f40fb8052 0x15ee014857a85bf) (w 0x1162095c0290255 0xa46b544598052 0x85601482148b9f 0x197a2e8c0290e79)))) (q (q (q (w 0xa402f45d38052 0x78601481e080bf 0x27a22eac0292125 0xa4545462d8052) (w 0x27e014809e8c83 0x3cda321c0291d85 0xa412246498052 0x18ae014862a848b)) (q (w 0x442210c0290841 0xa411841118052 0x5e601481788463 0x5a2147c029051d) (w 0xa403041698052 0xeb601483ac80c3 0x44a17dc02905f5 0xa465041138052))) (q (q (w 0x87e014821e8cbf 0x104a0c5c0290315 0xa415844138052 0x86e014821a8563) (w 0x29a014c0290b91 0x83e10783430a06 0x13ba048c0910a9d 0x371a277c4530892)) (q (w 0x1fc43d45158a2a 0xf8c1f084328b93 0xf8c1f080e08867 0x5c6268817081c3) (w 0x10cc2a58c0910f5 0x24aa268c3e307c2 0x6940d4881102f2 0x24141ee887b11ae)))))) (q (q (q (q (q (w 0x314c80386128cdf 0xe0c6b6461388a2 0x235c4758859049a 0x4540a681530286) (w 0x1ade49b8023120a 0x248a361c5dd1285 0x1b8e49986bd0a4e 0x1d6a390c6bd1245)) (q (w 0x1af4499472389be 0x6ec24c47299246 0xf841ef852f106e 0x1b8c4958023120a) (w 0x5c239ec93b0e52 0x33a40b8c5610922 0x4545ed887b0352 0x11443f7830713c2))) (q (q (w 0x24ac01189050ca2 0x247c39484b70dc6 0xadc35b47558e7a 0x74c0b884f911a2) (w 0x2f6c022814310f6 0x114c2c885bb022a 0x1d54168806b0ede 0x1ca425b873d123e)) (q (w 0x138c01189051276 0x21ea35bc6e31256 0x4545ed82e902e2 0x78c14785bb20ca) (w 0x1934158910f08a6 0x138c011890507ba 0x12dc35b86e31256 0x34bc4684171800e)))) (q (q (q (w 0x1adc039881100fe 0x5c448f86af10f6 0x5c4079832a82e3 0xf7422582da82e3) (w 0xb7c04641e38e62 0x84234846f1022 0x116c1e0868300e6 0x1ac3f5851d123e)) (q (w 0x1adc43d817101ea 0x1ae0f184b70e62 0x78c03582d10edd 0x9fc64a406b82e2) (w 0x4fc87b88eb10b2 0xbfc07685c702a2 0x8c48283dd0012 0x158435b86e31256))) (q (q (w 0x144c2c4815483c7 0x2c2407a851b0c1e 0x1ac0b884b70ede 0x1832035c06b03c6) (w 0x23466881bd0f8e 0x2ee416f89430922 0x43c0da81ed178e 0xcd40c883370622)) (q (w 0x845f78859123e 0x4ec20d8429004e 0x146c28e8bdb029e 0xf7c25b806b01e6) (w 0x8c48283dd07c2 0x1adc371892b09c6 0x32c416d406b8e52 0xc2087c5a10b26))))) (q (q (q (q (w 0xf742c9810f164a 0x32a0aac72900d6 0x28bc3d9852f04ea 0x24140aa894301c2) (w 0x1ca403589270046 0x2ee2070c6e31256 0x149c495849b04ea 0x24141f083df188a)) (q (w 0xbf4070893b0046 0x4543a141558036 0x1fac05d417186fa 0x5561d5806b02aa) (w 0xcbc0f1c0f30b91 0x194c468801b05fa 0x24aa13ac72902aa 0x250c42c8527178e))) (q (q (w 0x192439b86b50742 0x1ca40118155120a 0x9d41a1834d066e 0x9d40f1833484eb) (w 0x55432988d10e52 0x5562e282fd0036 0x20446cf8d310d85 0x12440ad862d1256)) (q (w 0x24141ee848b0c56 0x38403589270046 0x78e48f815511d6 0x19440f1844705b5) (w 0x1ca4290891f07ba 0x454500887a83c7 0x1f3c3d5854b0866 0x78c49b824d0c02)))) (q (q (q (w 0x23ac1f183e507c2 0x1ca4035892702aa 0x1eac2ae885883c7 0x13441908115032a) (w 0x24140798a010322 0x249c0aa88eb0046 0x250a13ac72900d6 0x17ec5c2861f0d4e)) (q (w 0x24ec1f283e1126e 0x277c1be86f101c2 0x1ea43d580cd0f9a 0x19bc219812d0426) (w 0xf8c1f0827510f6 0x5544758023120a 0x78c468806b124e 0x9fe37882d084eb))) (q (q (w 0x234413f82750edd 0x1ca448f801f03c6 0x26dc371892a83c7 0xf7c21987a90f2e) (w 0x23ac035892707c2 0x38449d81e302aa 0xafc3bd8d8684eb 0x152c42c88110f5a)) (q (w 0x64408a81c5039e 0xf8c1f080f31402 0x38449d8023120a 0x1ac493815511d6) (w 0x556390827510f6 0x1af408a8a011245 0x26dc3ca8a830a96 0xf841ef81551256))))))) (q (q (q (q (q (q (w 0x78c035892707c6 0x9d443d80e11276 0x1ae4499406b9266 0x5561c1901c81c3) (w 0x1542035c0e100d5 0x3d22070c20f0216 0x3ea0f1c06b019e 0x24c41b742758a7e)) (q (w 0x9fe12685f308fe 0x29413f840f1239 0x1be448a835b0d7a 0x11fc14a86571bd2) (w 0x2b6444e427f8be6 0xc408742b183ba 0x241c35e80a5021f 0x24542a0847f06b6))) (q (q (w 0xac213fc27f0df2 0xdbc58d82b186ee 0x17cc23f827f123a 0x19d213fcde9049a) (w 0x177448e43118b9e 0x11fc2f9824d06de 0x1ce41be86a68657 0x215c21e832b0ac2)) (q (w 0x17cc126836f123a 0x174c58d432b88fe 0x153c03f85a710f2 0xbb448784cf0ac2) (w 0xd9c1aa90b10a92 0x1f443e787130f56 0x164c195861f15da 0x117442b843d120e)))) (q (q (q (w 0x9341b7891d0a82 0x2a195c47f0be6 0x6841a4400b8216 0x143c41781f71d0e) (w 0xf6436a8c4507d6 0x4541ab8785113a 0x4e40a08145027a 0x2c17e83ab0046)) (q (w 0x1a841be839d0742 0x4f616282a08217 0x186a0a2c6510c25 0x16cc6d683791b5e) (w 0x7e21a4c26308ae 0x98e13182590a06 0x18121b7c4d9022d 0xe0e45387851b02))) (q (q (w 0x25c70a8d270429 0x61a04bc65304be 0x67c43c425f96ee 0x67e2868835101e) (w 0x28643e80a11071 0x22421cec0170c15 0xdf44968989023a 0x3464eb80d0823b)) (q (w 0x17ba1eec12d04bd 0x19a433043df8fd6 0x3a409a819287c3 0x77456c8a3887c7) (w 0x159c5d2437786ee 0x1ac4e9818687cb 0xe561ca87de8837 0x12ea214c20f0015))))) (q (q (q (q (w 0xb1c5d544338da2 0x1861ca806088af 0x287a1cac06b0819 0x10362bc83c10e2e) (w 0x2941e0870703f5 0x1af435c84e3081a 0x25dc1f289ae881b 0x133c25b8737130a)) (q (w 0x147400581150a4e 0x6e407a820f046a 0x54c3d8400ba1aa 0xa5459a41b982a2) (w 0x2cc0568009041f 0x20942288e9e87cb 0x95415285ab20c2 0xcd418d82330c92))) (q (q (w 0x20a119c7ed065e 0x1fac2a7823307ca 0x2cc05684e30e2e 0x1ae40a4888f016a) (w 0x43542e340ad9342 0x3242056c0ad068e 0x1c4c1e483c7045e 0x28d40aa40b58ef6)) (q (w 0x14e40954149a142 0x2cc06b83d68257 0x44142d640d79a66 0x289465d422f93de) (w 0x288406542338ace 0xf9633582d08637 0x2802117c22f1309 0x8ba22dc347026a)))) (q (q (q (w 0xe4c4ef8a210a4e 0x24640d6812306b6 0x25dc424886b0046 0x2b406b845b01d2) (w 0x2b6c47f40d7868e 0x1aec11a439381ae 0x35c47f814701d2 0xbea06bc39312ce)) (q (w 0x89c2e2412b8256 0xe140d188fe85f7 0x246400b800906fa 0x75c09543938046) (w 0x10f413b8f188257 0x61c03c81e283af 0x116e293834684ef 0x11a606c82ff07ad))) (q (q (w 0x24644d783931f01 0x164c25443938046 0x1c4c3af836288df 0x402c5d287bd09ea) (w 0x26bc1c985670196 0x25417d88ff08de 0x6a417f80ad12ee 0x35c44780231232)) (q (w 0x256273845b130a 0x2c47ba86f50661 0x26bc23781c30d32 0x1ecc2d680cb0ac2) (w 0x2544b3871d0e56 0x24640d484691092 0x2b44bb802305fe 0x116c4c280d7111e)))))) (q (q (q (q (q (w 0x2c60358708812b 0x1d620e1c06b0e15 0x1ac52f439380d6 0x12a6035878688d3) (w 0x49a25dc06b0dfd 0x1ac68f412780d6 0x7be03581ee89a3 0xfa0ffc06b03fd)) (q (w 0x1ac821403f80d6 0x140e0358fe689eb 0x11b214fc06b053d 0x8dc352406b80d6) (w 0x1dec1e383370d92 0x27bc48c85ad0f7a 0xdf41d287890736 0x11fc00d42378b42))) (q (q (w 0x1b2c2a083470062 0x8de2a089af046e 0x1c0c2e58533111d 0xdb400581fd155e) (w 0x5c481c400b8fd6 0x1a7c26786a30a8e 0x1cd400585670b86 0x296c3d98a2f0f7a)) (q (w 0xd1c11b80cb0f6a 0x181400d400b8206 0x42e085873a82e3 0x2c2417e80f50669) (w 0x1abc39d4237896e 0x8dc0dc80ad0f62 0x6a4172888e8373 0x261448c82792172)))) (q (q (q (w 0x6e40058976846f 0x8c2938237130a 0x6e61ad80a48017 0x16aa04bc6db012d) (w 0x60c0af42378ca6 0x2ee1d580ba82bf 0xac207fc0ff1c31 0x8c18442798046)) (q (w 0x62e0c5865e8563 0x1a6a172c35b0eb9 0xc0dc43098046 0x18636680608007) (w 0x53489180190abd 0x28444cf41b988a6 0x2cb473f8a511042 0x23ec48a8867035e))) (q (q (w 0x50c08a802308fe 0x29435e827d0106 0x12dc23f801b035f 0x1934276848a8737) (w 0x137c22980130736 0x4c32684268737 0x1322236c4e308a6 0x11fc00d84530b76)) (q (w 0x18b483144c98046 0xa3c2c08359060a 0x138c009819511ae 0x195406e8082851f) (w 0x16ec009842702d2 0x6e4264828f08da 0x137c2ad858b0046 0x6c27184530abe))))) (q (q (q (q (w 0x129c40640dd88fe 0x36a41e7805086b3 0x3a0c17b912d141e 0x109c0b48655166a) (w 0x6c0118013000e 0x114c2af802508fe 0x169423684e30372 0x157c26f83f701ba)) (q (w 0x9627184530ab6 0x942428a890911 0x138c22985bb000e 0x109c32a83ae804b) (w 0x6c2dd80a50ac2 0x8c0dc828f08fe 0x15ec2af84df02b6 0x13242c0824f0026))) (q (q (w 0x114c2ad80250afe 0x1c640d7402589c6 0xfdc23f801b0026 0x9422989bb0c9a) (w 0x37417985a481bb 0xfdc1fc80ab0fd6 0xe6c00781430b06 0x6e423f801b004a)) (q (w 0x30447e40ab89c6 0x37647488ff1206 0x1dc43fa86e70885 0xbb406e83630ec6) (w 0x20c28f83d90d46 0xba427c87eb0c9a 0x4546408471017a 0x160c2b088d7008a)))) (q (q (q (w 0x76427181b9001e 0xe6c22980ab0966 0x11fc00d80230026 0x1faa05ec0250286) (w 0x2f408b8629179e 0x3c0a185830156 0x11fc00d80250736 0x9600984e30372)) (q (w 0x114c003850f0e01 0x1cd478640ab8c9a 0x13b205ec5af0f7a 0x2ac0528fe50a42) (w 0x109a055c64d0026 0x4c05586dd02a6 0x2012055c64d08a6 0x35b20adc80d195e))) (q (q (w 0x21e443b81698422 0x53408a80250046 0x1c40b4880c835f 0x22dc0d78115004a) (w 0x22dc0d78c9d0046 0x5a601181d90156 0x3e944108d7d1349 0x1be437790d50d72)) (q (w 0x20c27c86170922 0x8c055802502d2 0x1ae40ce4169808a 0x305c4dd811704ce) (w 0x9422980130caa 0xadc691419d822a 0x435410888fb134a 0x2ac01281150d72)))))))) (q (q (q (q (q (q (w 0x1be40b4819d0106 0x2fa0b4c023004a 0x5a40e9804303c2 0x10e0118013029a) (w 0x1ae40528a0113b5 0x2a417540bf8d76 0x146457740a98046 0x2a415386431782)) (q (w 0x453c71440a984a6 0x1c040548051173e 0x1c32a84af1376 0x146012802308a6) (w 0x9402880bf0105 0x77a028c0430156 0x3c00387010df6 0x6434040a988a6))) (q (q (w 0x1c37d855f017f 0x5a60128453001e 0x67626c85050aad 0x2a40b4848b0c5a) (w 0x4c021802508a6 0x67405441af80a2 0x4c08b802508a6 0x6bc32a8c171376)) (q (w 0x10e229804300a2 0x12bc4dd85150825 0x114c00980070caa 0x35a420940518086) (w 0x121a0cec4530026 0x6438d41af885e 0x940038169033a 0x50c01280a90286)))) (q (q (q (w 0xc02021c04300a2 0x9940418ca30182 0x27a028cddb1f4a 0x1441be837904ae) (w 0x145410640518046 0x1c59a856100a2 0x15ea028c0130032 0x2ac028409f8a4a)) (q (w 0x16fc1a484d90372 0x1b742ad87bb013e 0x10c2b6815308a6 0x109a028c013004a) (w 0x1b740a980510caa 0x10e22980130086 0x15b40a98a4105b5 0x14602180250026))) (q (q (w 0x6f41f38169035d 0x4c0ef855b01aa 0x1b3c0128453001e 0xc3204fc0510086) (w 0x2a60de8415085e 0x1c05480bf0aa9 0x94229800f0026 0x27c02880430d9e)) (q (w 0x29cc0288025063e 0x23d2012c0430d9e 0x10944c488631a2a 0x1b643a0822c8087) (w 0x34ec01281fd004a 0x195423240518db2 0x1a4437d8ad0813f 0x349438640a9800e))))) (q (q (q (q (w 0x3194254877b057a 0x158c2ec84090f7a 0x126c6a484990bd2 0x26bc29389890376) (w 0x2694464899b0c9e 0x9bc4bd810915a2 0x123c26784b708c2 0xd3405482db109a)) (q (w 0x1fac1998337069e 0x38c4112891d05ee 0x240c00389450046 0x27e07a809f12b2) (w 0xccc1a68e1d091d 0x3d4718822505ee 0x27e003809f0ca6 0x2fd44ac837720dd))) (q (q (w 0x25ec0dd863910de 0x12dc0418989109a 0x27c293852f099e 0x3d42e2851d1206) (w 0x7c4ac8023123a 0x12445dc40a9a202 0x149c33889891326 0x281446582d90516)) (q (w 0x1bf41a7834d0212 0x24745f7830f15de 0xb6c4ac80f50046 0x2ae2028945003e) (w 0x2a405586c717dd 0x381c46540a98d56 0x602055c343069a 0x232c16380ab02c6)))) (q (q (q (w 0x2ae3279001069a 0x3e3c7b584070021 0x2a41c580ab0e3e 0x25ac4a2864f061e) (w 0x5e2054c9a50d7a 0x6944c48829128a 0x24740c181a911ae 0x2a9c2d740ab8046)) (q (w 0x22424881cf1312 0x20c439906f011a 0x3bc4ac8e0b0c1e 0x37e40a38a39003e) (w 0x42c39d82fd005a 0x224c7058170817f 0xf1c3bc8a21017e 0x96435a837d050e))) (q (q (w 0x2fe1418023123a 0xbf434e82d5065d 0x4243fb83d881ab 0xf241558e0b0fd6) (w 0x1cac4bd8a830ee2 0x28e40c386150e5a 0xdf439d80fd022a 0xcbc06a80cd064e)) (q (w 0x247417e83ab0d3a 0x1fda07ec1710046 0x90c20e897b0212 0x28bc307896b044a) (w 0x31443b880cd01a6 0x1cec1be8115078e 0x213412880bf06ea 0xd0c1a7834d1196)))))) (q (q (q (q (q (w 0xeac23f80fd066e 0x5c4011891d05fa 0x1b1434f40d38036 0xd0c46580bf0fd6) (w 0x171205fc337069a 0x20a41bb84f305f2 0x20c3a480750cc6 0x52c1bd824704ba)) (q (w 0x35410b8a3906fa 0x2fc31286a50d3a 0xeac06988930036 0x2fe011891d05fa) (w 0x189434e87331471 0x2fc0558893032a 0x35140dd898881a7 0x2afc06f84f3109a))) (q (q (w 0x247417e83ab046a 0x2fc05588930046 0x72c4c440d381a6 0x6b40da80ef109a) (w 0x52c0a3886f1472 0x2ac44980d30272 0x2ae011891d017e 0x2fe0a5813703b1)) (q (w 0x240c069c5270005 0x78442681a10156 0x8c48e8893128a 0x5a6378808281fb) (w 0x20a0b8c62f0151 0x224c0c0c17109ee 0x67407e876a833b 0x3f60b880831126)))) (q (q (q (w 0x21bc0ec8da71421 0x67648e82b51206 0x6740d0c1c50315 0x10f44ac419d928a) (w 0x21bc0ec82310e72 0x41240e783770ac2 0x317407e819d1052 0x18bc4d581710106)) (q (w 0x25ec05589030046 0x3a41f2816681fb 0xccc11c821482e3 0x3874715819d854e) (w 0x27ac1998225000e 0xc7a0d2c2250ca6 0x8944f581a501ea 0x245a0d2c6530d56))) (q (q (w 0xf2c14c81a9965e 0x1b243bd8753066e 0x16c42f185db0f7a 0x3ac481641af9882) (w 0x6e617686d6836b 0x3b320e5c6bb143d 0x1ae414441df8c42 0xe1434341e18f16)) (q (w 0xbcc45985e91472 0x3a1c293860b064a 0xc2435e80a514c6 0x8247c383d90046) (w 0x229c13587d90f62 0x7f432a86530c9e 0x1bec3c581f907d6 0x1e2a108c1e11132))))) (q (q (q (q (w 0x20c136865100b2 0x1660fc81e10422 0x287a0f0c6bd143d 0x8463c586bd0a4e) (w 0x226451c838507b9 0xa2421f82f3019a 0x3e1c35e8a1f14e2 0x1e2c1f581fd048e)) (q (w 0x782116c1f9115e 0x21f40f0c78b1c76 0x182a116c1f9045a 0x7840fc82110046) (w 0x1ae418741e1845a 0x41457941f98f16 0x1640fc81e0820b 0x292c2c5879a80b3))) (q (q (w 0x1b641308e2083c3 0x8b63d985e883f3 0x23a2035c4a300d5 0x376a127c90d025a) (w 0x210212bc2c50586 0x11342cb42598a4e 0x996227906084c3 0x215a133c74d0a39)) (q (w 0x6ae5d4880f0356 0x1752135d09f1301 0x8e615382a90472 0x245a136c52f0609) (w 0x18b424542838656 0x23c11d80368513 0x2d7c08b408f8116 0x13fc0bd423b94e2)))) (q (w 0x5e429480a082f7 0x5ee27f817b0046 0x13fc0bd8529033d 0xec4008417b8046) (w 0x28b8766 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,3874275668825586860071),(1,9298140915526728638496),(2,9335115470670290075762),(5,1080982120619196528),(8,98967590600843),(10,98967590600851),(12,14161666199),(13,12550291534),(14,12550824087),(15,1695879),(17,193),(18,14698537099),(20,8302021228150991855730),(21,5111721873477040855380016698351648),(22,1058448728715944075),(23,53199119357155449502834823),(24,995415378846400626),(26,106394327572154627270377504),(28,64987068548196707719053447),(30,1053956124741853319),(31,2535581007247792759326507889188896),(32,120409073901703),(33,7707939643711617854771332781965404),(38,132505111224489),(40,71939757227697407822217350),(41,309512515282083774287235506198),(42,14362001441),(44,94018043199622),(46,6494033124652429222027),(47,986391134141218973),(48,76473450493254742402875598),(49,8633859946850014077069),(53,117269973917192983598030929),(54,130853696258094),(55,132503030833198),(64,309519165923789312967666040849),(65,1425454),(66,626473226745130338876258680988),(67,7637740264971633303691),(71,62871522038249713900290182),(72,134154512908402),(73,1071953473639374865),(74,1080944732324888602),(75,129205167055002),(76,539789010548616072404778049552),(79,76170259573439080132739186),(80,878307491057958945),(82,14362820694),(83,12550865062),(84,9298244509314415820914),(85,138551015473266),(86,131956093378672),(87,1071959527262396462),(88,1823976541990764550),(90,8782565638935674197615564604915744),(92,63475173277808086433841299),(93,1017933376915988594),(94,3205006985500408448527927980851222),(95,9298023791699646570557),(96,309519165923766780676683456544),(97,990912328102273183),(98,55616380669045303061651592),(99,73751411801025943633633427),(101,1585335794821455904),(104,41875550185329618828039415127968317470),(105,9298172442923143487520),(106,103366643875954),(107,131952066846832),(109,104576031409769848825667615),(110,41875550224943700084874300167228350496),(112,102815881322631),(114,15772377263),(117,16779190318),(120,118210050777247),(124,1058459723630895255),(125,6936818041063652671602),(126,9298244504369499177074),(127,8154442781860782784658),(128,1058466322848080019),(129,131953946124400),(130,9224385467180545163422),(131,1085470326278955143),(132,9298212975317508284491),(133,102815746990194),(134,9298240006267967332527),(135,76473450403171753396813938),(136,9335070435771178877042),(137,8670987648569691291822),(139,116561924391106),(141,58034269075629479643529248),(142,5111721875293160009187239610023997),(143,139103389048946),(144,67706930159792552986853409),(147,14942272545964605792262),(149,1013423728632242329),(151,5111746643766496111482519551737903),(152,20771357879775374448641879478292946970),(153,137455127355423),(158,788225053955506321),(162,76171551088751611135877327),(164,29318849468124207614500886),(170,11584848044704326213661),(171,15705227370),(172,1008901984646594639),(173,3772914467097409416087126382215184),(175,113809922727967),(177,16846266539),(178,118211191783577),(179,968387179649851506),(180,15771516974),(183,12685058214),(184,118208171499634),(185,124259445153906),(187,1008919577906888800),(188,123708078530705),(189,15101255713),(192,9298244493917830397983),(196,1008911879311458337),(197,1085491218274844829),(198,8855419053355559501905),(203,458071970269077539887304269856),(204,84122774093854),(205,48060520500441234064810012),(206,8781460923237484773526),(207,864778000075456545),(208,1085491218274836637),(209,7158183480144126066802),(210,15772016775),(211,15570804917),(212,8633941019883402027051),(213,7084252369418885275673),(215,332154473928395840881225806355659590328352),(216,13023883251232220504134),(217,8855365002463449587776),(218,62568368277671967506710666),(220,8458383812525527391910618359816218),(222,1139532216458084546),(223,1080969475833340048),(225,1841990940500246534),(227,343044507239979073989135416893476788502544),(228,16980508853),(229,963850593868234867),(230,9298140911124588765262),(232,940939013525403961419945697309),(233,1008911880251736097),(234,111225787599529899735916561),(235,7383693401798483610300884095459404),(236,1135012671697158205),(237,9261130278809323151424),(238,87421711687815),(239,309519165923820841466545692704),(240,9335178521613486735518),(241,15089589791725851959306),(242,37782916774043986778521632),(243,8670956121169920614514),(247,255045873156951779398740230154),(248,7018308004812538888719964559761467),(249,34458075442046894512341010),(250,113259362172975),(251,873790146729820294),(252,8781713157805120544907),(253,873796743799586950),(254,124804368777350),(255,18943669410322057190275958781101072418),(256,14905419600110310195234),(257,15101165762),(258,873793445264703622),(259,873797843311214726),(262,7822351843439679127697),(263,97866602299439),(264,123704857149574),(265,27506087995559712257204246),(266,1071955679106138280),(269,810745251450986635),(270,1324083581899038726),(271,1013430325701976209),(273,8781587041621451612299),(275,131404190081138),(277,50180425894265383641185104880162127906),(278,1855545175393820704),(279,106394327572168921727565936),(280,623989789920897730672067838097),(281,309514329630138468605683499040),(282,102814673191026),(283,129204361732241),(284,1071958428220776614),(285,968390482211733654),(286,9298140915528608497696),(287,101715027239046),(288,8634058125027579388042),(289,1053962723757801586),(290,7527145367272760164486),(292,1049462972622454898),(295,8043645209524696244251),(299,8264938578374802260001),(300,118207701319704),(301,130855776919750),(303,18136064199188913963876374),(304,75565944323166493513826443),(305,71031550081334360185036946),(306,75566645434552033419305099),(307,8043748798918967836787),(308,8633923006042031358066),(309,1008911880251293729),(310,1008924526917173281),(312,1071974372951154827),(313,68009678276660909224493103),(314,562081301574764766021884788850),(315,1012721393246282214481181491225),(316,87421711687744),(317,118211325837459),(318,963884131456082059),(319,58032387354604975325405231),(321,4746559263381889697719562751402031),(322,16980598874),(324,8781605056019760169105),(325,1139514620849135755),(326,1008911880117485601),(328,8080538682834816122944),(329,968376186211197043),(331,11584825526706122383386),(333,1058470171944280203),(334,8855274878243026100282),(335,123323420671525002857275424),(337,76171219020324040940814530),(344,1139534965303902322),(352,2271877479334687806636249575604240),(356,842274297066209394),(357,4827646794002693063326945631272986),(359,37782916774041237999403034),(360,128657290059890),(362,846779544417386610),(363,842260551895662620),(365,14430077122),(366,103366643507314),(367,1085466478256726161),(368,15100788766),(369,8855419042361449373723),(370,58034306104244307782770747),(371,34155733428283682287116320),(376,1630359),(377,139103389237362),(379,12148170866),(380,1085498914386649202),(381,12550561906),(382,12550824050),(383,12013690994),(384,16912449651),(385,837768498751094899),(386,1008911880251703329),(387,1058466323049865370),(389,109412398870107956041179215),(391,15973703794),(392,72846562344926566835159185),(393,1597555),(394,13023964301730452537376),(395,1085498365973209227),(396,1008875042853593179),(397,1932112966128984096),(398,80273610948695),(399,14362820723),(400,87421711728779),(401,343044507442738779007729504566237886537760),(414,14362820711),(415,986391685037965471),(416,12147957907),(418,130853226291246),(419,16107880560),(424,29319845736432572427624479),(425,326708294806515845435940535640251162910752),(426,12765583798203610259485),(427,1022419930287661190),(428,6862837375895211745338),(430,7932942225991166812295),(431,9335133493865563725938),(436,8781587041618364645515),(438,118210050769043),(439,8080642294216836841666),(449,71938687199414003157778566),(453,128657491665010),(456,1134992874849968189),(457,1787984033285242952),(458,2028456387322359838346022978994186),(459,123705729720467),(460,14362574876),(462,1008913531800895521),(467,8458383812525527414428616496734239),(468,106692315775975040398090319),(469,16845856882),(470,76472712515388358385926258),(474,12987503185538090393632),(475,9298023808194401697969),(476,76473450358120912306700461),(477,123709890977894),(478,981902930159394931),(480,1017933926738837618),(481,7362824205291480153206371719323709),(482,139103993192562),(486,41875550224951558102990071812973871160),(488,1139531116677972082),(489,120407261962387),(490,72846562295384771910828192),(491,11946631318),(492,1126024165750882418),(493,8634058125027579388070),(495,626468390303955091414225977458),(496,9335178525463321165938),(497,10671595667),(498,118211392725106),(503,309519165923789306921090285597),(504,120410953334931),(505,9335151508813828956274),(506,927847086958968896),(509,589330188904032766929134772358),(511,995415927595483293),(512,13691797657),(513,123709085573314),(515,132502896615563),(517,37782879876059936313434141),(518,8338914716297001484391),(519,16980492402),(520,41875550224953371713215537228148113440),(523,2535541388329872973888874172645402),(525,1002817873374779577945752330262),(526,968389382431228038),(527,29319661228462737555980310),(528,1139509673315336306),(530,9298240005718076661856),(532,12550766727),(533,8597146622480107257990),(534,1139532215182966941),(536,1085496717511073962),(537,1139513521673158810),(538,968376734893260864),(539,936859234150260876),(540,128103306305670),(543,118207634554944),(544,940872213031940002235445379123),(555,72846562236837976755003565),(556,8892389096105144869032),(557,16107970672),(558,8043645193032022056987),(559,1053962173398212746),(563,309514329630111447007919161370),(564,1747451636638908488),(565,1558330689396105298),(567,139102315233394),(571,137455329632370),(572,11142342363015744405542),(576,455589439917763151975300726815),(577,113811266068615),(587,968376734893449351),(591,309519165923708233881460408337),(596,1837523629186318408),(600,132506990534857),(601,9335038905077705801922),(603,120410953375858),(605,1751918947952836614),(606,9335178533160976089269),(608,7158178969948368552070),(609,6369256037378551627566080588136495),(610,9335137975471468421265),(613,873792346625597578),(616,15089702383366206349318),(618,76473782525626574523875516),(619,12470512451469814947858),(621,118211795902578),(622,8302003220902327795859),(623,120410819158130),(624,117112149532786),(625,16846119026),(627,118211661160562),(628,120410684416114),(629,1013426478418247825),(630,1085484072456282306),(631,950373334452945035),(632,8781460923787441963176),(633,623997344747949569275357003930),(634,1823983689890258962),(637,97318390079534),(638,102816351092904),(639,14429708321),(640,1126034062429274226),(641,14351832620417824284678),(644,1008911879848075288),(645,5111761502069282085085691826634816),(648,94905288935630121780789279),(650,14161600646),(653,986406526230118514),(655,1126034062429536370),(657,123709890773149),(662,3579082717203525926944),(670,1013424278388080797),(673,130853696225326),(679,1126034061355532402),(680,98967590625448),(690,16846250098),(701,1013431426891710658),(705,619036518643388704525888225426),(706,792717657191358603),(710,139103322218610),(711,138005152817266),(712,9224426000128558121099),(713,16980598898),(714,8634058098081557733406),(716,132506252435663),(718,1139542658999722098),(719,1013415479879106593),(720,16980549746),(721,9298172442926029996188),(724,14362239079),(730,95668250337427),(731,9298289545313575714931),(732,16443416690),(735,1859699),(736,932347939015483531),(737,124258908332146),(738,15973441650),(741,1058448727105167474),(743,1085484072456175761),(744,75565907470199748631527538),(745,8302025741648572702865),(750,139104060407922),(756,1585329197751590944),(758,1139544861982818418),(760,57491484122092335728539755907505143818),(762,1013423729169129617),(766,123709756268701),(767,932341891634405515),(769,1053939631262097546),(770,11677589535),(772,9335137999663006326960),(775,102815478497394),(778,9224358427989453955211),(779,9298240006266692165771),(780,137453047816306),(786,101165741269106),(787,27808651491859996669722653),(788,1126024166489366642),(790,954878033860771985),(791,16175161458),(793,139103388999794),(800,1139543212648136898),(801,1071955679173271724),(802,1130536011514323058),(803,75566866754955670596518002),(804,98967590600871),(813,1589869078779486234),(816,9335070434673949311090),(818,9298167939323516395550),(819,842274297066356850),(820,137454121820274),(821,15772278898),(822,990912325082046578),(825,107212048482320),(829,1058466321505804402),(830,34156139369243294849949728),(831,1085498366778532045),(832,6862972504228286742643),(837,837760800223543411),(838,124257364779122),(839,1008911879848984609),(840,1126024165750939762),(841,9298239978227333652595),(842,1099002568590942322),(843,968389382431506582),(844,139103388975218),(847,134155586723954),(848,103366643761266),(850,102816686588018),(851,139104060145778),(852,9039742366814112497779),(853,15973834866),(854,139103791677554),(855,986406527370879090),(856,67706930105748257946779681),(863,224308023312470),(869,139102986403954),(873,137454121558130),(879,1753203),(885,13825368142),(886,264946977058585753522872246294),(887,12483190842),(888,15772016754),(889,16980467758),(891,837770697506103411),(892,12885844032),(896,1071974372951539846),(897,842268797897326706),(898,1126024163334709362),(899,1126024166086172786),(902,15089887040847405711394),(903,279807093454649707523289243680),(904,3514655),(905,3547451),(906,309519165923766794971811274812),(907,124259511984242),(913,1126024166355148914),(914,65894390196772981538078835),(915,71939166909345409331716210),(917,3383583),(919,1126024162059640946),(920,990912328974811250),(922,3547423),(923,1139539910891774066),(925,102815746965618),(927,9298140900131283918875),(931,1135034661795692659),(932,19647258394225192691089440),(934,119860928594035),(935,8458383828544200429253268336779290),(939,1080950781652107311),(945,3383611),(946,3416379),(949,1134986279256449055),(957,3547457),(958,11806208973589243486237),(962,711649014735487006),(965,80273610948710),(967,1080967826767257767),(969,34156139369251542462447686),(972,7707909931336695836263705259753531),(981,3514715),(984,1080944184179867760),(993,3383655),(994,29319845686888028321480733),(997,3416427),(1003,8153897765481631580192),(1004,1053922586415644778),(1013,1917155),(1014,16040878255),(1017,264946977058590268120166260767),(1020,11585118278274758623261),(1024,3383659),(1047,684627416971264024),(1048,1071987017402409165),(1049,14429708315),(1064,1418702609883955260),(1076,106693237896980102620905498),(1081,11678310537),(1096,8265006121920630620221),(1100,837749804301860922),(1102,864771402066083904),(1105,1071971074416681099),(1107,927821796849270862),(1111,981864992377716826),(1113,1008886590141939808),(1114,309520072249192106574746091552),(1115,1080969473349263407),(1117,1085498366912733360),(1121,1080987069696835665),(1122,67706930240863943483523105),(1129,9298167922280885215325),(1131,105563720744993),(1139,118209849499795),(1201,708166386865487349836331925536),(1230,16980492475),(1245,130855776895177),(1246,79171682689055),(1249,10551947470165694996502),(1250,129206509478033),(1253,8264979067335235330075),(1254,3383599),(1256,981886980193509403),(1259,8855148803293056737310),(1262,34156139261156903793066016),(1263,129360597014754399646646298),(1270,11806425149669892284448),(1273,10738720915),(1274,67705232969259177191153689),(1276,123159665287320),(1278,123705729663121),(1280,14429708442),(1283,109962371203209),(1292,3121505),(1296,3514721),(1301,29319845686869884500394006),(1303,3383643),(1305,2842939),(1307,309519165923766794971609792538),(1308,1134987379708313724),(1317,137453719216323),(1320,837755299443515453),(1325,3416445),(1329,13087531094),(1333,120409073901718),(1334,968356393055764614),(1335,102815008735371),(1336,14430003350),(1337,16778911919),(1338,14429716639),(1345,3416411),(1348,117661167575174),(1351,1071959527463968907),(1352,95668787273862),(1356,837756402579324955),(1359,102816686530707),(1360,9003020035797189853336),(1362,3481969),(1363,1135030266030686301),(1365,1932106369059119136),(1366,1080987070167130256),(1367,118210050646150),(1369,34156139382775536758947882),(1373,94904624852840169098043423),(1376,132505044066449),(1378,19647258443769736931311642),(1388,87421711687819),(1391,1715904447336824858),(1392,9224444022773874122891),(1395,1008893187614048303),(1399,15570739350),(1402,106390084321065885076029457),(1404,1080943079768596527),(1405,14020088508102268911676),(1407,16779190507),(1412,118211594215559),(1419,120407194779795),(1430,129206979256459),(1435,34458075464564892649193495),(1438,120407261962379),(1448,123705729695889),(1449,9039899997201130422428),(1456,995408229403074696),(1458,932346289680801930),(1462,1126020317460406426),(1463,10551929440923711389721),(1473,16175194158),(1478,15348200029416728420384),(1481,3579028655864109285398),(1490,3579082731498653351962),(1491,76473782534648069174714573),(1492,702645114417717281),(1493,72846562236837976755011757),(1494,13577312604388663763017),(1495,102815075917981),(1497,120407194837137),(1503,97318457368710),(1508,11342651527),(1514,11585037196439035723823),(1515,111225344855148633803726895),(1516,10738720921),(1518,8892402616800571138193),(1532,1562802403186180128),(1537,9224430503728185491661),(1542,130853629141137),(1550,76473782561672416254984396),(1552,4612172457219889520669),(1553,87971601817739),(1554,124805241299082),(1556,14631461015),(1561,76473782548160516921622733),(1564,981886983818403975),(1568,4169432588351288246304),(1570,14429864089),(1574,9261229409685554659462),(1575,8781614063769106317451),(1576,19647258430245742634549270),(1578,10738720903),(1580,1445724207648178236),(1582,9298212957725321977899),(1592,544757697290793403921059741836),(1594,3579082717203525926941),(1597,14020088509751939129436),(1598,1558361475721682970),(1608,6368958896100940945220405467365416),(1614,864770297587687455),(1622,87421711761553),(1623,37782916796570231252451357),(1624,9335178535360469369037),(1629,11806479192865622130720),(1631,11806479192865622065184),(1632,16980443317),(1635,10671538209),(1639,37782510941170765541015584),(1640,16980517099),(1641,8855491084563197567006),(1646,70730204191756075540758662),(1649,1085495614979235974),(1655,1139544862318485724),(1668,118208171556999),(1669,75565021909394468753326214),(1673,309514329630138468605683433504),(1674,14020088505352482938909),(1681,37781330205425513064038426),(1687,132502896590993),(1688,309514329630138468605683425297),(1690,119861130453138),(1692,34458075581661781965504552),(1700,3579082731498653696032),(1701,71032730812578761746538634),(1702,1013430876330262673),(1707,9224218816400804126867),(1709,226505905635360),(1710,94905289007702009469853725),(1718,19647258443765338347929626),(1720,873796744135131270),(1721,8781704123664878059675),(1726,309519165923712737481087778833),(1728,8781523973630522900614),(1729,13893132463),(1733,1135039063399309484),(1738,309519165923789295375412863002),(1742,15772278971),(1743,72544330835984662687989904),(1752,96718677547955175890878481),(1754,87421308977238),(1756,87421510303830),(1763,14362927238),(1764,1008905284121591904),(1769,16040943662),(1773,1008911880251637793),(1775,14362591262),(1776,7600896314770914394139),(1777,240188176272882659873069162527),(1778,1585335794820972573),(1781,927847086958313519),(1788,986391134678106271),(1795,132502896615594),(1796,97868280176775),(1799,104879849167558158858846234),(1800,132502963740838),(1801,7084391984856363483200),(1806,8781487944835316105354),(1809,118209446469678),(1814,927843787483856943),(1816,118209446797447),(1820,75566497788544600430035082),(1821,968361340858089606),(1826,16175194339),(1831,8892141388779454971934),(1832,10604142622),(1834,981870487519322139),(1835,873801144060690566),(1836,12987016787981905813536),(1845,12765628834750780792858),(1848,129204428857483),(1849,9298140884736309698590),(1851,8043694749126906568850),(1859,675620217716523094),(1862,96768768655403),(1863,16980467887),(1865,15033327712),(1866,96768768688297),(1868,79171682951199),(1876,15772115119),(1878,837756402579759239),(1881,279807093454708262015361998880),(1884,235851754471456),(1891,1058460275534545071),(1896,968387179649744979),(1899,11843372707404541820988),(1901,87971601817747),(1905,104576695564622343550132250),(1906,134156526223510),(1911,101165808476307),(1914,15973605571),(1915,7158165459148681134218),(1916,8781523973631395422346),(1954,309519165923789313519502458912),(1955,309519165923789306371401580573),(1958,842272647530389643),(1963,1139544861982556347),(1971,9224430507025579237546),(1973,16174669993),(1978,15235227820),(1985,927840490828922958),(1989,101167217819795),(1990,14630674522),(1991,873799492578656390),(1999,8265123242997524987979),(2000,810742502202146832),(2001,837748700830187567),(2002,15704416362),(2004,98967590600806),(2005,5111786262684194522481567974113414),(2007,1053929183887835183),(2011,1008919572671488031),(2013,1008919575893114927),(2014,11806425149670160719904),(2015,109412398870107956040917039),(2017,279803768724178326555694850080),(2029,981863889644150815),(2031,29319845736439718850330655),(2032,309514329630133965006056054801),(2033,927843789497942074),(2037,837748699420811295),(2038,927843781712404511),(2042,101167016509487),(2048,16779190447),(2049,14631485530),(2052,13825138766),(2054,309514329630138465305336471574),(2056,113255536517151),(2059,16108036264),(2060,12765583798204147130397),(2067,10671562897),(2069,129357461045743320324898842),(2070,932341339932147846),(2071,14362476560),(2082,1085497268340654256),(2086,792357796324418850233786949664),(2090,37782510941182860168790047),(2095,1445717609303105568),(2101,6973711525362110013470),(2102,8855491110951476633678),(2104,1135020365459718191),(2106,13614206068893428342816),(2111,9298212975316300472413),(2115,113813011087441),(2117,14362869824),(2118,8043645193034236928064),(2120,8892267487367984668808),(2126,79171682951215),(2132,8855491099955487432747),(2143,12885614656),(2148,7674638261116592070796),(2154,16107069552),(2158,9298086840441269624910),(2167,139104395944111),(2170,9335151509363249029277),(2175,118208171581585),(2176,16913186940),(2188,11585361481450796834863),(2196,4462655056206179551408873255616652),(2199,120410952949894),(2200,118211661258899),(2202,104876713198547078530416663),(2211,954879131560116373),(2216,69291121041790809157195973726378098714),(2217,8781704123664273850414),(2221,12765561280206010277919),(2222,27808651527885493341773846),(2231,15237492540627860709402)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576109 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13fc0bd802304d9 0x9b6150808282f7 0x136c147c5b90121 0xa9e16980828543) (w 0x23a161c6350bb9 0x94404142c5886e 0x41e083808284a3 0x20a163c3150195)) (q (w 0xe8407d4097812e 0x381c04140fb84ea 0xba64e5896c84eb 0xbae1748d231311) (w 0x1872184c4470911 0xc3600b83e900b2 0x2e2056c0ad0f61 0x13a417f80d9027e))) (q (q (w 0xc5635e826a8173 0x1b2193c2ad0169 0x4c108432b8556 0x23d477188fc8693) (w 0xe6e510902a86ef 0xa7e19c870d053d 0xe860c186f11fc5 0x50c2ac826106dd)) (q (w 0xdbe14f8cba84c3 0xebe0c1900102ed 0x67a05cc0b90241 0x4ae0ca812b1a9a) (w 0x189a030c64b00c1 0x1b345d343b18ad2 0xf6e1ed8082879f 0x296c288844122b5)))) (q (q (q (w 0x1dc43b98763145e 0x31641e343dd870a 0xfe6276848c87cf 0x38c419982f70471) (w 0x104e03f816885ef 0x3d4329822505ed 0x135c0e1879c85ef 0xf601e80828387)) (q (w 0x20a20ac71113bd 0x14142d244278906 0x1abc0f385830862 0x10be25b84e3001e) (w 0x23ba218c58f0df9 0x28643cc429d853a 0x10f41a844378b5e 0x36c34281d686a3))) (q (q (w 0x21120ebca830f96 0x75c39682770a5e 0x158c1c984a90faa 0x3e944c588b906a2) (w 0x4b432c86b90dbe 0x43d20ebc493092a 0x34bc27881630d66 0x193c80082d3181a)) (q (w 0x1fc43384c50106 0x1cc2b085691042 0x3e9449a843d1bc6 0x1bbc37581d70d72) (w 0x1862df86e100c2 0x81a0ebc34311cd 0x16dc22c8e7111ce 0x20c37b90010526))))) (q (q (q (q (w 0x24d403f82ab066e 0x1ae43758cbf1976 0x41542b380a507ba 0x18603086ef0602) (w 0x158467787eb07c1 0x43c0528fed1fbe 0x164c23b90010106 0x2f7427842078b42)) (q (w 0xb4c13bc64f009a 0xe2c039880d0b9e 0x14847f680830de2 0x23bc4768183047a) (w 0x81c0c04351840e 0xe9c3da80ca8303 0x115a103c3850aca 0x1343278fa11026))) (q (q (w 0x29c419482488727 0xb4c13b86771c22 0xe2c052864f0726 0x81c03986050493) (w 0x13422b8f8284ef 0x1da2026c9210c9e 0xe4e1b2831b8636 0x254c0268083049a)) (q (w 0xe2c1c2812d04ee 0x334434404d840e 0x124480685af04ef 0x148410387eb009a) (w 0xe1482a8567014a 0x1841a8812d0302 0x4ca030cf8d009b 0xb6a099c9490b26)))) (q (q (q (w 0x25220c0d0450c62 0x127412442078826 0x173c12443518922 0x110649488190827) (w 0x1102076c0ed02cd 0x1484302850f00e6 0x18410387eb1292 0x184099823d009a)) (q (w 0xc02026c183009a 0x9dc80640619d1e 0x4354099c49b1cb2 0x20c03083850ace) (w 0x1bac377812d00fe 0x36c0668ed080c3 0x8b43958a2f1386 0x1bbc86a8fa502cf))) (q (q (w 0x1baa116c2930dd6 0x8b4041844180fe 0x3e3436f804d00c2 0x8b616182da80c3) (w 0xe1465f83a70ee5 0x248415b822d12b2 0x1bc4041807f12aa 0x4402161c5650062)) (q (w 0x3a3c3024443a0aa 0xb0c05290090886 0xb0e030804d0742 0xd3411085170665) (w 0xea21d0c11105e6 0x159c0ef85af0bae 0x29401883a11206 0x23f47f686bd0106)))))) (q (q (q (q (q (w 0x23ec47788ff053a 0x59a1d4c7eb02e6 0x59e4d589af013e 0x269c0f891350dd9) (w 0x159c099812d0306 0x5cc1d08167070a 0xc41d4812d0fd6 0x2cdc28841338c0a)) (q (w 0x1cd43898cbb1386 0x1ffc15e82bb0ef6 0xe148368afb03ca 0x25544a68959039a) (w 0x178c356416792a6 0xdf41a680830cfa 0x1b2c08883a10c3e 0x4cc4aa8167000a))) (q (q (w 0xea43f581730062 0x4ce2c983e0800b 0xea400280a50886 0x18402682c30fd6) (w 0x8dc6068214800b 0x1f0c2fc85e082cf 0x1e4c3f287db016a 0x17942048bad043a)) (q (w 0x140c05884690e8a 0x277415d82bd00fe 0x20fa058c1250252 0x10543d980e7053e) (w 0x22b40c38c510e56 0x277a094c38512de 0x4a40e6c0cd1556 0xaf415d807d0162)))) (q (q (q (w 0x18842b9857113ba 0xe844bd8385086e 0x1fc04188f30062 0x25bc0c6894912ee) (w 0x5cc4ba8973115a 0x1480182070fd6 0x562002c04d00c2 0x252c0c18e930de2)) (q (w 0x104c40d404d800a 0x564287892d00e6 0x1fac4a581830a42 0x34e2030c981067a) (w 0x1d942408511057a 0x84c39683370496 0xe144e1805304be 0x36c04e81c280a7))) (q (q (w 0x277c03c87ab00fa 0x28dc2b58053019a 0x22c41d08989070a 0x252c018850f12fa) (w 0xcf40b98f9f12da 0x1844c28fb70106 0x1343f589831d26 0x1447a898105d2)) (q (w 0xb4c0b18310800b 0x1cc32788211a5e 0x181480086b90a42 0x2bbc10a404d8dbe) (w 0x155c28b901704a6 0x1bec2268c0d054a 0x50c2908261022e 0x9dc05e40538a56))))) (q (q (q (q (w 0x162c72c8a511532 0xa2a030c49b0ac2 0x156c0bf804f1d2a 0x15e367814300ae) (w 0x7a2058c34d0ded 0x17426c914700ae 0x86c0088591188a 0x1b3c0e480610606)) (q (w 0xa4c3c5829b21aa 0x15e05885bf0d72 0x219c2b082ab00a5 0x18841f78f4513ba) (w 0x208402b89a5070a 0x1e2c14d8fa500e6 0x1bbc2df81830526 0x126c35c800507e2))) (q (q (w 0x1b7c302804d21aa 0x1faa026c3130dd6 0x912029c2f31d1e 0x15e28d8b6d01ea) (w 0x17627184b701da 0x1a5a05ec65302cd 0x2e4c06680db8d22 0x454094c0bd0fd6)) (q (w 0x1864039880d00ba 0xa7435e80a5096e 0x138c800818311f6 0x1344094882082b3) (w 0x1afc24d807d00e6 0x143c80088b91342 0x1f627184b70c32 0x4a632981e70705)))) (q (q (q (w 0x2db42d2852b07fd 0x14c29084e30ab2 0x187c0ad4163896e 0x4a4461882903f2) (w 0x194c17b80bd0706 0x2e4c24d886a82b7 0x103406681430292 0xbb408a84b7083a)) (q (w 0x1a5a0a4c7eb0782 0x1a540a480f50d8a 0x1cc0b1815b0fd6 0x3b430c805300fa) (w 0x138c8008183096e 0x1f6002804d02b2 0x11cc4fc859d2191 0x1fac60e811108f6))) (q (q (w 0x72474780610bda 0x18627190010b42 0x1a8c08a885106c5 0xf6428f855905da) (w 0xe5420f414989c6 0x1e603c8125030a 0x133c03c81cd1725 0x15842b885730292)) (q (w 0x1fac4cf86211e8a 0x18488083850de2 0x262c45c80731042 0x2941a386bd0936) (w 0x40040c1815900fa 0x186002804d09c6 0x15841c28f451271 0x24f451c80591ece))))))) (q (q (q (q (q (q (w 0xfa44768a4b03c2 0xfb40068013002e 0x138c0c1900100c2 0x15a02cc005009a) (w 0x181202bc4b709c6 0x248402e405980b2 0xaac0c0895280bb 0x1dc41b283c9049a)) (q (w 0x2484396872b0eca 0xb7c121406191de 0x194398808d0896 0x8ec75680210b12) (w 0x61c066841d0a3a 0x1c440a85cf00c2 0x25641c2805d022a 0x60c80083d10106))) (q (q (w 0x186429088ef1242 0x254a02ec4e3096e 0x20c453803f03ce 0x378428d816301ea) (w 0x3b4477894d022a 0x18649083d112b2 0x230c06690dd1455 0xbdc05e841d0252)) (q (w 0x3b425b89210306 0x158456f86e680cb 0xf640a486a305da 0x138c3f5906d0d2a) (w 0x24841e88959096e 0x2c24362833280f3 0x334176841d0122 0x1c443b1818706c6)))) (q (q (q (w 0x20c7de902b0ee2 0xe14030807900ca 0x1744aa83d112b2 0x138c0c184b70c32) (w 0x254419e88ef1242 0x136002804d00b2 0x138c1d740599d26 0x176026800500b2)) (q (w 0x160c2d282651b15 0x22cc0f3872703f2 0x12dc27182f70ca6 0x2d41948e8c80c3) (w 0xcdc15582bb0d2e 0x1b941f381e50ffe 0xf040a486a30ac2 0x1843f584250d2a))) (q (q (w 0x3b425b898512fa 0xf444c483850a42 0x60c0bb88f5125a 0x1644c0805d067a) (w 0x300a002c005009a 0x35c41ec40598db2 0x4c186405d8032 0x16042ab4061801a)) (q (w 0x4b408c892910b6 0x1961f483eb022a 0x63c4f981b51ae5 0xae404040798caa) (w 0x18842ba8d1480fb 0x3954735899e8233 0x884041412592e6 0x56612a80828253))))) (q (q (q (q (w 0x20a0adc2250105 0xaa40414167859a 0x60612e808282ef 0x20a0c1c2950cad) (w 0x170404141858caa 0x6d614a8a90831b 0x199a0e1c7ed0105 0xa5434041cd852a)) (q (w 0x7c66c0808283cf 0x20a0fccd830105 0x387404142079c9e 0x8766a580828427) (w 0x20a110ce090105 0x3be404142259dee 0x90e5398082846f 0x338a122cb650105))) (q (q (w 0x2a3c041424b852a 0x95666e808284a7 0x20a12ec42b0105 0x3b1c041425f9aae) (w 0x996754808284c3 0x1c1213bc2950e05 0xa541b6428b852a 0xa7614a85b48537)) (q (w 0x20a089c2950225 0x342c04142a58c2e 0xae687780828553 0x2efa15dcf6b0105) (w 0xa5443942bd852a 0x18e14a80628587 0x9ea166c4590105 0x854041427b852a)))) (q (q (q (w 0x9061208082842b 0x20a169c4070105 0xa5430141038206 0xc3630a80828607) (w 0x20a043c0870105 0x190c041427d84fa 0x39607280828623 0x9a207cc0f90105)) (q (w 0xa541644269852a 0x4360868082852b 0x20a164c4c10105 0x86c04142cb8596) (w 0xc4e2ff80828437 0x20a1b2d02d0105 0x35cc04140f181e2 0x3ee07d808286db))) (q (q (w 0x20a09ec13d0105 0x2a4041411d823a 0x27e04f80828153 0x20a0cec19d0105) (w 0x95c04142398472 0x6960d2808284af 0x20a1a8c3510105 0x2c404140bd817a)) (q (w 0x92612480828163 0x20a1cac3a10105 0x14c041407980f2 0xa4e149808280a7) (w 0x20a0b1c1630105 0x5ec02a408385ee 0x1861f6806080ab 0xc217bcbf91cd5)))))) (q (q (q (q (q (w 0x512116c22d07a2 0x8c6f541458db2 0x4ae291812a8743 0xea60e284030a79) (w 0x18432583cf0c81 0x9821d7c64b0d9a 0x2212130c4ab088e 0x12ca1ecc02301a2)) (q (w 0xf8616d83f7088a 0x17721f3c5b70df9 0x1de430f8a21076a 0x3aca1dacfbd0e1e) (w 0x1b2c35385610c3e 0x21fc1dac3b506fa 0xfbe43c8885111e 0x2eaa087c3d1021d))) (q (q (w 0xffe5c183f180de 0x19d2151c67f0545 0x138c39144079062 0xa8e32682a28813) (w 0x2e0c26382a707a9 0xa8e20482a287ab 0x109c10981bf0339 0x70409a836502b6)) (q (w 0x64c0c881850046 0x564195419d8642 0x75c1ee8015197e 0x222c4b9878b0ace) (w 0x1ae447d8915134a 0x1bcc0588023047a 0x16fc0c28145003e 0x51674986f3054a)))) (q (q (q (w 0xd3c1a180bd03d9 0x6440ce82a5048a 0x8c0a280f90de6 0x18b427d808c828b) (w 0x10b40348c7103d6 0xb6c297803707fa 0x2c400f80230a56 0xb2a034c3b30392)) (q (w 0x1a452888670ad2 0x260444589d11f52 0x1ae447d8915126a 0x1bf414286cf0dbe) (w 0x2c40c280230392 0x12446be882080d3 0xb6c222848b0512 0xf9c49a81850a42))) (q (q (w 0x245447d89a5030a 0x435436f86b90046 0x1a60a280691f4a 0x13ec31680670119) (w 0x6741fe803703da 0xb6c297852b0322 0x7e400f802301e6 0x61405881c9042a)) (q (w 0x2c5c0f84159863e 0x7e40c28025046e 0x1a40ac83e7037f 0x1a60c28145003e) (w 0x1c5c0f8414582d2 0x5660c28ef5004a 0xaac10d80811019 0x61418983108383))))) (q (q (q (q (w 0x23d40e088f283f3 0x70647e88ff1206 0x84e55387c510dd 0x15840be816503d5) (w 0x39dc02484491bc6 0x31c20b2c0230876 0x133423a852f03d6 0x26ec2458d9f155a)) (q (w 0x20a4253821302ca 0x3bd4011891d12f6 0x203c040890c82cb 0x75440c417d922e) (w 0x1ddc5528ccf12ea 0x8c0b2817d197e 0x17dc0f2416587b2 0xb8c2b384171a46))) (q (q (w 0x24644d38977135e 0x5961ec802302ca 0x12a462881e304b1 0xcdc1a784630ad6) (w 0x12044ee81e5094a 0x2624174881b070a 0x22c44be896d084a 0x7040b2890f130a)) (q (w 0xaac1db821b07b2 0xb440f8803b03f2 0x61477a840f0046 0x1fac00f815902e6) (w 0x56411e8069028a 0x103c00f81450fd6 0x7b20a2c18500d2 0x6440ce80870a5e)))) (q (q (q (w 0xf940798a0106ca 0x44a2043c01f0046 0x2440f685b90b36 0x5dc00c80df0652) (w 0x11240c983b70436 0x63c0fc804f0092 0x1c0412a800f04e2 0x5a43f58173010e)) (q (w 0x51400f840f037e 0x3e0c2802300d2 0x2f200cc3dd197d 0x376c18281210682) (w 0x3e40c84049803e 0x6540118b2d0092 0x63a024c00f02f6 0x1aec02a406984e2))) (q (q (w 0x6140348078810f 0x902034c17b032a 0x95c189806d07f6 0x21c0ac8173042a) (w 0x1a43f58ddb068a 0x5ec0c280230092 0x1b7a007c00f003e 0x1aac00780498a4e)) (q (w 0x941ed4069830a 0x2a2203cc18522a6 0x123410183f70a4e 0x1a401e800f0806) (w 0x45a007c1851dea 0x97425886c90a0e 0xb6c38086110c0e 0x61477a82cd0686)))))))) (q (q (q (q (q (q (q (w 0x2c40758261003e 0x33043244069801e 0x13c03c827504ba 0x61438082551b8e) (w 0x1e600782b9007a 0x85422481d714d9 0x96c1ff848b05e2 0x1e416d85210956)) (q (w 0x1a401e800f030a 0xf60c28ef50162 0x19fc03cc2db0dbd 0xf42db81850163) (w 0x3bd400780eb00d2 0x1bc0fc403d830a 0x1a600782bb0022 0x3bd412a82d103e1))) (q (q (w 0x1384147406f830a 0xe2c034806e817b 0x7c075816909c6 0x30e2007c00f007a) (w 0xf6077819303ba 0x280410780b303cd 0xbfc107406981e6 0x8c0d4406f81d2)) (q (w 0x22cc0748cc68167 0x1ef207cc19518aa 0x2f641464145864e 0x6540c4827902b3) (w 0x5660ca815882cb 0x1e20bbc0230df1 0x194436683cf00c2 0x159c00c40798b7e)))) (q (q (q (w 0x1ae415b8973134a 0x3c2df811321aa 0x5dc03c8e511d26 0x12b47f540198dde) (w 0x18422a848b05b6 0x1e600786510aca 0x139c17f84310121 0x29403c88990e0e)) (q (w 0x7c47d88770d7a 0x1e632880190aca 0x122a0bec0190789 0xc1c09f85a508e2) (w 0x3eac17f84e9017a 0x7c012845100a2 0x2f6328856500c2 0x1c440789c505b5))) (q (q (w 0x3c01188790006 0x4fe328856500c2 0x19442b2806105b5 0x1e400c80bd0006) (w 0x27143b5418982fa 0x27147ed419d9126 0x1dcc1c28565074e 0x3420d4c2b7197e)) (q (w 0x67401181a9138a 0x271457340d1801e 0x2f4007813f01a2 0x62400c807902fa) (w 0x644e287568033 0x12400cc00f0312 0x16841f9820280f3 0x1e42b280610032))))) (q (q (q (q (w 0x137419e40618ca2 0x7f42be83bb0202 0x44c012845100a2 0x64328801f001e) (w 0x1e6293823c80a3 0x6602880610032 0x371c3168309022d 0x36406285350066)) (q (w 0x5ec00f8b2d0242 0xd3c6ed839d03a6 0x640118033860a 0x167c77a812a80a3) (w 0x8c328801900a2 0xf84272878a8033 0x9400f86df0d72 0x18601f89a480a3))) (q (q (w 0x1447d286b90055 0x2b400c800f02ee 0x782015c025003e 0x23b449683230d9e) (w 0x8c012802b002e 0xae00c801f001e 0x12ec5d2806b0b61 0x270c55d80cf0d12)) (q (w 0x1de439587631442 0xbbc55d40518ee2 0x8043a584f50eca 0x1444f6833b0456) (w 0x1ec03b837f0702 0x25cc4e888451ada 0x14bc45c898b1302 0x1b7c35c82b7049a)))) (q (q (q (w 0x3c00c90d51f4a 0x394401581770dde 0x1462c986688057 0x1e2c19181e10819) (w 0x138c38b88b31132 0x7c0078023004a 0x1ae01580190fd6 0x1da41068a210069)) (q (w 0xbb4261851509de 0x3c179869900a2 0xb4444e89070fd6 0x8c00f80190056) (w 0x13d41598200806b 0x130a03bc1ef0532 0x27404d915b1466 0x2b6011890d11d2))) (q (q (w 0x1cb405187650985 0x23a4056818722ba 0x28e011890d049e 0x28c03b8eb90ea1) (w 0x159c1678389070e 0xec01a891d0c42 0x1af405282d1113a 0x2cc487824f121a)) (q (w 0x244448c8915122e 0x7c01188e91136 0x64015806b001e 0x6bc1068358806b) (w 0xbcc028851509de 0x1fac00780230b42 0xb4444c88ff11da 0x7c47d86bd014a)))))) (q (q (q (q (q (w 0x176c2ef8ab28147 0x1f8a056c2b708f2 0x151a059c65d1d72 0x1cac517841b013a) (w 0x356c03d812709ea 0xe3405985e70402 0x18842b380dd071e 0x23cc15b80a31206)) (q (w 0x23f447f88fb11ea 0x3c011889711ee 0x8c84381ae80f7 0x83457389bd001e) (w 0xbfc0fd851509de 0xbcc34c805108ee 0x1fac00f85930b42 0xd415b80190056))) (q (q (w 0x28bc2f8409d801e 0x1dc445a84a30942 0xe14689803b025a 0x1f6483f8975197e) (w 0xcca051c9831356 0x456a059c34f01ce 0x12a4541856309a6 0x31040c384a30e5a)) (q (w 0x1c34059884d019e 0x188c10b85db0432 0xec056847900ee 0xadc126899b1192) (w 0x7cc11481b48077 0x33404d83370662 0xd9c4e189ed05da 0x27343b287110ee2)))) (q (q (q (w 0xe0401d874b0ea2 0x266c4bd8d6d06fe 0x93415b801f0e7e 0x22d44b7403b801e) (w 0xec01f83850b9a 0xadc00f80230646 0x18201dc2d1001e 0x934175803b1316)) (q (w 0x27411e82d10146 0x7c007847f056e 0xac035803500f6 0x13bc106403b8032) (w 0x7c17980510a2a 0x1861c2839280a3 0x20943d88051135e 0x25dc1718071012a))) (q (q (w 0xec49e89852152 0x3c035803500f6 0xac00c87eb003e 0x1444eb81ae806b) (w 0x168434c82ff03f6 0x223401f82b71126 0x21f444788851116 0xd443b888710f2)) (q (w 0x7c01187eb0056 0x19b2015c00f0032 0x46463d88570ac2 0x1a8c7df88010fea) (w 0x16f4237854f123a 0x227417f871709d2 0xd600f802509c6 0xee17f84e908dd))))) (q (q (q (q (w 0xec0fe81fb0a01 0x164c23b801f004a 0xc8c459403b8b42 0x1de024802a80d7) (w 0xd7c3f585270c8d 0x1ee01d85a10b26 0x1c5c082840d0f15 0xac00f802509c6)) (q (w 0x25600c87eb00ee 0xac03b807b00f1 0x4ca00cc0950032 0xc5402a402b8076) (w 0xc1401280b88077 0x1e6011803a80ef 0x14ec05040958032 0x57c04a812b0137))) (q (q (w 0x167a04ec0190046 0x21f404a80a18256 0x660118019013a 0x16fc00c83af0601) (w 0xc6c14b8cbe812b 0x26044b9856707ba 0x5dc1c286b913a2 0x3c08986ef012a)) (q (w 0x161c61940958b7e 0x1b3c36f82db0956 0x27600c864d1dea 0xdf452882f5018d) (w 0x1b1c360878b1f52 0x2b041118bdd1ada 0x18ec41082ab0ce2 0x148403886090956)))) (q (q (q (w 0x274448a824d05b6 0x27435c8fa50dbe 0x3bd400f80230dde 0x25400c864d001e) (w 0x193477a80b0813b 0x93403040a38032 0x26944e8898112e6 0x5dc35c8fa511f6)) (q (w 0x3c04a809d0146 0x19a428a83f880c3 0x164c1e287eb05e6 0x643268ef5003e) (w 0x6432686aa812b 0xa8a051c061013b 0xc5c16d40ad8fd6 0x8f416888990163))) (q (q (w 0x3bd404a80ad003e 0x6405180610c9a 0x1c411188288167 0x88c64e40b99472) (w 0xb4416d84ab113a 0x3bd405680b30006 0x193403080950146 0x8c007801f0032)) (q (w 0x22bc1118fda817b 0x3eba062c4ab0c9a 0x101a063c7d90446 0x31c1268d230556) (w 0x312063c4ab0c9a 0x2e405e80c7025a 0xc16882db0956 0x25405180ad0166))))))) (q (q (q (q (q (q (w 0x19340078ef5003e 0x3944030c0610032 0x1e12059c09d0147 0xb4416d84ed1146) (w 0x2f541768ddf0542 0x2b41c288830636 0x223405180951126 0x3c77a801f0166)) (q (w 0x21e443b80190c9a 0x18603088850046 0x88c7f540a38092 0x8f416882db1132) (w 0x2742cc84b5003e 0x3bd4051809500c2 0x34c00c864d001e 0x6403080950b32))) (q (q (w 0x18603082e10146 0x88c5ee80150241 0x1dc20085350716 0x7c13580330b52) (w 0x74c0bd864d1dea 0x376c56084b9060a 0x28403080190046 0x643268ef500c2)) (q (w 0x1a436f40198046 0xce00c800f003e 0x4dc0f640618cd6 0x64c0c880510a5e) (w 0xa2c23b80f31c76 0x8c2c985a10056 0xae00f8019001e 0x9e408a8d9510ad)))) (q (q (q (w 0x1f4079880f0326 0xd435e890d014a 0x245c4878915123a 0x3c01188e91232) (w 0x1843f5802b0032 0x159c06e40358066 0x29450088f3017e 0x240c44c86bd004a)) (q (w 0x3c01188fb11ea 0x1fac015801f0032 0x10a028c03300c2 0x28843b187f50b5a) (w 0xbb44ef8aa706c6 0x83c08a8137017e 0x6401a80f31402 0xac028806b004a))) (q (q (w 0x7c03080330fd6 0x302021c023001e 0x400c35e83850632 0x2941a381572202) (w 0x14403580250086 0xac00f800f0046 0xd401980610fd6 0x3c019801f00de)) (q (w 0x1a4007402b8032 0x64326840f003e 0xac326840f0dbe 0xb6c2558368806b) (w 0x3cc1f28a631c76 0x10e00f864d0a1e 0x124425c8d311041 0x440447d878b189e))))) (q (q (q (q (w 0x8c85f86bd2006 0x1bf4322830f003e 0x10c052800f0c9a 0x6401580350066) (w 0x7c00c800f00de 0x10c05240358066 0xac4c086b90d7a 0x124015c0350032)) (q (w 0x2028c66b006b 0x219c21184630aee 0x19f44ee81e50e92 0xe1412683a9056e) (w 0x23ec49a89150c42 0x55c1a386bd2202 0x14403d8527014a 0x640078023006a))) (q (q (w 0x10c62640018056 0xd400f86fd0c8a 0x64000864d096a 0x66c65640018056) (w 0x308c35880f90322 0x5640b281611db6 0xae0ca800f98aa 0xea4118853b1751)) (q (w 0x1aec3354035832a 0x42fc02a404380aa 0xcd2028c0230002 0x7f40fb81fb00ba) (w 0xd401284e307a6 0x20ba01ac19518aa 0x17d433981b70a76 0xd4009801707d2)))) (q (q (q (w 0x10c019807b00a2 0x64015819518aa 0x3132019c0010046 0x193425a86fd0a6e) (w 0x5ec62a802b0066 0x8c00c8001032a 0x660028e508003 0xce0bb80010046)) (q (w 0x41d0803582d2 0x8c00080190087 0x241c000822c8033 0x417c65f40518046) (w 0xadc1f7889300bb 0x21dc43f888f110a 0xd400c8043000a 0xe5200cc0010046))) (q (q (w 0x1af405283d10062 0x245448380010c66 0x1a4419940358046 0x50c44e843f02b6) (w 0x241c27184b702c6 0x4011800501da 0x77c2ec87f28087 0x294021890d0ace)) (q (w 0xd448e84110d7a 0x245c0d989150fd6 0x23a448c8909121e 0x400c8023000a) (w 0x1a5401840358066 0x70c0e48ddf072a 0x522021c5a1081e 0x377c1c284b70fd6)))))) (q (q (q (q (q (w 0xe147a285610cca 0x2234021889319a6 0x21e443f888f110a 0x64011803510ee) (w 0x37aa01ac0330002 0x4021c023000a 0xfbc4494061806a 0x223c442888d007e)) (q (w 0x18443b888710f2 0x8c00c8033006a 0x44c439240198002 0xa4c000841d225e) (w 0xc7c00c803381e6 0x3cc8978724806b 0x203a01fc0010526 0xe6a030c07504f2))) (q (q (w 0x45409d85e914a2 0x1a2c0138a0104ce 0x9ec0f386eb11f6 0x1a635c80f30002) (w 0x8c55381d90a59 0x1a40bb406b856e 0x435418f8019006a 0x10140d840359d26)) (q (w 0x27c01c891715ea 0x1b2c486815b0106 0x4ec4078e3b044a 0x9e4190816d02d6) (w 0x6445008909120e 0x8c079800101da 0xa4404184108073 0xd4500890707a2)))) (q (q (q (w 0x4062034c0190046 0x396426787b3145e 0x243461c908d083a 0x280401c885700d2) (w 0x2424474801901e6 0xd401180010366 0xe60118915067a 0x1bcc0e487eb0729)) (q (w 0x1a4404187ea80d3 0x138c25b8697083a 0x133c2358a0080df 0xdda03bc0f3083a) (w 0x1dc6848083022a 0x159c72c87b3145e 0x4477890311e6 0x1dc72c894880f7))) (q (q (w 0x2a9c4ef87ab1442 0x280419080bf022a 0x143c00080231d0e 0xcdc562407d81e6) (w 0x89408a82ed070a 0x1c6848e23013e 0xc4034807b00fa 0xe4000817100de)) (q (w 0xd42878a6301e6 0x15340c9407b8032 0x1684772834d0222 0xf7c550811080fb) (w 0x34d403e80df064a 0x14c3f58501016e 0x164c37985a10392 0x56c1a1823880fb))))) (q (q (q (q (w 0x5a2041c78b044a 0x2ecc4104095806a 0x126c6578d7d0732 0x440447d89510c42) (w 0xe400086bd02ae 0xd403d807d014a 0x3d1204ec0950032 0x23ec4a883850ace)) (q (w 0x1af40ab91012006 0xe40008095013a 0xd403d807d014a 0x196c2f440398032) (w 0x2c2408a82e5066a 0x12dc28d891d083a 0x298c079854107a2 0x448488e90a1e))) (q (q (w 0x6e43fc407b8046 0x9e442b845d03b2 0x1ed43898075101e 0x24742b38e590f7a) (w 0x9fc48b80510aca 0x23a4484807b121a 0xe400080190046 0x7643eb4051806a)) (q (w 0x8ec09d87eb00b2 0x12dc28d86970d22 0x3cc01184e307a2 0x4290850f14c6) (w 0x8b40c1840e80f7 0x2524689895880fb 0x71c03a800111de 0x1f403590ff1186)))) (q (q (q (w 0x298c02882b700f6 0xd400c80230a1e 0x42fa028c0010072 0x1ae02880a50046) (w 0x23ea04ec0012011 0xed435e910100ba 0x29403582b7013a 0xe601c803500a2)) (q (w 0x894517800700ed 0x8cc2d783370f66 0x383c1aa40078ace 0x43fc500886b022a) (w 0x26bc1c280071186 0xc44bb8069087a 0x35c49e80f300de 0x8c48c834712aa))) (q (q (w 0x401a801911fe 0x1e01c8095134e 0x2be40108b6100b1 0x147420e823b0556) (w 0x8c48c84b700f6 0xe400c80f3000e 0x8600080350a42 0x446188b71a25)) (q (w 0xe447f80231232 0x1eac63e4051800e 0x48c61c89df083a 0x14487f886b1402) (w 0xe1407989770ace 0x24f400c807d135e 0x23fc0008035000e 0x1e01180391232))))))))) (q (q (q (q (q (q (q (q (w 0x8434b87eb0d21 0x3cc00384e3096e 0xd1c00c80350002 0xcf44c040078072) (w 0x43fc1a94021800e 0x10947cf8c2110c6 0x1a44c481691306 0xc64c2803112da)) (q (w 0x8401880f300dd 0x4011890f11ea 0x8601a80070032 0x83c58484b71871) (w 0x4541b182ed066a 0x1d440d90ff1402 0xe1465f87710ec6 0x24b447a807d1312))) (q (q (w 0xd400c80011296 0x243c4c28021056e 0x2940798023000e 0x1c00c89810d7a) (w 0x1d8c88c832c800f 0x1d243b88337042e 0x93415b8fbd03fe 0x8629380068033)) (q (w 0x21f40328b6f1071 0x258a018c1790a76 0x24d40528031043e 0x8436f403191f6) (w 0x3a40a6878a806b 0xe64fe8b5101de 0xcf2028c57f0561 0x196003805d8a4e)))) (q (q (q (w 0xbb407b815b0659 0x1df40aa89df066e 0xe6452887650ee2 0x1cb439587111532) (w 0x24540188179043e 0x3a64011888b11f6 0x1bf429381c30e2e 0x4032888b12a2)) (q (w 0x1c01a84e3020a 0x401183f48063 0x1ae1af866080d3 0x840b487eb0006) (w 0x1c018806511f6 0x127c4104003806a 0x245447d89510072 0x55c02886bd2202))) (q (q (w 0x8c2938029014a 0x1bf40e180e50002 0x341a4402189c6 0x1bf40e187170042) (w 0xd4003845b09c6 0x127c04c40218006 0x1ac38380fe8063 0x164c029835f0562)) (q (w 0x9b201cc1690fd6 0x12c2d18089140e 0x2d440e79027008a 0x38ec19e878a8097) (w 0xe5c6118c5500a3 0xf342854053838a 0x38ea032c0230002 0x744880406b9a12))))) (q (q (q (q (w 0x1ac80181570732 0x1d8c5178a5b00ca 0x2d441e387710ee6 0x764112815d066e) (w 0x8402980390a16 0x5a401180010006 0x23ea032c007006a 0x86c025406f80ba)) (q (w 0x254401883468097 0x2940ab91010d7a 0x1fac0b9804b0a4e 0xe403780230a16) (w 0x5a400180530002 0x12e00380350042 0x27f435e803112a1 0x116c05281572202))) (q (q (w 0x12c03280ed01d2 0x14c01c850b00de 0x8400180010046 0xe003803502d2) (w 0x3400980170421 0xe00380030043 0x429390110149 0x1c1708003000e)) (q (w 0xd60008e2c8063 0x99c39280270d15 0xe600080f304f6 0xbb43a7846f1349) (w 0x6443b183631852 0x1dcc2b290031caa 0x3ef44cf8b3d0ee2 0x22e452880190f16)))) (q (q (q (w 0xe6435e891511f6 0x29d405286df068e 0x73c0bc8c55053a 0x1c01880030046) (w 0xc601c86de8033 0x1744a880192139 0x840018001000e 0x15ec2e94003800e)) (q (w 0xa003c5310a6e 0xaf44624019810e 0x1e400140398586 0x12c0bc859e8097) (w 0x67a025c0030046 0xc0118ddb0a76 0x8c007404b8096 0x13ac045400f832a))) (q (q (w 0x19636484390a62 0x168427585a3011d 0x63c02280650b72 0x5e40038eef1f1e) (w 0x242032cc5517b2 0x1b140c88c29064a 0x3c003801900ca 0x6600181950096)) (q (w 0xc0258053001d 0x2ea40d5883480a7 0x3c00c853b00a6 0x6600180230096) (w 0xc011809b0739 0x84496404b8032 0x12c5ec88390376 0xc0118907032a)))))) (q (q (q (q (q (w 0x8c00240038032 0x138c11e40058002 0x1a42e782488033 0x148427187eb00e6) (w 0x1af435c80a502d2 0x8c484891501d6 0x149c00280030002 0x3ac2078018800b)) (q (w 0xc5c180050dbe 0x149c0008043000b 0x1400090108033 0x2d2002c019014a) (w 0xcec19c82c10126 0x8cc689826f0f7a 0x81c18883850b5e 0x2a473983511106))) (q (q (w 0x148418787eb0716 0x196435c8169021e 0x21e4443887110ee 0x222c000887f0046) (w 0x14bc4168b830a1e 0x221200cc0050006 0x6600280190a4e 0x3ab2021c52f1059)) (q (w 0xb6c28d80590b12 0x43c217878501ea 0x12dc00080ed0006 0xab4157836e8097) (w 0x1d8c6918a210ee2 0x15c1b081150ed2 0x22341e0824d05da 0x221c438804b0fd6)))) (q (q (q (w 0x3b400c804310fe 0x1ae40878893070a 0xc000888b110a 0x8c002887910ee) (w 0xe14156852c8097 0x187c2e7904480a7 0x32fc37488070556 0x1ed43bd8a5b1b62)) (q (w 0xcec029829f0f7a 0xe144438871058e 0xcec0298c9080af 0x15c446824d058e) (w 0x12c4418e730636 0x43c2908893070a 0x221c43b88850d72 0x443f802310f2))) (q (q (w 0x1400c80431116 0x146ef85270006 0x235c0c58314800b 0x8c002819500aa) (w 0x2b644fa40058006 0x654347850918aa 0xc8409a8db88033 0x1428780f3007e)) (q (w 0xc8471d403f8dbe 0x1418f83e301e6 0x64c09d80308087 0x1401f804301de) (w 0x1401986de807f 0x10e36286a88067 0x32c45108de51349 0x45416d804313be))))) (q (q (q (q (w 0x2c2450085530a9a 0x219c4c081e70d16 0x9ec48a88fb14a2 0x1b7c35c803101e6) (w 0xfc00180010046 0x21c02480050066 0x37940a28c748063 0x42462e83b08067)) (q (w 0x243201fc86f12f6 0x8c47489090506 0x45417b40438002 0x3cc290819306a2) (w 0x245448686bd014a 0x3ac18781db0fd6 0x245c00089091706 0xc01880050c5e))) (q (q (w 0x12dc06d404b8046 0xcf4029c4e301e6 0x8c1878e45122a 0x1401880030002) (w 0x154030804280ab 0x8c484890f0096 0xc018862f0002 0xc72021c005001e)) (q (w 0x12e84e81dd15b2 0x108202ac9510e2e 0x17ac1a686790c7a 0x161c0de82df075a) (w 0x138c36982b10d32 0xca02bc4090b9e 0x208402b91010aea 0x1541cc8a5100ea)))) (q (q (q (w 0x262c4a88981049a 0x2940ab86bd11f6 0xc3c0758e4500a6 0xc4317800109c6) (w 0x10c002800f0006 0x1ac0ad836c8067 0xc4002862f1c76 0x3b4029c0031706)) (q (w 0xc400080f30642 0xb4c1124055800a 0xaac19b83110c4a 0xf456c889880af) (w 0x141f18033006a 0x16669a82f2806b 0x21472286290cc1 0x43c2c985a1081e))) (q (q (w 0x18bc1c580010046 0x14b2030c0030062 0x159c1c282c700ae 0x23ec80191011302) (w 0x15420780a50d7a 0xe2c021800f1706 0xc4002862f0066 0xd601a80558006)) (q (w 0x43c2078e4500b1 0x15e01880030002 0x252440a82b5199d 0xf8c02b9071001e) (w 0x4002803300aa 0x119a02cc043006a 0x208c40c843d1066 0x3f84411406580ea))))))) (q (q (q (q (q (q (w 0x196032824d12ea 0xc4317907100b2 0xf8c02b80350086 0x1487f80330002) (w 0x43fc7dd800300aa 0xd6002800100aa 0x29435e804b12a1 0x402a83e3006a)) (q (w 0xaec0084035800a 0x5c4029401185a6 0x383a025c031000a 0x3954041812501d2) (w 0x29435e895111f6 0x10c00780010096 0xd403081d9154e 0xe2c0088b830046))) (q (q (w 0x14018862f0066 0x4545d2404b8006 0xf420e8a01099e 0x3c47788f31f46) (w 0xcc030812f154e 0xc4000862f006a 0xc025800501e6 0x254c18d8d5c80a7)) (q (w 0x15642e89591292 0x23411f82c30665 0x83c500804505be 0x19401e85cf1d0e) (w 0x14bc0298055007e 0x143c079852102e2 0x4bc1c58043001e 0xcc03080010096)))) (q (q (q (w 0xc4002862f006a 0x102c47d400f8006 0x44041cc86bd12a2 0x3c052900302ae) (w 0xc018862f0002 0x12c019803500c2 0xce3128224801f 0x245201ac06f001d)) (q (w 0xf6007802300ba 0x254472a856f22dd 0x400c0ab83990ee2 0x6840ec83c700ba) (w 0x4401983370046 0x149c000862f0716 0xd4007840f01fa 0xc45c1830f007a))) (q (q (w 0x2ea201fc0050006 0xf401f819507aa 0xcc1a7800f0342 0x2e0c187838b0022) (w 0x1401880030c5e 0x1c02e81f48023 0x40028011001e 0x267c2058866800f)) (q (w 0xd402e895112e6 0x44317800101fa 0x68400380610062 0xe0018005001e) (w 0x41ce804d10f9 0xc4968023120e 0x4c00b80508003 0x60008003001a))))) (q (q (q (q (w 0x600080210005 0x2674000400386b6 0x1e04b8000800b 0x2006c39f0001) (w 0xdc4000400f8db6 0x4e0a980008023 0x200bc1510001 0x52c0004021829e)) (q (w 0xce1b580008063 0x201ac1410001 0x51c000403d8272 0x10e1ba8000807f) (w 0x2022c3790001 0xe94000404b8da2 0x1461bd8000809b 0x2029c3730001))) (q (q (w 0xeac00040558dba 0x16617e800080af 0x202ec2510001 0xe8c00040618302) (w 0x1a60c6800080cb 0x2035c5c30001 0x172c000406f8b8a 0x1e6307800080ef)) (q (w 0x203dc1cd0001 0x3674000407d823e 0x21634680008107 0x2044ce130001) (w 0x13f4000408b843a 0x2467ab8000811f 0x2049caaf0001 0x94c00040958d3e)))) (q (q (q (w 0x2663508000812f 0x204dc6a50001 0x3d34000409d84be 0x2860578000813f) (w 0x2051d06b0001 0x9dc00040a584ca 0x2b614d80008153 0x2057c2a90001)) (q (w 0x2a7c00040b394de 0x2de16b8000816b 0x205cc4970001 0xb7400040bd86ae) (w 0x3060d18000817f 0x2062c4f30001 0x1cec00040c7975e 0xb60168000819b))) (q (q (w 0x202fc05f0001 0xd7400040c38186 0x3460818000819f 0x46a069c2f90001) (w 0x6c00040038006 0x35e18680008037 0x2020c0410001 0x7400040a7814e)) (q (w 0x36e11a8000803b 0x206ec2d50001 0xcfc00040e791a6 0x3d6113800081d3) (w 0x207cc2690001 0x19ec00040fd852a 0x406086800081ff 0x205dc0bb0001)))))) (q (q (q (q (q (w 0x10d40004103820e 0x41e39b8000820b 0x2084cdf90001 0xb24000410d94d6) (w 0x3c607880008223 0x2089ce570001 0x3ec00040e181c2 0x45e214800081f7)) (q (w 0x2085c10b0001 0x474000411984c6 0x47621980008237 0x208fc2fb0001) (w 0x2c00040ab8156 0x606a80008017 0x29a06ac0550485 0x3e2a090c34d0252))) (q (q (w 0x2bc2a883430f1e 0x1740708111002e 0x1e2a057c12100aa 0x5c36f86b91c46) (w 0x2bc02a805101ae 0xdf47a389a48247 0x3a62022c045023a 0x4c089815b027a)) (q (w 0x3e944458867008a 0x48c04786b90dd6 0x17c06880e500aa 0x11605780d50242) (w 0x3a4a06ac15b0279 0x56c1364045808a 0xefc08ec205050e 0x1c5c04c86d301ae)))) (q (q (q (w 0x17c022805900fa 0x1fac02a8121015e 0x8c01d802301ca 0x2c2201dc05501d6) (w 0x2600485430e9a 0x3c6e98ae10115 0x17e216817e808b 0x23a045c05701d5)) (q (w 0x2e0c711800902ce 0x3ac08040098206 0x69a057c00f0de6 0x18413e805304ba) (w 0x28410a8255011e 0x14e00f81850242 0xaac1c88ed70791 0x3e3c0888069013e))) (q (q (w 0x269400f834303ae 0x8c48a8185000a 0x23e0c280a080d3 0x23c41082bf0101) (w 0x24542b380691f52 0x1ae47d28973134a 0x2bc09080230dbe 0x3440c280050b7e)) (q (w 0x5ec0298dda80d3 0x12ac1f840538046 0x614058408187fa 0x2047d4408f8f16) (w 0x23a040c1d705b6 0x1b7c35c8081003e 0x14c0c2812100d2 0x3a4c01d85bf015e))))) (q (q (q (q (w 0x174070811080a7 0x54032809c80d3 0x35439240818096 0x10c039801d1042) (w 0x1bac4458fa900ca 0x204034804b0d72 0x10e36f81210392 0xc2c51786850a89)) (q (w 0x3d1472c83c30f66 0x269448a843d0ace 0x1ae43758fa512e6 0xec01180d10086) (w 0x10e2df80af00a6 0x18fc03388bb08f9 0x75c16d8015097e 0xa9c04b845f0f16))) (q (q (w 0x2444580731042 0x2e0c36f86b90dd6 0x2bc090803b0086 0x21c74980530b7e) (w 0x2a9c8a88b8c8013 0x264085811506fa 0x3b42678069019a 0x1fac34c80bb00d6)) (q (w 0x11fc02c803b014a 0x2404580d10036 0x3340738714802b 0x133c02e82050236) (w 0x372405580ed1c46 0x21434c80bb00d6 0x25b405287eb1306 0x484011803b002a)))) (q (q (q (w 0x34400d847f00b2 0x3ea00ac0090116 0x74c05d8221017a 0x16400a817b060a) (w 0xec01181210012 0x5600c828c8013 0x6603084cb0219 0x42400e80b30225)) (q (w 0x89200cc0410032 0x1b7c05d401d816a 0x3c4003803b8fd6 0x1b7a020c0090032) (w 0xa1c036404381e2 0x2ec04c85d10386 0x1a41a1804300ae 0x104018803f003a))) (q (q (w 0x2400c812101e2 0x6c2df80ae8013 0x4c1c1401d88fe 0x740d28dd3002e) (w 0x16fc0b44017800e 0x1c00e8017008a 0x47c0eb86de800f 0x48402e80690aa2)) (q (w 0x5c02480cc802f 0x124004401d8012 0x10e08e80988083 0x10c06b85270175) (w 0x1a64085872f077e 0x10402b8099010a 0x7400387eb0046 0x162003c0170012)))))))) (q (q (q (q (q (q (w 0x1e00380090092 0x3c400c80a50075 0x266f58007800e 0x1a00bc07f000d) (w 0x3425e40198882 0x157c0278050801b 0x394200ec0551c72 0xee04180198032)) (q (w 0x7a4026803500bd 0x82c3494035858a 0x10619b80a7036a 0x16c25680c90069) (w 0x34293852f07fa 0x7c011804b05b6 0x642958007015a 0x149c0658980801b))) (q (q (w 0xd64d287791442 0x268401a804113d9 0x5dc0388821001a 0x1e2c01289730076) (w 0x7c35c8007015a 0x4242006c6df0032 0x82c3a340258972 0xd6053824b036a)) (q (w 0xdc03880251041 0xd341a1834f1f52 0x343268005006a 0x1b7c056878b0a56) (w 0x6400f80070d72 0x29a006c0871ca2 0x18dc0484019869e 0x33c08b86c500ca)))) (q (q (q (w 0x60c36f8a010126 0x160068007000a 0x960068a010dbd 0x24544c08197019d) (w 0x3a1c37586df21aa 0x2a9c35d86b91b6a 0xc4010803d007e 0x340038005004a)) (q (w 0xd671d81ca800b 0x7c0128031007e 0x16043800d000a 0xee2007c00f15fe) (w 0xde08b863d09aa 0x14bc01b82d903d9 0x33c01e8005022e 0xcc00881910832))) (q (q (w 0x841338027066a 0x3cc01f80311c76 0x4c44d24005801a 0x1bac7d2897310ce) (w 0x1455386f90d72 0x45471d80cf066e 0x8401f803d0062 0x1b7c007800d004a)) (q (w 0xc41de8e3a800b 0x34012803f0042 0x7c0e5400f800a 0xc401f8005001e) (w 0x34015800d004a 0x6b441740058046 0xfc01880b70112 0x73c62a8034801f))))) (q (q (q (q (w 0x9401f8031000a 0x42743754005801a 0x1600380050d72 0xfc018801f0069) (w 0x160068025000a 0x8b408b80f70151 0x140038107023e 0x1400b801a801b)) (q (w 0xb9c317888e8023 0x221400380050036 0x42c1238748802f 0xdf444783bf056e) (w 0x18bc1058209042e 0xcdc03d809b0002 0xc140048011002e 0x260068007000a))) (q (q (w 0x26004801105c1 0x14003810f07dd 0x2c83a8bd6801b 0x5e002800719a6) (w 0x1400fc7eb00f9 0x44182800c804b 0x2006c0111bbe 0x5c387833706fa)) (q (w 0x6c0038cd30016 0x16546a44017800a 0xf0426788830cca 0x15c37e8e4500d6) (w 0x221400b801b00b2 0x21e46ef80050156 0x24182800d0022 0x60c00340098a4e)))) (q (q (q (w 0x3600280570dfa 0x2600480111bbd 0x5e0ca80c70519 0x16842c68cb10405) (w 0x2432013c00500ae 0x84267908d174a 0x36c58480b9022a 0x5ec079810500f2)) (q (w 0xae48780050012 0x1f47ba8c2501f9 0x1640168007020e 0x132c06d4031800a) (w 0x1402c80210212 0xae015908a8067 0x227407782730321 0x3d402c8007005a))) (q (q (w 0x3400280570dfa 0x2ec01080c4801b 0x6840138e4501a6 0x15c37e8527001a) (w 0x24015800500b2 0x9e002862e801b 0x5d45a987eb0129 0xa0402780c3031e)) (q (w 0xcc08480e900ee 0x1402c80090042 0xc601880088057 0x9201ac7eb0175) (w 0x22443a740318062 0x3f0c01bc86312da 0xcdc1e58aa70ee6 0xcbc15b8115007a)))))) (w 0x1c079800b01b6 0x2ac00d805900ae 0xb800a 0x0))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,12617973874),(1,7084261361771176714272),(2,1589363),(3,1589294),(4,927848188752412824),(5,41875550200192758387364785770572816416),(6,927848188752363584),(7,7084265881867572527137),(8,1589279),(9,14698111115),(10,67706930164299451685412897),(11,1008911880318812193),(12,1360025),(13,933966),(14,8634062630277011095706),(15,16980459634),(16,14698143899),(17,193),(18,16980459714),(19,16175161538),(20,8302021228150991855730),(21,986401581112492184),(22,129204562944139),(23,53199119357155449502834823),(24,1139523968443089048),(25,120409543663754),(26,128657491935346),(27,567632530942793186788046774953573427707930),(28,554655172201116031690115244065),(30,10671595675),(43,2056306),(44,1466482),(49,8633846428353745231919),(53,15168323698),(55,1949810),(74,16376414322),(77,12349390962),(81,851272699154243614),(85,16912449650),(93,124259445424242),(95,12617605234),(96,873801692340076658),(97,120960977551519),(98,76171550872548589230588058),(102,11409768562),(105,132507191648370),(109,10335993970),(110,103364227547250),(116,120409141166239),(124,1053945678441365551),(127,129207314243698),(132,120408470012063),(133,11409793138),(140,8670843514137745875090),(143,1204338),(183,12685058214),(204,84122774093854),(279,106394327572168921727565936),(326,1008911880117485601),(385,1053939631060500527),(491,11946631318),(567,139102315233394),(623,120410819158130),(706,792717657191358603),(766,123709756268701),(932,19647258394225192691089440),(1013,1917155),(1115,1080969473349263407),(1131,105563720744993),(1283,109962371203209),(1296,3514721),(1363,1135030266030686301),(1448,123705729695889),(1508,11342651527),(1554,124805241299082),(1556,14631461015),(1570,14429864089),(1578,10738720903),(1640,16980517099),(1773,1008911880251637793),(1826,16175194339),(1836,12987016787981905813536),(1901,87971601817747),(1991,873799492578656390),(2042,101167016509487),(2071,14362476560),(2086,792357796324418850233786949664)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2576109 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x28841178e59006d 0x2a9c82687730ef2 0xcbc08a803d066e 0x16402b800701b6) (w 0xc400280ab0036 0xde004800d0056 0xdc612802d0fd5 0x24018800b0176)) (q (w 0xac0028059001a 0x7a005c009002e 0x25200bc00519a2 0x3cc19787eb0d8a) (w 0x1d2200fc00500b2 0x281c04682170556 0x3141fb847102de 0x63c0ba85a503da))) (q (q (w 0x11c1be84df0186 0x3a400e8247009e 0x15c01080330212 0x9c003800500b2) (w 0x24006800b002e 0x2ec722806e803b 0x24013801f003a 0x52005c0050016)) (q (w 0x2c0ca828d1db6 0x40ba005c00d0012 0x30940c881cf00ea 0xb401985270176) (w 0x14003801b00b2 0x1d2410b816e802b 0xdf42fe88b7077e 0x3a45a882470502)))) (q (q (q (w 0x1402c80210212 0x5400f8035000e 0x3400480050062 0xa4062400d8016) (w 0x391406980bb0042 0x15c293801700de 0x2c00280590012 0x63c62a800e8017)) (q (w 0x24005800d032a 0x2423f801a8013 0x3e3a004c023000a 0xd3c07f811f01c6) (w 0x14004805907ae 0xf5c614846e8017 0x2c00280590012 0x82408583be8017))) (q (q (w 0x3747fa81190416 0xd3c00c80d901c6 0x164004800707ae 0x1612005c00b000a) (w 0x1d43a488070556 0x85c0038009048e 0xc441400d86fa 0x2ac00680cd0026)) (q (w 0x940cc80011102 0xf5c1a78019188a 0x6c00580590012 0x60088879000a) (w 0x3e40608303005d 0x42c0048007017e 0xe404d4003800a 0x18c0048bc90696))))) (q (q (w 0x235c00580070216 0x360008ddb000a 0x3403f80a30005 0x65446b8ddb0036) (w 0x2c00280070002 0x429d80088003 0x16406f83d68003 0x8c00480050002)) (q (w 0x2001c3ed0003 0x1ae4035400587d6 0x449a8003000a 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h7 h59 h91 h95 h108 h111 h115 h124 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1742 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z353,Z3970,Z353,Z353⟩,(R u82 Z1107 82),(R u7 Z1962 7),(R u59 Z2916 59)⟩,⟨⟨(R Z590 u44 44),Z4062,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1280,(R u98 Z2151 98),Z3318⟩,⟨⟨Z723,(R Z4135 u115 115),Z723,Z723⟩,Z1502,Z2359,Z3633⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3912 u115 115),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z948 91),Z1799,Z2755⟩,⟨⟨(R u1 Z424 1),Z3991,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1176 u71 71) u95 95),Z2025,(R Z2964 u123 123)⟩,⟨⟨Z626,Z4080,Z626,Z626⟩,Z1337,(R u124 (R u108 Z2252 108) 124),Z3439⟩,⟨⟨Z783,(R Z4154 u115 115),Z783,Z783⟩,Z1534,Z2379,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3931,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u82 Z1011 82),Z1875,Z2799⟩,⟨⟨Z472,Z4009,Z472,Z472⟩,Z1205,Z2054,(R u124 (R u108 Z3111 108) 124)⟩,⟨⟨Z652,Z4098,Z652,Z652⟩,(R u91 Z1423 91),Z2276,Z3496⟩,⟨Z805,Z1606,Z2512,Z3774⟩⟩,⟨⟨⟨Z283,Z3951,Z283,Z283⟩,Z1065,Z1905,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z545,Z4029,Z545,Z545⟩,Z1228,Z2100,Z3177⟩,⟨⟨Z671,Z4117,Z671,Z671⟩,(R (R Z1469 u31 31) u61 61),Z2329,Z3582⟩,⟨Z821,(R u34 (R u1 Z1666 1) 34),(R Z2617 u55 55),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3899,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z906 82),Z1752,Z2735⟩,⟨⟨(R Z400 u71 71),Z3974,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u82 Z1114 82),(R (R Z2006 u71 71) u111 111),(R u59 Z2928 59)⟩,⟨⟨(R u108 Z598 108),Z4067,(R u108 Z598 108),(R u108 Z598 108)⟩,(R u18 Z1296 18),(R u108 (R u98 Z2158 98) 108),Z3325⟩,⟨⟨Z751,Z4140,Z751,Z751⟩,Z1509,Z2364,Z3644⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3917,(R Z139 u71 71),(R Z139 u71 71)⟩,Z970,(R u108 (R u98 Z1827 98) 108),Z2776⟩,⟨⟨(R u65 Z440 65),Z3995,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1181 u71 71) u95 95),Z2039,(R u124 Z2994 124)⟩,⟨⟨Z632,Z4084,Z632,Z632⟩,(R u91 Z1381 91),(R u108 Z2256 108),Z3458⟩,⟨⟨Z787,Z4159,Z787,Z787⟩,Z1539,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3738⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3936,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1027,Z1882,Z2805⟩,⟨⟨(R Z509 u66 66),Z4015,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1213,Z2058,(R (R u124 (R Z3119 u123 123) 124) u128 128)⟩,⟨⟨Z657,Z4104,Z657,Z657⟩,(R u124 (R u91 Z1427 91) 124),(R (R Z2300 u47 47) u61 61),Z3536⟩,⟨Z809,(R (R Z1630 u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3801⟩⟩,⟨⟨⟨Z293,Z3956,Z293,Z293⟩,Z1072,(R u98 Z1932 98),Z2897⟩,⟨⟨(R u91 Z550 91),Z4050,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1233,Z2109,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z695,Z4121,Z695,Z695⟩,Z1478,Z2333,Z3595⟩,⟨Z826,(R u98 (R u65 Z1692 65) 98),(R Z2671 u60 60),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3904,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z912 82),Z1768,Z2746⟩,⟨⟨(R Z404 u71 71),Z3978,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u82 Z1121 82),Z2011,Z2948⟩,⟨⟨(R u108 Z611 108),Z4071,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u82 Z1316 82),(R u59 Z2186 59),Z3337⟩,⟨⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z4144,(R (R (R Z775 u71 71) u95 95) u111 111),(R (R (R Z775 u71 71) u95 95) u111 111)⟩,Z1516,Z2369,Z3670⟩⟩,⟨⟨⟨Z184,Z3922,Z184,Z184⟩,(R u82 Z997 82),(R u98 Z1837 98),Z2782⟩,⟨⟨(R u65 Z447 65),Z3999,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1188,Z2043,(R u124 Z3003 124)⟩,⟨⟨Z638,Z4090,Z638,Z638⟩,(R (R u91 Z1391 91) u123 123),(R u124 (R u108 Z2261 108) 124),Z3464⟩,⟨⟨Z791,Z4166,Z791,Z791⟩,Z1545,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3756⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3942,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1051,Z1892,(R u127 Z2846 127)⟩,⟨⟨Z517,Z4020,Z517,Z517⟩,Z1217,Z2065,(R u127 Z3154 127)⟩,⟨⟨Z663,(R Z4108 u115 115),Z663,Z663⟩,Z1432,Z2320,Z3542⟩,⟨Z813,Z1646,(R u98 (R u82 Z2583 82) 98),Z3809⟩⟩,⟨⟨⟨(R u7 Z308 7),Z3961,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u18 Z1077 18),(R u98 Z1942 98),(R Z2906 u128 128)⟩,⟨⟨Z556,Z4054,Z556,Z556⟩,(R Z1259 u27 27),Z2116,(R Z3224 u128 128)⟩,⟨⟨Z707,Z4126,Z707,Z707⟩,Z1492,Z2341,Z3614⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1730 98),(R Z2696 u115 115),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3908,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z924,Z1781,Z2750⟩,⟨⟨(R u1 Z414 1),Z3986,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1151 u31 31) u55 55),Z2018,(R Z2959 u123 123)⟩,⟨⟨Z621,Z4075,Z621,Z621⟩,(R u82 Z1325 82),(R u108 Z2205 108),Z3357⟩,⟨⟨Z779,Z4148,Z779,Z779⟩,Z1529,Z2375,Z3697⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3927,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1007 82),(R u98 Z1841 98),Z2789⟩,⟨⟨Z455,(R Z4005 u115 115),Z455,Z455⟩,Z1192,Z2047,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z647,Z4094,Z647,Z647⟩,Z1406,(R u108 Z2267 108),Z3489⟩,⟨Z795,Z1549,(R u108 Z2479 108),Z3762⟩⟩,⟨⟨⟨Z276,Z3947,Z276,Z276⟩,Z1058,Z1900,Z2859⟩,⟨⟨(R u91 Z541 91),Z4024,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1224,Z2091,(R u127 Z3164 127)⟩,⟨⟨Z667,Z4113,Z667,Z667⟩,(R u124 Z1439 124),(R Z2325 u111 111),Z3555⟩,⟨Z817,(R (R Z1656 u95 95) u128 128),(R u59 Z2602 59),Z3823⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3966,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u18 Z1089 18),(R u98 Z1949 98),(R Z2911 u128 128)⟩,⟨⟨Z565,Z4058,Z565,Z565⟩,Z1268,(R u34 Z2135 34),(R Z3229 u128 128)⟩,⟨⟨Z719,Z4130,Z719,Z719⟩,(R Z1497 u95 95),Z2351,Z3618⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1736 98),Z2719,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3895,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z901 82),(R u98 (R Z1745 u66 66) 98),Z2727⟩,⟨⟨(R u7 Z361 7),Z3971,(R u7 Z361 7),(R u7 Z361 7)⟩,(R u82 Z1108 82),(R (R Z1979 u47 47) u55 55),Z2922⟩,⟨⟨(R Z591 u44 44),Z4064,(R Z591 u44 44),(R Z591 u44 44)⟩,Z1286,(R u98 Z2152 98),Z3319⟩,⟨⟨Z724,Z4136,Z724,Z724⟩,Z1503,Z2361,Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3913,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u91 Z951 91),(R u34 Z1811 34),Z2756⟩,⟨⟨(R u1 Z426 1),Z3992,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1177 u95 95),Z2028,Z2965⟩,⟨⟨Z628,Z4081,Z628,Z628⟩,(R u91 Z1369 91),(R u108 Z2253 108),Z3445⟩,⟨⟨Z784,(R Z4155 u115 115),Z784,Z784⟩,Z1535,Z2380,Z3724⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3933,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u82 Z1012 82),Z1877,Z2801⟩,⟨⟨Z475,Z4010,Z475,Z475⟩,Z1210,Z2055,(R u124 Z3112 124)⟩,⟨⟨Z653,Z4101,Z653,Z653⟩,(R u124 (R u91 Z1424 91) 124),Z2285,Z3498⟩,⟨Z806,Z1620,(R Z2537 u115 115),Z3784⟩⟩,⟨⟨⟨Z287,Z3952,Z287,Z287⟩,Z1069,(R u34 Z1916 34),Z2886⟩,⟨⟨(R u91 Z546 91),Z4030,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1230,Z2102,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z681,(R Z4118 u115 115),Z681,Z681⟩,(R (R Z1470 u31 31) u61 61),Z2330,Z3589⟩,⟨Z822,(R u34 (R u1 Z1668 1) 34),Z2647,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3900,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z907 82),Z1753,Z2736⟩,⟨⟨(R Z401 u71 71),(R Z3975 u115 115),(R Z401 u71 71),(R Z401 u71 71)⟩,(R u82 Z1115 82),(R (R Z2008 u71 71) u111 111),Z2943⟩,⟨⟨Z599,Z4068,Z599,Z599⟩,(R u18 Z1297 18),(R u98 Z2160 98),Z3327⟩,⟨⟨(R (R Z771 u71 71) u95 95),(R Z4141 u115 115),(R (R Z771 u71 71) u95 95),(R (R Z771 u71 71) u95 95)⟩,Z1510,Z2365,Z3652⟩⟩,⟨⟨⟨Z141,Z3918,Z141,Z141⟩,(R u18 Z972 18),(R u98 Z1828 98),Z2778⟩,⟨⟨(R u65 Z441 65),Z3996,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1182,Z2040,(R u124 Z2995 124)⟩,⟨⟨Z633,Z4085,Z633,Z633⟩,(R (R u91 Z1388 91) u95 95),(R u124 (R u108 Z2257 108) 124),Z3460⟩,⟨⟨Z788,Z4161,Z788,Z788⟩,Z1540,(R (R Z2457 u44 44) u47 47),Z3739⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3937,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1032,Z1886,(R u127 Z2834 127)⟩,⟨⟨(R Z510 u66 66),Z4016,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1214,Z2059,(R u127 Z3151 127)⟩,⟨⟨Z658,Z4105,Z658,Z658⟩,(R u91 Z1428 91),(R (R Z2302 u47 47) u61 61),Z3538⟩,⟨Z810,(R (R Z1631 u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3803⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3957,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1074,(R u98 Z1936 98),Z2898⟩,⟨⟨Z551,Z4051,Z551,Z551⟩,Z1234,Z2112,Z3210⟩,⟨⟨Z700,Z4123,Z700,Z700⟩,Z1479,Z2335,Z3596⟩,⟨Z828,(R u98 (R u65 Z1694 65) 98),(R u124 Z2690 124),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3905,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z914 82),Z1769,Z2747⟩,⟨⟨Z405,Z3980,Z405,Z405⟩,Z1126,Z2013,Z2956⟩,⟨⟨Z612,Z4072,Z612,Z612⟩,(R u82 Z1319 82),(R (R Z2192 u44 44) u47 47),Z3339⟩,⟨⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z4145,(R (R (R Z776 u71 71) u95 95) u111 111),(R (R (R Z776 u71 71) u95 95) u111 111)⟩,Z1525,Z2370,Z3680⟩⟩,⟨⟨⟨Z185,Z3924,Z185,Z185⟩,(R u82 Z998 82),(R u98 Z1838 98),Z2783⟩,⟨⟨(R u65 Z449 65),Z4000,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1189,Z2044,(R u124 Z3004 124)⟩,⟨⟨Z639,(R Z4091 u115 115),Z639,Z639⟩,(R (R (R u91 Z1392 91) u95 95) u123 123),(R u108 Z2262 108),Z3465⟩,⟨Z792,Z1546,(R (R Z2461 u44 44) u64 64),Z3758⟩⟩,⟨⟨⟨Z247,Z3943,Z247,Z247⟩,Z1052,Z1893,(R u127 Z2847 127)⟩,⟨⟨Z519,Z4021,Z519,Z519⟩,Z1218,Z2071,(R u127 Z3161 127)⟩,⟨⟨Z664,Z4109,Z664,Z664⟩,(R u124 Z1433 124),Z2321,Z3543⟩,⟨Z814,(R Z1653 u95 95),(R u98 (R u82 Z2586 82) 98),Z3810⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3962,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u18 Z1081 18),(R u98 Z1943 98),(R Z2907 u128 128)⟩,⟨⟨(R u91 Z557 91),Z4055,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1262 91),Z2117,(R Z3225 u128 128)⟩,⟨⟨Z711,(R Z4127 u115 115),Z711,Z711⟩,(R Z1494 u95 95),Z2343,Z3615⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1731 98),Z2700,Z3868⟩⟩⟩,⟨⟨⟨⟨Z88,Z3909,Z88,Z88⟩,Z936,Z1790,Z2751⟩,⟨⟨(R u1 Z420 1),Z3987,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1156,Z2019,(R Z2960 u123 123)⟩,⟨⟨Z622,Z4076,Z622,Z622⟩,(R u82 Z1329 82),Z2211,Z3375⟩,⟨⟨Z780,Z4151,Z780,Z780⟩,Z1530,Z2376,Z3703⟩⟩,⟨⟨⟨Z194,Z3928,Z194,Z194⟩,(R u82 Z1008 82),Z1852,Z2793⟩,⟨⟨Z460,(R Z4006 u115 115),Z460,Z460⟩,Z1197,Z2051,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z648,Z4095,Z648,Z648⟩,Z1411,(R u124 (R u108 Z2268 108) 124),Z3491⟩,⟨Z796,Z1550,(R (R Z2485 u111 111) u128 128),Z3763⟩⟩,⟨⟨⟨Z277,Z3948,Z277,Z277⟩,Z1059,Z1901,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z542,Z4025,Z542,Z542⟩,Z1225,Z2093,(R u127 Z3165 127)⟩,⟨⟨Z668,Z4114,Z668,Z668⟩,Z1447,(R Z2326 u111 111),Z3559⟩,⟨Z818,(R (R Z1657 u95 95) u128 128),(R u59 Z2603 59),Z3826⟩⟩,⟨⟨⟨(R u7 Z317 7),Z3967,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u18 Z1094 18),(R u98 Z1950 98),Z2912⟩,⟨⟨Z579,(R Z4059 u115 115),Z579,Z579⟩,(R u91 Z1273 91),(R u34 Z2137 34),(R u127 Z3254 127)⟩,⟨⟨Z720,Z4132,Z720,Z720⟩,(R Z1499 u95 95),Z2356,Z3619⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1737 98),(R (R Z2721 u55 55) u61 61),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3896,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z902 82),Z1746,Z2729⟩,⟨⟨Z398,Z3972,Z398,Z398⟩,(R u82 Z1109 82),Z1987,(R u59 Z2926 59)⟩,⟨⟨(R u108 Z595 108),Z4065,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1288,(R u108 (R u98 Z2154 98) 108),Z3321⟩,⟨⟨(R u7 Z735 7),Z4137,(R u7 Z735 7),(R u7 Z735 7)⟩,Z1504,Z2362,Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3914,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z960 91),(R Z1824 u44 44),Z2757⟩,⟨⟨(R u65 Z434 65),Z3993,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1179 u71 71) u95 95),Z2030,(R Z2989 u60 60)⟩,⟨⟨Z630,Z4082,Z630,Z630⟩,(R u91 Z1370 91),(R u108 Z2254 108),Z3451⟩,⟨⟨Z785,(R Z4157 u115 115),Z785,Z785⟩,Z1536,Z2381,Z3733⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3934 u115 115),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1021,Z1880,Z2802⟩,⟨⟨Z486,Z4011,Z486,Z486⟩,Z1211,Z2056,(R u124 (R u108 Z3113 108) 124)⟩,⟨⟨Z654,Z4102,Z654,Z654⟩,(R u91 Z1425 91),(R (R Z2297 u47 47) u61 61),Z3505⟩,⟨Z807,(R (R Z1628 u31 31) u64 64),(R Z2538 u115 115),Z3793⟩⟩,⟨⟨⟨Z288,Z3954,Z288,Z288⟩,Z1070,(R u34 Z1922 34),Z2891⟩,⟨⟨Z547,Z4031,Z547,Z547⟩,Z1231,Z2103,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z690,Z4119,Z690,Z690⟩,(R (R Z1471 u31 31) u61 61),Z2331,Z3591⟩,⟨Z823,(R u34 (R u1 Z1669 1) 34),Z2653,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3902,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z909 82),Z1764,Z2738⟩,⟨⟨(R Z402 u71 71),Z3976,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u82 Z1119 82),(R (R Z2009 u71 71) u111 111),Z2945⟩,⟨⟨(R u108 Z600 108),Z4069,(R u108 Z600 108),(R u108 Z600 108)⟩,(R u18 Z1299 18),(R u98 Z2161 98),Z3328⟩,⟨⟨(R (R Z773 u95 95) u111 111),(R Z4142 u115 115),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,Z1513,Z2367,Z3661⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3919,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z974 18),(R u98 Z1829 98),Z2779⟩,⟨⟨(R u65 Z443 65),Z3997,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1184,Z2041,Z2997⟩,⟨⟨Z634,Z4086,Z634,Z634⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),(R u108 Z2258 108),Z3462⟩,⟨⟨Z789,Z4162,Z789,Z789⟩,Z1541,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3741⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3939,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1038,Z1887,(R u127 Z2840 127)⟩,⟨⟨Z512,Z4018,Z512,Z512⟩,Z1215,Z2063,(R u127 Z3152 127)⟩,⟨⟨Z659,Z4106,Z659,Z659⟩,(R u124 (R u91 Z1429 91) 124),Z2309,Z3539⟩,⟨Z811,(R Z1632 u64 64),(R u34 (R u18 Z2561 18) 34),Z3806⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3958,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1075,(R u98 Z1937 98),Z2901⟩,⟨⟨(R u91 Z554 91),Z4052,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1235,Z2114,Z3221⟩,⟨⟨Z701,Z4124,Z701,Z701⟩,Z1480,Z2337,Z3602⟩,⟨Z829,(R u98 (R u65 Z1695 65) 98),(R u124 Z2691 124),Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3906,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R Z916 u66 66) 82),Z1777,Z2748⟩,⟨⟨Z406,Z3982,Z406,Z406⟩,Z1129,Z2016,Z2957⟩,⟨⟨Z618,(R Z4073 u115 115),Z618,Z618⟩,(R u82 Z1322 82),(R u108 Z2198 108),Z3341⟩,⟨⟨Z777,Z4146,Z777,Z777⟩,Z1527,Z2371,Z3682⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3925,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z999 82),(R u108 (R u98 Z1839 98) 108),Z2787⟩,⟨⟨(R u65 Z450 65),Z4003,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1190,Z2045,(R u124 Z3007 124)⟩,⟨⟨Z645,(R Z4092 u115 115),Z645,Z645⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),(R u124 (R u108 Z2265 108) 124),Z3467⟩,⟨Z793,Z1547,(R u108 Z2472 108),Z3759⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3945,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1053,Z1894,(R u127 Z2852 127)⟩,⟨⟨Z525,Z4022,Z525,Z525⟩,Z1222,Z2077,(R u127 Z3162 127)⟩,⟨⟨Z665,Z4110,Z665,Z665⟩,Z1437,(R Z2323 u111 111),Z3546⟩,⟨Z815,(R (R Z1654 u95 95) u128 128),(R u98 (R u82 Z2587 82) 98),Z3813⟩⟩,⟨⟨⟨(R u7 Z310 7),Z3963,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u18 Z1082 18),(R u98 Z1944 98),(R Z2909 u128 128)⟩,⟨⟨(R u91 Z558 91),Z4056,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1264 91),(R u34 Z2125 34),(R Z3226 u128 128)⟩,⟨⟨Z713,Z4128,Z713,Z713⟩,(R Z1495 u95 95),Z2345,Z3616⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1732 98),Z2707,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3910,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z938 u27 27),(R Z1795 u115 115),Z2752⟩,⟨⟨(R u1 Z421 1),Z3988,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1162,Z2020,(R Z2961 u123 123)⟩,⟨⟨Z624,Z4078,Z624,Z624⟩,(R u82 Z1331 82),(R (R Z2222 u111 111) u123 123),Z3432⟩,⟨⟨Z781,Z4152,Z781,Z781⟩,Z1532,Z2377,Z3706⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3929,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1009 82),Z1866,Z2794⟩,⟨⟨Z463,Z4007,Z463,Z463⟩,Z1200,Z2052,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z650,Z4096,Z650,Z650⟩,(R (R Z1418 u27 27) u60 60),(R u124 (R u108 Z2269 108) 124),Z3493⟩,⟨Z797,Z1551,Z2488,Z3764⟩⟩,⟨⟨⟨Z281,Z3949,Z281,Z281⟩,Z1063,Z1903,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z543,Z4027,Z543,Z543⟩,Z1226,Z2094,(R u127 Z3166 127)⟩,⟨⟨Z669,Z4115,Z669,Z669⟩,Z1455,Z2327,Z3560⟩,⟨Z819,Z1659,(R u59 Z2608 59),Z3827⟩⟩,⟨⟨⟨(R u7 Z318 7),Z3968,(R u7 Z318 7),(R u7 Z318 7)⟩,(R u18 Z1095 18),Z1955,(R u59 Z2914 59)⟩,⟨⟨(R Z587 u44 44),Z4060,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u91 Z1274 91),(R u108 (R u98 Z2145 98) 108),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z721,Z4133,Z721,Z721⟩,Z1500,Z2357,Z3620⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3897,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z903 82),Z1751,Z2734⟩,⟨⟨Z399,Z3973,Z399,Z399⟩,(R u82 Z1113 82),(R Z2005 u111 111),(R u59 Z2927 59)⟩,⟨⟨Z597,Z4066,Z597,Z597⟩,(R u18 Z1290 18),(R u108 (R u98 Z2157 98) 108),Z3323⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4138,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1507,Z2363,Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3915,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z966 u115 115),(R u98 Z1826 98),Z2762⟩,⟨⟨(R u65 Z437 65),Z3994,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1180 u71 71) u95 95),Z2031,(R u124 Z2992 124)⟩,⟨⟨Z631,Z4083,Z631,Z631⟩,(R u91 Z1375 91),(R u124 (R u108 Z2255 108) 124),Z3452⟩,⟨⟨Z786,Z4158,Z786,Z786⟩,Z1538,Z2435,Z3735⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3935,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1023,Z1881,Z2804⟩,⟨⟨Z491,Z4012,Z491,Z491⟩,Z1212,Z2057,(R u124 (R u108 Z3117 108) 124)⟩,⟨⟨Z656,Z4103,Z656,Z656⟩,(R u91 Z1426 91),(R (R Z2299 u47 47) u61 61),Z3521⟩,⟨Z808,(R (R Z1629 u31 31) u64 64),(R u34 (R u18 Z2551 18) 34),Z3794⟩⟩,⟨⟨⟨Z289,(R Z3955 u115 115),Z289,Z289⟩,Z1071,(R u34 Z1924 34),Z2892⟩,⟨⟨(R u91 Z548 91),Z4033,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1232,Z2106,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z694,Z4120,Z694,Z694⟩,(R (R Z1473 u31 31) u61 61),Z2332,Z3594⟩,⟨Z825,(R u98 (R u65 Z1689 65) 98),Z2654,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3903,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z910 82),Z1765,Z2739⟩,⟨⟨(R Z403 u71 71),Z3977,(R Z403 u71 71),(R Z403 u71 71)⟩,(R u82 Z1120 82),(R (R Z2010 u71 71) u111 111),Z2947⟩,⟨⟨(R u108 Z610 108),Z4070,(R u108 Z610 108),(R u108 Z610 108)⟩,(R u18 Z1303 18),Z2170,Z3335⟩,⟨⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z4143,(R (R (R Z774 u71 71) u95 95) u111 111),(R (R (R Z774 u71 71) u95 95) u111 111)⟩,Z1515,Z2368,Z3668⟩⟩,⟨⟨⟨Z172,Z3921,Z172,Z172⟩,(R u18 Z981 18),(R u108 (R u98 Z1836 98) 108),Z2781⟩,⟨⟨(R u65 Z446 65),Z3998,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1187,Z2042,Z2998⟩,⟨⟨Z637,Z4089,Z637,Z637⟩,(R (R (R u91 Z1390 91) u95 95) u123 123),(R u124 (R u108 Z2259 108) 124),Z3463⟩,⟨⟨Z790,Z4164,Z790,Z790⟩,Z1542,(R (R Z2459 u47 47) u64 64),Z3745⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3940,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1048,Z1888,(R u127 Z2841 127)⟩,⟨⟨Z513,Z4019,Z513,Z513⟩,Z1216,Z2064,(R u127 Z3153 127)⟩,⟨⟨Z660,Z4107,Z660,Z660⟩,(R u124 (R u91 Z1430 91) 124),Z2311,Z3540⟩,⟨Z812,Z1643,(R u98 (R u82 Z2577 82) 98),Z3808⟩⟩,⟨⟨⟨(R u7 Z307 7),Z3960,(R u7 Z307 7),(R u7 Z307 7)⟩,Z1076,(R u98 Z1938 98),Z2904⟩,⟨⟨(R u91 Z555 91),Z4053,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1254,Z2115,Z3222⟩,⟨⟨Z703,Z4125,Z703,Z703⟩,Z1490,Z2339,Z3613⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R Z1729 u2 2) 34),(R u124 Z2693 124),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3907,(R u65 Z32 65),(R u65 Z32 65)⟩,Z917,Z1779,Z2749⟩,⟨⟨(R u1 Z411 1),Z3985,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u7 Z1132 7),Z2017,Z2958⟩,⟨⟨Z619,Z4074,Z619,Z619⟩,(R u82 Z1323 82),(R u108 Z2200 108),Z3352⟩,⟨⟨Z778,Z4147,Z778,Z778⟩,Z1528,Z2374,Z3684⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3926,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1000 82),(R u108 (R u98 Z1840 98) 108),Z2788⟩,⟨⟨(R u65 Z452 65),Z4004,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1191,Z2046,Z3016⟩,⟨⟨Z646,Z4093,Z646,Z646⟩,Z1394,(R u124 (R u108 Z2266 108) 124),Z3488⟩,⟨Z794,Z1548,(R u108 Z2474 108),Z3761⟩⟩,⟨⟨⟨Z275,Z3946,Z275,Z275⟩,Z1057,Z1898,(R Z2855 u115 115)⟩,⟨⟨Z539,Z4023,Z539,Z539⟩,Z1223,Z2088,(R u127 Z3163 127)⟩,⟨⟨Z666,Z4111,Z666,Z666⟩,(R u124 Z1438 124),(R Z2324 u111 111),Z3553⟩,⟨Z816,(R (R Z1655 u95 95) u128 128),(R u59 Z2596 59),Z3817⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3965,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u18 Z1083 18),(R u98 Z1948 98),(R Z2910 u128 128)⟩,⟨⟨Z560,Z4057,Z560,Z560⟩,(R u91 Z1265 91),(R u34 Z2134 34),(R Z3227 u128 128)⟩,⟨⟨Z718,Z4129,Z718,Z718⟩,(R Z1496 u95 95),Z2348,Z3617⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1735 98),Z2710,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3911,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z941 u27 27),(R Z1796 u115 115),Z2753⟩,⟨⟨(R u1 Z423 1),Z3990,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1168,Z2021,(R Z2962 u123 123)⟩,⟨⟨Z625,Z4079,Z625,Z625⟩,(R u82 Z1332 82),(R u108 Z2250 108),Z3434⟩,⟨⟨Z782,(R Z4153 u115 115),Z782,Z782⟩,Z1533,Z2378,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3930,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z1010 82),Z1874,Z2795⟩,⟨⟨Z471,Z4008,Z471,Z471⟩,Z1202,Z2053,(R (R u59 (R Z3042 u27 27) 59) u60 60)⟩,⟨⟨Z651,Z4097,Z651,Z651⟩,(R u91 Z1421 91),(R u108 Z2271 108),Z3495⟩,⟨Z804,Z1552,Z2499,Z3767⟩⟩,⟨⟨⟨Z282,Z3950,Z282,Z282⟩,Z1064,Z1904,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u91 Z544 91),(R Z4028 u115 115),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1227,Z2096,Z3175⟩,⟨⟨Z670,Z4116,Z670,Z670⟩,(R Z1468 u31 31),(R Z2328 u111 111),Z3561⟩,⟨Z820,(R u34 (R u1 Z1663 1) 34),(R u59 Z2609 59),Z3829⟩⟩,⟨⟨⟨(R u7 Z320 7),Z3969,(R u7 Z320 7),(R u7 Z320 7)⟩,(R u82 Z1103 82),Z1958,(R u59 Z2915 59)⟩,⟨⟨(R Z588 u44 44),Z4061,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u91 Z1277 91),(R u98 Z2148 98),Z3317⟩,⟨⟨Z722,Z4134,Z722,Z722⟩,Z1501,Z2358,Z3632⟩,⟨(R u18 Z891 18),(R u98 Z1740 98),(R (R Z2724 u55 55) u61 61),Z3879⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
