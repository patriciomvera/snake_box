import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2084754 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15369502784) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288719399) (lf 5973385299) (lf 3482023)) (node (node (lf 1204243) (lf 136354475212896) (lf 1204243) (lf 1204243)) (lf 101717107957927) (lf 53332555817045) (lf 3473761)) (node (lf 7969822190145161560200) (lf 175926222913568) (lf 127008828350631) (lf 13087473688)) (node (lf 123708011454621) (lf 927853687049044106) (lf 134706483716307) (lf 15033720928))) (node (node (node (lf 4764917767) (lf 15435874371) (lf 4764917767) (lf 4764917767)) (lf 106114751783085) (lf 1540279456911474758) (lf 3522847)) (node (node (lf 86321931657363) (lf 138554169589866) (lf 86321931657363) (lf 86321931657363)) (lf 66524816023605) (lf 1135030266232471756) (lf 3342701)) (node (lf 102815008776339) (lf 696397) (lf 1080992019110461640) (lf 102265050841116)) (node (lf 10773348927599370633250) (lf 8707854109071898132620) (lf 136905641320629) (lf 117659421818926))) (node (node (node (lf 11476770955) (lf 15369617486) (lf 11476770955) (lf 11476770955)) (lf 102816619602099) (lf 53332287348761) (lf 3522871)) (node (lf 47832447049751) (lf 864792845495992472) (lf 1585320401323032608) (lf 3187075)) (node (lf 87971601793174) (lf 56630687948871) (lf 68727060930605) (lf 95668115193886)) (node (lf 819750800901554310) (lf 53331750363153) (lf 136905574121688) (lf 117659958689846))) (node (node (node (lf 5301854219) (lf 138552827412566) (lf 5301854219) (lf 5301854219)) (lf 12416622771) (lf 123709622493337) (lf 3440975)) (node (lf 7896026205551489900678) (lf 12550774941) (lf 860261) (lf 9664413712)) (node (lf 53330676293661) (lf 15638012103) (lf 62129454063665) (lf 136350046027806)) (node (lf 6862972516324592599178) (lf 132506252353681) (lf 8389566557) (lf 12482986042)))) (node (node (node (node (lf 1597575) (lf 133053792796736) (lf 1597575) (lf 1597575)) (lf 11812593834) (lf 7852433429) (lf 3244303)) (node (node (lf 5570224147) (lf 16241279077) (lf 5570224147) (lf 5570224147)) (lf 101167352135846) (lf 68725718605853) (lf 3162467)) (node (lf 32437673631771) (lf 12953460897) (lf 127008761233574) (lf 123155503644696)) (node (lf 123708011454609) (lf 6241787981) (lf 134156727894226) (lf 16241279011))) (node (node (node (lf 11208417415) (lf 16107044931) (lf 11208417415) (lf 11208417415)) (lf 132504104607919) (lf 14564384979) (lf 3326245)) (node (node (lf 954862087519248530) (lf 136355683172466) (lf 954862087519248530) (lf 954862087519248530)) (lf 66524816023577) (lf 1135028616360984732) (lf 3457393)) (node (lf 1286173) (lf 1745091) (lf 7315742819) (lf 113260167282716)) (node (lf 1876141) (lf 14027448523) (lf 139104933028053) (lf 15369355310))) (node (node (node (lf 13624500363) (lf 133054732320846) (lf 13624500363) (lf 13624500363)) (lf 102816619585683) (lf 66526963769417) (lf 3440961)) (node (lf 87421443301511) (lf 3959840795) (lf 15101304993) (lf 83572547584016)) (node (lf 35736342749213) (lf 127007486173319) (lf 132507057873101) (lf 10603749406)) (node (lf 1400875) (lf 114912858316945) (lf 1024115) (lf 15369420854))) (node (node (node (lf 9961593105863934033926) (lf 15435874394) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 1515701) (lf 136904298930329) (lf 3342675)) (node (lf 84628054252200188107210760) (lf 16980123829) (lf 1908965) (lf 131951059927056)) (node (lf 53330676293649) (lf 14027399305) (lf 1657386792259289136) (lf 12214255651)) (node (lf 3288702989) (lf 8855446076609772716176) (lf 139104664527069) (lf 126456320278586)))) (node (node (node (node (lf 1335443) (lf 13826023502) (lf 1335443) (lf 1335443)) (lf 35737416622125) (lf 14295916693) (lf 3326235)) (node (node (lf 12013707411) (lf 16912449637) (lf 12013707411) (lf 12013707411)) (lf 1515577) (lf 53332555702301) (lf 3424615)) (node (lf 50029859659795) (lf 581699) (lf 66527500755017) (lf 131951596797976)) (node (lf 352291) (lf 14832738507) (lf 2007157) (lf 16912449571))) (node (node (node (lf 110511187435657) (lf 16643981379) (lf 110511187435657) (lf 110511187435657)) (lf 132503030833297) (lf 118211661586583) (lf 3359023)) (node (lf 30238650343447) (lf 136901614297269) (lf 1761487) (lf 3309941)) (node (lf 14832378013) (lf 1745101) (lf 129207851638955) (lf 15369207836)) (node (lf 30239724199943) (lf 53331750412365) (lf 9298276040562678857908) (lf 133052584837166))) (node (node (node (lf 112710479126669) (lf 123159664394326) (lf 112710479126669) (lf 112710479126669)) (lf 6863008549520194945170) (lf 119311441764505) (lf 3547567)) (node (lf 118209782161559) (lf 102816351084699) (lf 1013430876934635680) (lf 95667175669776)) (node (lf 53328528793625) (lf 8486466154191170060422) (lf 130307900154029) (lf 10603937822)) (node (lf 96218878664843) (lf 123709085573265) (lf 942187) (lf 133053121708086))) (node (node (node (lf 97317584773257) (lf 16643981402) (lf 97317584773257) (lf 97317584773257)) (lf 2007221) (lf 6241869907) (lf 3490135)) (node (lf 101715094462601) (lf 16980025501) (lf 57731273252903) (lf 85772107743256)) (node (lf 106113677910169) (lf 8560262142083443769480) (lf 132506789224625) (lf 12885426211)) (node (lf 15906218155) (lf 63228026216531) (lf 139104597410012) (lf 136351925076026)))) (node (node (node (node (lf 73735) (lf 1597530) (lf 73735) (lf 73735)) (lf 62125695688721) (lf 16443482325) (lf 3408159)) (node (node (lf 14161207443) (lf 138553901154406) (lf 14161207443) (lf 14161207443)) (lf 35737953558553) (lf 139103322218701) (lf 3309929)) (node (lf 87421711769747) (lf 1630403) (lf 136904835915977) (lf 10469269532)) (node (lf 1400995) (lf 15906513101) (lf 112434528969722038816768052) (lf 105564793733166))) (node (node (node (lf 221195) (lf 117661569302606) (lf 221195) (lf 221195)) (lf 1466419) (lf 53332287348821) (lf 3359031)) (node (lf 30238650327059) (lf 106115288703129) (lf 1843297) (lf 3424633)) (node (lf 1288047087694594070) (lf 1630279) (lf 1062978719843958954) (lf 133051376877596)) (node (lf 100617059360903) (lf 53331750412305) (lf 1693419988130136120) (lf 105565330604086))) (node (node (node (lf 3154370577) (lf 128657222615126) (lf 3154370577) (lf 3154370577)) (lf 7852171315) (lf 136903762043081) (lf 3342661)) (node (lf 118209782210711) (lf 12953542813) (lf 8634112179769926238370) (lf 9664225296)) (node (lf 35736342732825) (lf 7047094345) (lf 9298240007368016167084) (lf 126454441230366)) (node (lf 102816082649227) (lf 132505178579089) (lf 876603) (lf 12482797626))) (node (node (node (lf 936845489248239752) (lf 126458870415456) (lf 936845489248239752) (lf 936845489248239752)) (lf 1396146674501828646) (lf 6107586635) (lf 3244381)) (node (lf 7969714099905612644488) (lf 1135012671294636188) (lf 1612345298024710182) (lf 100065759117336)) (node (lf 88521223381137) (lf 99740291233316286277107722) (lf 132506722107568) (lf 14362001443)) (node (lf 1417357) (lf 133604958691475) (lf 3293443) (lf 113262583201856))))) (node (node (node (node (node (lf 1138823) (lf 126456722931776) (lf 1138823) (lf 1138823)) (lf 1360113478899417126) (lf 6241820755) (lf 3514795)) (node (node (lf 1543675923) (lf 138553498501216) (lf 1543675923) (lf 1543675923)) (lf 101717107957911) (lf 53332555817037) (lf 3490145)) (node (lf 1269787) (lf 1441187618644951072) (lf 127558852821190) (lf 113259898847256)) (node (lf 106113677861009) (lf 1053954476615417994) (lf 134706483716275) (lf 1876131))) (node (node (node (lf 4765048839) (lf 15436636262) (lf 4765048839) (lf 4765048839)) (lf 97318524526737) (lf 1540279456911474710) (lf 3178789)) (node (node (lf 99516071190675) (lf 133057014022256) (lf 99516071190675) (lf 99516071190675)) (lf 66524279119897) (lf 1008927826794610844) (lf 3285391)) (node (lf 102815008776331) (lf 11953940565911115726914) (lf 1117020816129425608) (lf 105563585773596)) (node (lf 1417379) (lf 1695823) (lf 139104664576213) (lf 11677679662))) (node (node (node (lf 13624254603) (lf 126457662455886) (lf 13624254603) (lf 13624254603)) (lf 133602945179827) (lf 66526426882121) (lf 3350935)) (node (lf 87421443301523) (lf 1116998273120780468) (lf 1585320401054597152) (lf 3391869)) (node (lf 1318945) (lf 127007486189767) (lf 110016382146554406048989228) (lf 100066161770526)) (node (lf 1035923583015338118) (lf 62128917192721) (lf 136905574121656) (lf 12214550582))) (node (node (node (lf 3154370567) (lf 15033172058) (lf 3154370567) (lf 3154370567)) (lf 1482931) (lf 136903762026649) (lf 3457359)) (node (lf 7896026205551422750854) (lf 16980074669) (lf 893029) (lf 123154966773776)) (node (lf 35736342700049) (lf 13490512009) (lf 1657386792527921232) (lf 138549069316126)) (node (lf 8633859947400709554314) (lf 8855446076609906966728) (lf 8389501021) (lf 123157785346106)))) (node (node (node (node (lf 1204363) (lf 136352327729216) (lf 1204363) (lf 1204363)) (lf 11812593830) (lf 14564368595) (lf 3490073)) (node (node (lf 3422773267) (lf 16242221170) (lf 3422773267) (lf 3422773267)) (lf 101167352135830) (lf 68725987057749) (lf 3309923)) (node (lf 50029859676187) (lf 106115288670369) (lf 1908841) (lf 15369175064)) (node (lf 8265006124671624773784) (lf 7315529805) (lf 134156727894194) (lf 16241680498))) (node (node (node (lf 13355901063) (lf 16107724912) (lf 13355901063) (lf 13355901063)) (lf 132503030849681) (lf 119311441748167) (lf 3326247)) (node (node (lf 1237015) (lf 138554706460786) (lf 1237015) (lf 1237015)) (lf 66524279021593) (lf 1843415) (lf 3482023)) (node (lf 10478164982626875818004) (lf 1679561) (lf 7315742795) (lf 117658213859356)) (node (lf 1876149) (lf 13893198023) (lf 139104933028021) (lf 126455514972206))) (node (node (node (lf 909820593553113227) (lf 136353267253326) (lf 909820593553113227) (lf 909820593553113227)) (lf 133603213631667) (lf 66526963769369) (lf 3473729)) (node (lf 100615985504407) (lf 12550824107) (lf 15101272273) (lf 85771570872336)) (node (lf 53328528793629) (lf 127008023044231) (lf 132507057873069) (lf 13087522846)) (node (lf 58827831894059) (lf 132505178595529) (lf 1024107) (lf 126456051843126))) (node (node (node (lf 1187857) (lf 15704342618) (lf 1187857) (lf 1187857)) (lf 12416622741) (lf 136903761928345) (lf 3359063)) (node (lf 88520954929289) (lf 12953428125) (lf 1941733) (lf 133050571571216)) (node (lf 88521357631641) (lf 15638143177) (lf 132507057856721) (lf 12215148598)) (node (lf 7315267629) (lf 1728595) (lf 16980549869) (lf 128655343566906)))) (node (node (node (node (lf 1597587) (lf 14362001475) (lf 1597587) (lf 1597587)) (lf 35737416622121) (lf 14832836821) (lf 3391773)) (node (node (lf 14161191059) (lf 16913309820) (lf 14161191059) (lf 14161191059)) (lf 35737953558581) (lf 68725987057693) (lf 3457383)) (node (lf 32437673615371) (lf 614467) (lf 108807751488355205353373736) (lf 136349643374616)) (node (lf 417827) (lf 15906480331) (lf 68727597867123) (lf 16912769148))) (node (node (node (lf 109960827576454) (lf 16644595832) (lf 109960827576454) (lf 109960827576454)) (lf 132504104607889) (lf 14430036119) (lf 3522863)) (node (lf 47830836387863) (lf 106115288719513) (lf 1761439) (lf 3342709)) (node (lf 14832345237) (lf 1876173) (lf 129758144512202) (lf 126454307012636)) (node (lf 56628540203047) (lf 62127843434573) (lf 2039929) (lf 136351119769646))) (node (node (node (lf 918828892453707914) (lf 14362124374) (lf 918828892453707914) (lf 918828892453707914)) (lf 8929043885775664726162) (lf 123709622509769) (lf 3178821)) (node (lf 100615985488019) (lf 102816283967642) (lf 1859683) (lf 100065222246416)) (node (lf 35736342749201) (lf 8486466157489704943750) (lf 139104396091597) (lf 123155906297886)) (node (lf 129204361732267) (lf 132505178595473) (lf 942171) (lf 136351656640566))) (node (node (node (lf 114910844690577) (lf 16912449626) (lf 114910844690577) (lf 114910844690577)) (lf 16443154581) (lf 51133398278171) (lf 3539287)) (node (lf 119307817394313) (lf 16979959965) (lf 1612345848116297798) (lf 86871619387416)) (node (lf 106113677910161) (lf 1663051) (lf 132506990739664) (lf 12886237248)) (node (lf 1450157) (lf 50033618214931) (lf 3162371) (lf 138550948364346)))) (node (node (node (node (lf 188423) (lf 15033172035) (lf 188423) (lf 188423)) (lf 62126769446957) (lf 14832803989) (lf 3440927)) (node (node (lf 12013756563) (lf 131957099724906) (lf 12013756563) (lf 12013756563)) (lf 66524816023607) (lf 139103322218653) (lf 3178861)) (node (lf 102815008792731) (lf 1663171) (lf 136905372803273) (lf 10940022812)) (node (lf 1466531) (lf 15906611405) (lf 112434676543674628493180980) (lf 11677491246))) (node (node (node (lf 352267) (lf 13825163342) (lf 352267) (lf 352267)) (lf 30240126951443) (lf 66526426882133) (lf 3424567)) (node (lf 47830836371475) (lf 136902151184565) (lf 53332555800657) (lf 3449251)) (node (lf 10805829787) (lf 47834058006599) (lf 129207784521898) (lf 136349911810076)) (node (lf 127005875364007) (lf 62127843434513) (lf 1693419987324829752) (lf 12214362166))) (node (node (node (lf 5301854225) (lf 131955757547606) (lf 5301854225) (lf 5301854225)) (lf 3825639445) (lf 119311441666201) (lf 3162443)) (node (lf 118209782145159) (lf 16980123835) (lf 8929260084949279064226) (lf 13087408144)) (node (lf 53328528777241) (lf 5436416009) (lf 9298240007367613317292) (lf 128653464518686)) (node (lf 129205167055019) (lf 132506252353737) (lf 745531) (lf 13087752250))) (node (node (node (lf 936845490254913676) (lf 128657893703776) (lf 936845490254913676) (lf 936845490254913676)) (lf 1396146674501828630) (lf 6107586587) (lf 3318163)) (node (lf 7969822190145161576596) (lf 1581121) (lf 128108608643271) (lf 102264782405656)) (node (lf 106113677893785) (lf 129206509478091) (lf 1085497268139327664) (lf 14362632278)) (node (lf 1941677) (lf 133605092909203) (lf 3326211) (lf 117660629778496))))) (node (node (node (node (node (lf 1204359) (lf 128655746220096) (lf 1204359) (lf 1204359)) (lf 97318524510375) (lf 7852499029) (lf 3547567)) (node (node (lf 1812111379) (lf 15705350250) (lf 1812111379) (lf 1812111379)) (lf 101717107859607) (lf 68725987057755) (lf 3514795)) (node (lf 17044376608787) (lf 12953526449) (lf 127558852821158) (lf 117657945423896)) (node (lf 123705863905425) (lf 1679437) (lf 134706483585203) (lf 15704809578))) (node (node (node (lf 10134560903) (lf 15704342595) (lf 10134560903) (lf 10134560903)) (lf 132503030849709) (lf 1540279456911376406) (lf 3227941)) (node (node (lf 99516339658901) (lf 136355548954736) (lf 99516339658901) (lf 99516339658901)) (lf 35737953443865) (lf 1135030266232471708) (lf 3375473)) (node (lf 711654513434574986) (lf 1646787) (lf 1117024664621449416) (lf 10469531676)) (node (lf 1482915) (lf 5302214727) (lf 139104664576181) (lf 123156980039726))) (node (node (node (lf 11476885643) (lf 128656685744206) (lf 11476885643) (lf 11476885643)) (lf 133603213615283) (lf 66526426882073) (lf 3375425)) (node (lf 100615582834835) (lf 1116998273120764056) (lf 15101305049) (lf 3416479)) (node (lf 18144022470681) (lf 127008023060679) (lf 110016824868412175078228012) (lf 102265185058846)) (node (lf 1035927981061849222) (lf 101553310987325458780586000) (lf 136905573990584) (lf 123157516910646))) (node (node (node (lf 5301854215) (lf 827482) (lf 5301854215) (lf 5301854215)) (lf 12148170901) (lf 136904298930377) (lf 3490127)) (node (lf 1253401) (lf 16980074653) (lf 958565) (lf 15369109520)) (node (lf 53328528744465) (lf 14564335817) (lf 1657386792527921200) (lf 11677319203)) (node (lf 8633913990596238000266) (lf 8265082710607389065360) (lf 68727329366109) (lf 12483076154)))) (node (node (node (node (lf 1335435) (lf 138551351017536) (lf 1335435) (lf 1335435)) (lf 11745444006) (lf 14832804051) (lf 3522841)) (node (node (lf 5570256915) (lf 16643981413) (lf 5570256915) (lf 5570256915)) (lf 101167352037526) (lf 53332555767837) (lf 3342691)) (node (lf 50031738724379) (lf 106115221553312) (lf 66528037642343) (lf 126454038577176)) (node (lf 8265006124671624773776) (lf 5436448781) (lf 134156727763122) (lf 16643981347))) (node (node (node (lf 13356032135) (lf 16241279043) (lf 13356032135) (lf 13356032135)) (lf 106114751766673) (lf 119311441748119) (lf 3244331)) (node (node (lf 17044108140563) (lf 138555109113976) (lf 17044108140563) (lf 17044108140563)) (lf 106115288719541) (lf 1843407) (lf 3506545)) (node (lf 10478164982626875817996) (lf 1745097) (lf 130307900334251) (lf 10469720092)) (node (lf 125356406571170) (lf 114363102478534) (lf 136905641074869) (lf 128654538260526))) (node (node (node (lf 1155085) (lf 138552290541646) (lf 1155085) (lf 1155085)) (lf 133602945163411) (lf 103972048137830297449857048) (lf 3506497)) (node (lf 100615582834823) (lf 12550824091) (lf 15101206689) (lf 86871082516496)) (node (lf 18144022437905) (lf 7896134315035445444742) (lf 139104127639757) (lf 113260301500446)) (node (lf 90068884532266470469812234) (lf 114912858284177) (lf 1024091) (lf 128655075131446))) (node (node (node (lf 5436219409) (lf 16107044954) (lf 5436219409) (lf 5436219409)) (lf 16443187381) (lf 9150593986187843240136) (lf 3424599)) (node (lf 101715631349911) (lf 16980123821) (lf 2007269) (lf 136349106503696)) (node (lf 88521357631633) (lf 14564270217) (lf 132507057856689) (lf 12482723875)) (node (lf 11879686315) (lf 50033618231379) (lf 16980549853) (lf 131953878499386)))) (node (node (node (node (lf 873787397950750854) (lf 14362894422) (lf 873787397950750854) (lf 873787397950750854)) (lf 35737416622097) (lf 16443449557) (lf 3522845)) (node (node (lf 10403111059) (lf 131956831289446) (lf 10403111059) (lf 10403111059)) (lf 66524279136309) (lf 105181121517887267174711324) (lf 3506535)) (node (lf 50031738740763) (lf 680003) (lf 136905372803303) (lf 138548666662936)) (node (lf 811043) (lf 13758980237) (lf 68727597867093) (lf 100067235512366))) (node (node (node (lf 109961364447366) (lf 16912449603) (lf 109961364447366) (lf 109961364447366)) (lf 1080969475564880044) (lf 972895731106496662) (lf 3309875)) (node (lf 47830433718279) (lf 136902151184567) (lf 1695903) (lf 3252619)) (node (lf 8117288054694580748428) (lf 1876181) (lf 129758144512170) (lf 128653330300956)) (node (lf 56628540137479) (lf 53331750412361) (lf 1693419988130267224) (lf 138550143057966))) (node (node (node (lf 2080514059) (lf 15369683030) (lf 2080514059) (lf 2080514059)) (lf 8929061900174174208146) (lf 136904298930391) (lf 3227973)) (node (lf 118209782145171) (lf 12953542837) (lf 106994141370980030466244642) (lf 102264245534736)) (node (lf 53328528793617) (lf 5436416071) (lf 139104396091565) (lf 10604027934)) (node (lf 129205167038635) (lf 132506252353741) (lf 942139) (lf 138550679928886))) (node (node (node (lf 792721505079361672) (lf 15033213024) (lf 792721505079361672) (lf 792721505079361672)) (lf 1499191) (lf 6241869899) (lf 3277145)) (node (lf 119309428072601) (lf 864793395117523100) (lf 1612345848116297766) (lf 10939990040)) (node (lf 123705863954577) (lf 50033081294923) (lf 132506990739632) (lf 1597603)) (node (lf 11879686285) (lf 102158438020455122562727954) (lf 3227907) (lf 12885450816)))) (node (node (node (node (lf 319495) (lf 15033983072) (lf 319495) (lf 319495)) (lf 62126769446953) (lf 16443416725) (lf 3473695)) (node (node (lf 14161240211) (lf 133056611369066) (lf 14161240211) (lf 14161240211)) (lf 66524279136281) (lf 139103053717661) (lf 3244397)) (node (lf 102814874558611) (lf 1728707) (lf 9150666052579048063176) (lf 95667980976156)) (node (lf 1859747) (lf 14832738445) (lf 139104933028083) (lf 13087653934))) (node (node (node (lf 614411) (lf 123159127523406) (lf 614411) (lf 614411)) (lf 32439284424723) (lf 53332287348809) (lf 3473719)) (node (lf 30238650327047) (lf 136901614280857) (lf 1585320401323098192) (lf 3506553)) (node (lf 10805829783) (lf 56630151028807) (lf 1941613) (lf 138548935098396)) (node (lf 127005338427527) (lf 62128917192781) (lf 136905641238713) (lf 13087719478))) (node (node (node (lf 5301985297) (lf 133055269191766) (lf 5301985297) (lf 5301985297)) (lf 7852204085) (lf 136903762043033) (lf 3342667)) (node (lf 7895918115861830975622) (lf 12550840477) (lf 8929278099347788546210) (lf 113259361976336)) (node (lf 35736342732817) (lf 14027399367) (lf 1974385) (lf 131951999451166)) (node (lf 129204361715851) (lf 123709085524113) (lf 2072701) (lf 113262180548666))) (node (node (node (lf 936845490254913672) (lf 131956428636256) (lf 936845490254913672) (lf 936845490254913672)) (lf 1396146674501730326) (lf 12765561280206010400794) (lf 3375457)) (node (lf 7969822186296669536392) (lf 175926222979120) (lf 128108608643239) (lf 105563317338136)) (node (lf 123705863938201) (lf 129206375243915) (lf 1990771) (lf 737315)) (node (lf 15906218125) (lf 963886882651390098) (lf 3350935) (lf 12885639232))))) (node (node (node (node (node (lf 1335431) (lf 131954281152576) (lf 1335431) (lf 1335431)) (lf 96768768688294) (lf 6241820693) (lf 3383707)) (node (node (lf 3422724115) (lf 16108003440) (lf 3422724115) (lf 3422724115)) (lf 100617327796375) (lf 53332555816989) (lf 3539297)) (node (lf 17044376608779) (lf 12953526433) (lf 127558852591782) (lf 10201284632)) (node (lf 123708011454617) (lf 7315497035) (lf 133605898215603) (lf 16107462768))) (node (node (node (lf 11208302727) (lf 15705071722) (lf 11208302727) (lf 11208302727)) (lf 106114751783057) (lf 1540278906820018198) (lf 3309861)) (node (node (lf 117108525703317) (lf 138554572243056) (lf 117108525703317) (lf 117108525703317)) (lf 66524816023593) (lf 1135030266232406172) (lf 3441009)) (node (lf 837756402512576650) (lf 1679555) (lf 1925227) (lf 13087506460)) (node (lf 1482925) (lf 1504246261309063238) (lf 134706483601589) (lf 11677769774))) (node (node (node (lf 13624369291) (lf 131955220676686) (lf 13624369291) (lf 13624369291)) (lf 133602810945683) (lf 66526963769429) (lf 3408193)) (node (lf 118207768879251) (lf 1531963) (lf 15101305041) (lf 3383707)) (node (lf 18144022470673) (lf 127007083520135) (lf 139104396091627) (lf 105563719991326)) (node (lf 3825606697) (lf 132505178595533) (lf 136904768684216) (lf 12214640694))) (node (node (node (lf 5301985311) (lf 1876058) (lf 5301985311) (lf 5301985311)) (lf 16443154611) (lf 123709622395033) (lf 3244369)) (node (lf 84628054252200188107210772) (lf 12953493661) (lf 1876195) (lf 128652524994576)) (node (lf 53330676293657) (lf 15638077641) (lf 1657386792527724592) (lf 11678277678)) (node (lf 1417261) (lf 8855378520966094717072) (lf 1711436585663037532) (lf 15369453626)))) (node (node (node (node (lf 1597579) (lf 13825065027) (lf 1597579) (lf 1597579)) (lf 1450033) (lf 16443416787) (lf 3244315)) (node (node (lf 10134659219) (lf 16644874360) (lf 10134659219) (lf 10134659219)) (lf 100617260679318) (lf 68725987057741) (lf 3359079)) (node (lf 32437673615379) (lf 1597507) (lf 62129454243913) (lf 128653061865496)) (node (lf 319523) (lf 14027432139) (lf 133605831098546) (lf 16644333688))) (node (node (node (lf 84122371432583) (lf 16241942642) (lf 84122371432583) (lf 84122371432583)) (lf 132504104607917) (lf 14430134423) (lf 3326251)) (node (lf 17044108140551) (lf 101717107974297) (lf 1843359) (lf 3539313)) (node (lf 10805813403) (lf 1876169) (lf 130307900137643) (lf 123155772080156)) (node (lf 1368103) (lf 1712209) (lf 9298262528114529304756) (lf 131953073193006))) (node (node (node (lf 95118293082253) (lf 14362034262) (lf 95118293082253) (lf 95118293082253)) (lf 133603213598867) (lf 136903762043093) (lf 3522881)) (node (lf 118207768879239) (lf 12550758555) (lf 123709890961617) (lf 10939924496)) (node (lf 35736342749209) (lf 8486430125394151096454) (lf 139104127639725) (lf 117658348077086)) (node (lf 102816082665643) (lf 132506252353743) (lf 1024059) (lf 131953610063926))) (node (node (node (lf 114910844559501) (lf 16241279066) (lf 114910844559501) (lf 114910844559501)) (lf 1482901) (lf 8265118743802991411352) (lf 3473751)) (node (lf 119307817394327) (lf 16980123805) (lf 1892455) (lf 138548129792016)) (node (lf 88521357598865) (lf 15638012041) (lf 132507057660081) (lf 12483584058)) (node (lf 1417387) (lf 47834460741651) (lf 16980484317) (lf 133053390143546)))) (node (node (node (node (lf 1105927) (lf 737347) (lf 1105927) (lf 1105927)) (lf 62126769446959) (lf 14564368533) (lf 3359007)) (node (node (lf 12013723795) (lf 136354877866086) (lf 12013723795) (lf 12013723795)) (lf 35737953558569) (lf 139103322218709) (lf 3539303)) (node (lf 85232590957988797898440714) (lf 811075) (lf 132506789404873) (lf 86871887822876)) (node (lf 1368227) (lf 14832771277) (lf 68727597867061) (lf 102266258800686))) (node (node (node (lf 106507) (lf 16913031292) (lf 106507) (lf 106507)) (lf 1080969475564863632) (lf 1777753) (lf 3326259)) (node (lf 47832447000599) (lf 136901614297241) (lf 123159665295518) (lf 3375481)) (node (lf 1302559) (lf 1026937276964864194) (lf 129758144315562) (lf 131951865233436)) (node (lf 88858040197222780681601030) (lf 62128917192783) (lf 1693419988130267192) (lf 102266795671606))) (node (node (node (lf 2080514055) (lf 126458199326806) (lf 2080514055) (lf 2080514055)) (lf 1482805) (lf 123709622509721) (lf 3293509)) (node (lf 100615985488007) (lf 12953542829) (lf 133606435250403) (lf 105562780467216)) (node (lf 53330676293663) (lf 5973352521) (lf 132507057627309) (lf 15369224222)) (node (lf 129204227498123) (lf 123709085556881) (lf 876635) (lf 105565599039546))) (node (node (node (lf 936836693155217544) (lf 15369764960) (lf 936836693155217544) (lf 936836693155217544)) (lf 31339772698647) (lf 6241869851) (lf 3359067)) (node (lf 6789122479188201341064) (lf 1135012671697354924) (lf 1612345848116068390) (lf 95667712540696)) (node (lf 123708011454623) (lf 50033081278475) (lf 132506990543024) (lf 13825761358)) (node (lf 15906250925) (lf 133605092925651) (lf 3260675) (lf 13087801408)))) (node (node (node (node (lf 2617434119) (lf 1876163) (lf 2617434119) (lf 2617434119)) (lf 62126769446929) (lf 1761367) (lf 3490079)) (node (node (lf 14161436819) (lf 136355146301546) (lf 14161436819) (lf 14161436819)) (lf 35737953542169) (lf 139103053652125) (lf 3309933)) (node (lf 102814874558603) (lf 1859779) (lf 1117024664621465828) (lf 100066027552796)) (node (lf 368681) (lf 15906480269) (lf 136905641320661) (lf 113261375242286))) (node (node (node (lf 10403029131) (lf 13825253454) (lf 10403029131) (lf 10403029131)) (lf 92487031319405306755432466) (lf 66526963769431) (lf 3506487)) (node (lf 47830836371463) (lf 136902151184537) (lf 1585320401323098144) (lf 3539321)) (node (lf 10671579287) (lf 56630687899719) (lf 68727060930637) (lf 10940039198)) (node (lf 127005875298439) (lf 62128917192777) (lf 136904835801273) (lf 113261912113206))) (node (node (node (lf 3154370571) (lf 136353804124246) (lf 3154370571) (lf 3154370571)) (lf 7852171285) (lf 136904298930389) (lf 3359055)) (node (lf 7896026205551489900690) (lf 16980074677) (lf 827491) (lf 117657408552976)) (node (lf 53328528777233) (lf 14564270279) (lf 62129722499121) (lf 133051511095326)) (node (lf 129205167022219) (lf 132505178546321) (lf 8389566573) (lf 117660227125306))) (node (node (node (lf 7674638256168252833928) (lf 133055940280416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1396146124410372118) (lf 1810525) (lf 3440993)) (node (lf 7969822190145161576584) (lf 175926222979104) (lf 128108608413863) (lf 10201096216)) (node (lf 123705863938193) (lf 129206509461643) (lf 7852679219) (lf 1335386)) (node (lf 1433647) (lf 1744981) (lf 3449251) (lf 123158187999296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e62457c4e30a89 0x1b5a10cc219043e 0x86610c86d1042e 0xcda458c3b7074d) (w 0x8642b448b386ca 0x22de363868e916b 0x1b1c30b48b98c8a 0x4e445ec6451177)) (q (w 0x21e42868880917f 0x230e45e83009183 0x112c38848c58272 0x4e2463c8a510fa) (w 0x1fc40ab88c9822a 0x193a465c8710ec2 0x2336181864f8c0a 0x233e34886bb0c35))) (q (q (w 0x1924468c6bb0d71 0x1ae435d86a691a7 0x235e26b850291ab 0x18c222dc45b066d) (w 0x1aec33f46318d8e 0x236e26188d98d72 0x55c26148dd8b72 0x238628685b491bf)) (q (w 0x1ada471c8bb0cf9 0x1b1c33e48e58d8e 0x23a645b86b691cf 0x23ae28688e109e6) (w 0x68432b867b0c4d 0x180434948ed8646 0x2396472863891df 0x23c618d831f0a65)))) (q (q (q (w 0x1a92479c38f1165 0x181431048f58d8e 0x1a7635a869c91ef 0x23e60d085450c4a) (w 0xc8c2a2869d0ca9 0x23ee0ed820c8d3b 0xa2a47ec1b30405 0x6e414648ff8496)) (q (w 0x16042994901819a 0x241610b83029207 0x241e43684870e6d 0xa2a484c0c50515) (w 0x17643f0490b8156 0x143445a490d8bae 0x55c0a986e2916b 0x121c0b5872a921f))) (q (q (w 0x10fc225884f0e0a 0x24460a184c30982 0x244e0cd824f0029 0x16c248ac29b04f1) (w 0x23d4347491784da 0x159248dc5631233 0x82248ec5bb11aa 0x24860e9891f844a)) (q (w 0x15ca491c26104a1 0x1ad432a49258a8e 0x24a62ce858c924f 0x24ae40a877b0029) (w 0x1934496c6850d05 0x198a498c4c1125f 0x1a1433246638d56 0x17fe2ff863a8ccb))))) (q (q (q (q (w 0x19da31dc8e30981 0x17343f946778d8e 0x2062499c7e10d57 0x220a49ac8370b9a) (w 0x5249bc7e305ca 0x47c3bfc8190efe 0xc0249cc7e1023a 0x20dc00a49319262)) (q (w 0x1dcc00a493b8f26 0x207400a47738fee 0x1dbc00a47818f02 0x125c19b476f8fb6) (w 0x114422d481d8932 0xcdc3c1801488a3 0x1e0e363863888b7 0x191249ec8d30b71))) (q (q (w 0x250613e893f8f06 0x9f44a1c6030c7d 0x13b42f849458c3e 0x1aec336494789d6) (w 0x10944a4c61b0cdb 0x2536363866a9297 0x17fc30d494f8d6e 0x1ef43b5801492a3)) (q (w 0x181630286328ed7 0x1fec3e0829b10bd 0x1ef60dd828e8c67 0x1f143e0843f0fa5) (w 0x25564a6867c92a7 0x187a361c6c50d85 0xa6c440461f8c06 0x13024abc7c50ffe)))) (q (q (q (w 0x6b2301c6030d06 0xc8a3bdc8550ef6 0x1e4c0d649598ca6 0x17f431447939126) (w 0x16742e245fd8342 0x13b42d081ac8c53 0x162a4adc1970b8a 0x257e273895d89da)) (q (w 0x1dfa4b0c92f0601 0x14da4b1c1230242 0x16742c5496583b6 0x25a626b853492cf) (w 0x197a4b5c1bb0415 0x25be33e896d8d8e 0x25c644c8515114d 0x15da4b9c59d0b81))) (q (q (w 0x23bc33749758aa6 0x106c09980a892ef 0x98c144413384de 0x1fac2ed886a8837) (w 0x23c0994979921a 0x25f635d866092f7 0x14224bfc1bb0419 0x524c0c319063e)) (q (w 0x524c1c7670f3a 0x2a23bbc8110eee 0x42c431498584ca 0x13b42c449878e5e) (w 0x764104498989ce 0x70e0cb81c29317 0x15dc2ba83670a45 0x13a427685c2931b)))))) (q (q (q (q (q (w 0x314124828a931f 0xd941b585789323 0x265630086a89327 0x3c023853709b9) (w 0x1e8421f87b289bb 0x220c2448862932f 0x7ec29b44898e5e 0xe642ad499983de)) (q (w 0xcc41f4499b89d6 0x85418143e9865a 0x1f0c0d98868933b 0x26860e78208933f) (w 0x188c2f9c6c10be5 0x16da311c1a10002 0x112c2dc49a38a16 0xdb61b68032934b))) (q (q (w 0x181e303863904f5 0x239613e88e50b75 0x82a4d3c1ed03c9 0xa6c38949a9804e) (w 0xa6c3cc49ab8532 0xf2c19b49ad8f2a 0x26c614e85b8935f 0x13e24d2c29d1349)) (q (w 0x139c26d49b38366 0x180431e44db833a 0x26de14d8302936b 0x197a4dcc5470a69) (w 0x180432548f591ea 0x26ee2c885f08c03 0x1aa24dec1db0411 0x1aa618186018c02)))) (q (q (q (w 0x9ea4dfc5470be1 0x26ea4e0c2ff127e 0x9c42f849c38a7a 0x271e0f98208938b) (w 0x26d434949c983de 0x196e360865a8d27 0x85c3d782150dd1 0xa7440549b583fe)) (q (w 0x27361a185029397 0xcda4e7c6bb0d21 0x1743fc49d18826 0x2756291857293a7) (w 0xcda4ebc1f305e9 0x103419b49d988ca 0x171c13685ae93b7 0x11142dc49dd8b82))) (q (q (w 0x13dc349827c93bf 0x278629085c08d27 0xa3a4cdc1fb1335 0x1bd400a49e38386) (w 0x9a418646f58e02 0x279635385688e03 0xc8c00085f30ca5 0x279e13182508be7)) (q (w 0x27a62f682710b61 0x27ae16d82d90951 0x27724f6c3db066d 0x162a4f7c5c109da) (w 0x92c14749f189a6 0x27d612582d293e7 0x17c24fbc1f30619 0xa6437b49f9882a))))) (q (q (q (q (w 0x139c26c49fb8f2a 0x27f64b084be89b3 0x12962528331094d 0x1ab2253c3c30985) (w 0x10642c449ff8d0a 0x1e5402c86d29403 0x28162ed886c9407 0x108a503c5d710d9)) (q (w 0x12fa504c1391292 0x283609c8a0b91c6 0x163a507c0b30271 0xddc2f94a118496) (w 0xd742834a1386ea 0x135c2c44a1586ce 0x28660fd85f0942f 0x16d249ec93d05fd))) (q (q (w 0x140c2c4850b0b22 0x287628a85789437 0x109450fc9550985 0xc8c49386669443) (w 0xfb42f943c5878a 0x118419b466787e6 0x117c4ec446188ce 0x27661ea89ec924f)) (q (w 0x4e24f6c8e30985 0x236c2dd4a238212 0x252a46dc50d0896 0x289650780b30882) (w 0x162a4ffc9ff0d05 0xa840d04a278496 0xc0417f821d0436 0x28ae2e687a29453)))) (q (q (q (w 0x1ed2516c5db0f2d 0x28c62d18a2f8b9a 0xe9a519c16f0281 0x19c24b7c4c312de) (w 0x28d613d89439286 0xbfa51bc05b0da1 0x185c3638a398c8a 0x28da51ec1391477)) (q (w 0x8e413d4a3f830a 0xeec2bc87ae9483 0x254413d4a43875e 0x4e423d842292a3) (w 0x194436386210cd6 0x304522c6870cfa 0x27b64f68138948f 0x4e2524c3b70ac5))) (q (q (w 0x292e060894b9296 0x130a526c1df13e9 0x92c5164a4f876a 0x12fa529c58d14a3) (w 0x52c38e4a558896 0x1a2c26a84f294af 0x296e4cc81ac94b3 0x168c52eca2b0f69)) (q (w 0x2986172871c94bf 0x298e24284870f6a 0xc8a523ca47097d 0x295c25f46598cb2) (w 0x2996016850494af 0x16ea078c0f100e9 0x1ebc28684f311d2 0x239c31c4a678f56))))))) (q (q (q (q (q (q (w 0x246c2794639897e 0x29a62b585c09237 0x29ae05b81671441 0x29b628683b71235) (w 0x244a338c6850ce1 0x16c3a04a6f83be 0x238e471813894e3 0x143447088d50ac5)) (q (w 0xbfa539c7ab0f5e 0x29de3438a758c9e 0x29ca320c6510c81 0x12f2539c7af076e) (w 0x9fa53cc56313fe 0xac1464a7b8c82 0xedc2b34a7d805a 0x12c41a883ac94ff))) (q (q (w 0xa2c01481c286a3 0x92c3ca4a818512 0x2a1606081389507 0xc8c34486c10ca5) (w 0x195c33d86b08ca7 0x6b2543c3230b36 0x153c2ed879705be 0x1d9c3d185cd0f6a)) (q (w 0x14342794a898f52 0x13440c286d09517 0x12b43cf83af1486 0x290e2b18565041e) (w 0x2a3633f866d0845 0xa3a547c0990515 0x162a548c5090056 0xc8a549c5a10486)))) (q (q (q (w 0xb41a646558caa 0x142254ac5030a0a 0x14942814a978692 0x2a6e28a85c09533) (w 0x27b254ec59d0be1 0x52c08586f70162 0x278438e843708ba 0x1ed42ce8a9d093e)) (q (w 0x294a54fc7a90b9a 0x1e542e687b50b3a 0x1e7c3d183b7153e 0x12cc25887a50e82) (w 0x1e7419b8a890956 0x2962529c7af0f52 0x199c2fc850f0cf6 0xddc1f9801b0002))) (q (q (w 0x19ac4588421084a 0x1a1436386950cbe 0xd0425e86830cfa 0x90c2c64377876e) (w 0x2cc37b450f8b42 0x255425e4667884a 0xc1a84a59884a 0xb2c1bb81e10f3e)) (q (w 0x10dc29b87a30f4a 0xe441cb84991332 0x2a742c689e108fe 0x1e8451587b50b3a) (w 0x1d9c3b2879b14a6 0x2a24293857d0f4e 0x1e7419b83850f56 0xc8a1bbc7af0f52))))) (q (q (q (q (w 0x19ec19e8a2b8cae 0x684269862709e6 0x16542cb81c70b12 0x23842dd85690b22) (w 0x1a1435e86950d5a 0x29e425e85410d06 0x162219ec3b70a1a 0x16c22cac59109a6)) (q (w 0x165e2c4858f04ce 0x1aec356c1eb13c9 0x29cc34d86b90a8a 0x1a242c886c10b6a) (w 0x1e6c26984d50b12 0x149c2be87a70eca 0x1ebc1db87ab0a1a 0x12f423f85f08a8b))) (q (q (w 0x1a3c2c886c70cfa 0x1eac28684f311d6 0x26ea344c7af076e 0x1adc25e88e108fe) (w 0x1514344469b8cfa 0x1a72360c79f0682 0x15a4224844703d6 0x1e6c352869b0ac6)) (q (w 0x1a6e3da850d0f4e 0x27cc34ec9ad05fd 0x4e434280ab0c9a 0x12f4085814b0d06) (w 0xb6c531871d0f32 0x151427a81af05ca 0x1a3c30b87b50a1a 0x1a6c36385db0f2e)))) (q (q (q (w 0x1ebc3d58527076e 0xdf40ef85368a8b 0x10d406780c7002a 0x1a2c26a84f30672) (w 0x1bdc19186570cf6 0x10dc2258449088e 0x1e6c2ed87970a8a 0x1e743d387670eca)) (q (w 0x1b1c347850d0afa 0xe143d783b70d36 0x1e8c2e685270f56 0x12c43d287410f3e) (w 0x31e3d984ab0966 0x295a067c2cb0b19 0x1aec33f82e514c6 0x33c2c885b50d72))) (q (q (w 0xdec3a08537145a 0x1ed4360850d096a 0xe143d589970b9a 0x31c3d087b30f5e) (w 0x14d41658796819f 0x23ac26985db0b1e 0x1e640a48a2886fb 0x1e5c17282db0e3a)) (q (w 0x1a3c36386450bb6 0x189c34584d509e6 0x10ec19186570cf6 0x17c42c8837d0886) (w 0xd042e687b5103a 0x12b4257879f0e82 0x1d943cd80cf0f4a 0xe14293857d0f4e)))))) (q (q (q (q (q (w 0x1eac3d787b30a1a 0xcdc1bb80c70f42 0x1e8c54487a90f3a 0x33e1ec8576818f) (w 0x16341c8826314b5 0x23fa191c59d153a 0xc8c5174377856e 0x1e7419b8a890ece)) (q (w 0x29843cb43238f52 0x29c21bec1150216 0xfb450945458966 0x1084288801f07e6) (w 0x19ac27984f9074e 0x1a1436386950cbe 0x12f452c86830cfa 0x242c4d6401f8682))) (q (q (w 0x5a449e8a210522 0xbbc2c885830f32 0x121c3da871d0be2 0x265c1a0801f090a) (w 0x1b4426985450f42 0xf643cf85330f4a 0xf1c1c789d9072e 0xc8c3d989d5075e)) (q (w 0x2a243d387650f36 0x1ea43ce83370f56 0x1b42063c7a3018e 0x55c0aa87990466) (w 0x6b41718a2c8647 0x1d9c2e687b504c6 0x31c2cf858d0f52 0x1a743cc45118f46)))) (q (q (q (w 0x185e29f8a788a8b 0xe0232bca77097d 0x197e29a85330092 0x19ae3d58a8b0f5d) (w 0x143419e83b70c2d 0x29b42f288ea867b 0x1a4219ec341067a 0x1ebc33588b112fa)) (q (w 0x185e24b85f08bcb 0x185c51746918b46 0x1a243da46178f46 0x1d943cd87af067a) (w 0xd042c484d30f4e 0x17c43da433d8f56 0x1e6c00f847f090a 0x1a3a344c7a70eca))) (q (q (w 0x1a243d1468f91ce 0x265c19e89d5075e 0x1ea43cf86170f4a 0x134c3d087b30f56) (w 0x29443ca433d8b12 0x127438e814b148e 0x17343da85f108fe 0x1e8c3a087a5132e)) (q (w 0x163419e84b5095a 0x1e8454480c70a22 0x10d219ec0c714be 0x19ac09c83390156) (w 0x1a1432886950c42 0x52c26086830d0e 0xdf423f84130e3a 0x17343da85f1093a))))) (q (q (q (q (w 0x263230bc7af076e 0x1512191c7a90646 0x176c3cb82db0496 0x130434186850c9a) (w 0x17343da85f108fe 0x185c4ea83af0646 0x1d043d987a90b1a 0x1e8c32f84d31462)) (q (w 0x12cc25887a50f3e 0xcc4288833d0956 0x31e544879d018e 0x17c2191c47f0979) (w 0x144652e833d903a 0x7822a2c3411161 0x163c02482cb03de 0x135c299876712d2))) (q (q (w 0x15ca063c0c71512 0x6bc27a46178a2a 0x1a0e4a784208c43 0x28ba34ec2a91279) (w 0xa414446b9867a 0xad42e246bb8516 0x136e18f84da8d83 0x1362363c0911309)) (q (w 0x66c12a44d9833a 0x7060cb81c084ab 0x16ba1fec31d07f9 0xc641a945af89da) (w 0xd3618c834c86a7 0x782129c19b04a5 0x6640f241e18332 0x78e0cc81e283cb)))) (q (q (q (w 0x7121c0c31b0701 0xc641a741c5832e 0x9460cd8250869f 0x16c23b3c4ed122d) (w 0xc6c1c145b189da 0x239e18d88f28707 0x147228fc4e90a3d 0x13a4290451d89d2)) (q (w 0x1496274852491e7 0x15622adc4eb0ab5 0x13a4291455989d6 0x242e0cd89228a47) (w 0x27a248bc199134d 0x13942cd49238832 0xde618983788b37 0x144a0c8c1910399))) (q (q (w 0x13942cc41cd89c2 0x8fe0c9823e8a27 0x150a0c7c18f036d 0xc541fa41b789c6) (w 0x6560ca84d487eb 0x137226ac19b13cd 0x110453544dd833a 0x1e00381ac8a87)) (q (w 0x200fc43f003d 0x17ec00045998bf2 0x17d62fa80008bf3 0x682000c5f70001) (w 0x189c0d045f78c4a 0x17ee36286128343 0x1832305c6850c15 0x194430a460d8ca2)))))))) (q (q (q (q (q (q (q (w 0x17d635a85f48c27 0x19522fbc6b50bed 0x1a8c00046158d6a 0x166633d85988003) (w 0x1842312c67b1455 0x190c31546118c86 0x18ae321862e8c4f 0x17e2317c6430c6d)) (q (w 0x65c00a45f98c86 0x6960d28014832f 0x520cec19d0029 0x66c00a41998332) (w 0x68e0d180148337 0x5231bc73f0029 0x1e1c00a46438f16 0x195638d80148ca3))) (q (q (w 0x5233dc78f0029 0x1b3c00a46858f0a 0x3600681ac802b 0x6b2008c0110359) (w 0xc5c0ca41ad8eea 0xc7c26c419589be 0x1a8e276892289bf 0x6b20cec31f0339)) (q (w 0x1d2c31b41ad903e 0x190e41786428c6f 0x1952328c82b0ca1 0x20cc33d46558e4e) (w 0x1a1641386848cf7 0x137200ac6db0029 0x54451244dd808a 0x1b1627580068d6b)))) (q (q (q (w 0x1e7419b840f0a21 0x14460638a890f52 0x2a243d4879d0d71 0x110c21d86248d73) (w 0xe9c2af8a428877 0x199435386f70602 0x1a544e784450c9e 0xd0433588eb0d2e)) (q (w 0x12ac3d084ad0f3e 0x1b3e3d587af0a1a 0x652341c68311c1 0x10dc21d86cf0d16) (w 0x1e9c3d7851d0d06 0x12b43cf83410f36 0x1ecc3d584ab0f42 0x1c743cc814913aa))) (q (q (w 0x1ed42ce82e505b6 0xe442ed85cd0f2e 0x16042998373071e 0x15f43d486b90b22) (w 0xe141f58a890a4e 0x144425787410f46 0xd2c1fe4511818e 0x4228ec09f0336)) (q (w 0x704145826d03de 0x27c1a6858b0a12 0xcc41fe80050132 0x12425584ad0702) (w 0x144426b89690a66 0x14463d48a89018e 0x14443d685d70f45 0x1a0e2eb87ac8a23))))) (q (q (q (q (w 0x70a35cc2831215 0x1c0cd46cf804e 0xe6c2bb46db801a 0x1c9e15483028e37) (w 0x1cfe16981ef03c5 0x18d23bac64f0601 0x253c21147858b32 0x23442dd47878b72)) (q (w 0x1e3e320827a8f17 0x275240fc10b1509 0x1034500482b8aa6 0x162c207858e91d7) (w 0x253e2cf8a9a9247 0x25f606b80d30339 0xff24c2c09907f9 0x6fc14649a7813e))) (q (q (w 0x27962fc868c9377 0x16ea4f3c20f0601 0x142c4f4c30311a6 0x28062bb8573041e) (w 0x260a509c5f90cd1 0x28960068011000e 0x283a514c2c50515 0x8e44f84a2b8216)) (q (w 0x934069828a93e3 0x28c627e8288945f 0x28224c1c34b1305 0x117c4a74a438166) (w 0x1e1e05b878688bf 0x253e3d885d30f45 0x23d62b188f5074d 0x294629d81f10ab5)))) (q (q (q (w 0x1c72529ca990f55 0x2dc2114a578216 0x1e1e14e878694b7 0x1a7a52fca750ce5) (w 0x294a0dbc1b70c4a 0x294e3d483390682 0x29862a0853f11d9 0x2a12535c1030271)) (q (w 0x18042b44a718206 0x1c9c37b4a9f8606 0x6040be87990432 0x14ca0c0c17f0286) (w 0xebc34447278722 0x135c2c087ab13aa 0x2a243d987a909a6 0x1ea45124689818e))) (q (q (w 0x2a860b089fc944b 0x26fa551c1f31449 0x135c2c089d5072e 0x1eac26b8a52954b) (w 0x31c1f584210682 0x77c4c18a98954f 0x2a243d4896909ae 0x28924c1c0c707f6)) (q (w 0xe440ea89bf0b4a 0x1e7432f85330a6a 0x127c19b4aa99512 0x19dc23e4aab893a) (w 0x298c51643a5874a 0x9740e388f8945b 0x29e42dd856903d6 0x27e247cc8e10a1a)))))) (q (q (q (q (q (w 0x59c17f49f98826 0xd1428b8502955b 0x2ac61778798955f 0x2aba559c32b0cbd) (w 0xd742b94aaf89ae 0xd9c2ba4ab586c2 0xc0c3cc4ab78aee 0x2aee26b85969573)) (q (w 0x166a55ec4d70a65 0x162255fc5bb04ba 0x16d2560c5a307ee 0x16942c54abf957e) (w 0xf400d85f89587 0x2241fa4ac5874e 0x19a2563c421084a 0x109404483f5158a))) (q (q (w 0xce446b40898842 0x185433c84949593 0xe9c01e8378892b 0x19e649784be8c2b) (w 0x2b1630a8ac50cb9 0x1412565c5910b15 0x2702566c50906c2 0x17b42c64acf8182)) (q (w 0x2a3654684be95a3 0x26fc55b85a51545 0x2a8e1db87af0a8e 0x240e2a38903137d) (w 0x2aa2569c01f0f55 0x11d425e46898d12 0x19b4331867f074e 0x2b4a56ac4210cde)))) (q (q (q (w 0x197c53184d309ae 0x1d943cd87a70f3a 0x2892531c7a30746 0x2b4e26b858f048a) (w 0xd0428685951235 0x1ebc56987ab14e6 0x298c29e85470a9e 0x1656063832b1546)) (q (w 0x246e4df85811551 0x153c04f8ac30021 0xcac196865f07fa 0xd043d584d714a6) (w 0x246c3d783b715aa 0x1ea43ce859507d6 0x265c3d087b30746 0x174c3d885db0f2e))) (q (q (w 0x175c3d685cd0f6a 0xe4432f45958f46 0x128a48dc4d7157a 0xcac1968a5385ca) (w 0x12e41d1868914c7 0x298c55346898f46 0xedc25e867d129a 0x165423f86890f5e)) (q (w 0x1e5c3d887b50f5a 0x176c2e985cd0bae 0x12e43d089970f46 0x22bc1908abe8b2b) (w 0x9742fe86a10d66 0x23842dd81eb038e 0x19fc4ca88d10ad2 0x143425e8a790d02))))) (q (q (q (q (w 0x18ee31d813884bb 0x1a261b2836b1249 0x1e54350c29d04f5 0x1792539c2390496) (w 0x97453c852b0a52 0x14341db87650f4e 0x194a12ec7af0f56 0x29b447a819506ea)) (q (w 0x1ab21bac3b70a1a 0x14a633588af139e 0x14ae2d282450b15 0x16942f2c2e31449) (w 0x17c2356c9bf0cd7 0x1e5c3da8a890cd6 0x175c3d685cd0bb6 0x19ae3d185d30f62))) (q (q (w 0x2aa41fb8aa5066d 0x151c3d4879d018e 0x1a7c0ca85288ecb 0xe141ba86250d16) (w 0xcdc2868449088e 0x260c1fb87ab04ba 0x1e9c3d4879d018e 0x1e5c2e687b30f36)) (q (w 0x1ec42eb87ad0bb6 0x9763d783b70ba6 0xedc1c283a50d35 0x246c3d783370f56) (w 0x9741be83eb07ee 0x1e740638a890eca 0x1e5c3d983a30f52 0x1ed42e987b10bb6)))) (q (q (q (w 0x1e8c2eb87ad0b9a 0x12cc3a0866b08fe 0x1ed43358a630b2a 0x1e8c2ed85cd0f2e) (w 0x119c333425d8972 0x2c1fe4375886e 0xd0421043a58702 0x16560ea855a8a53)) (q (w 0x14ca333c3dd146d 0x4022cac53b0b2a 0x158a335c0ff12f6 0x92c144453f8a7e) (w 0xa444d681af0d37 0x193c45b830309ee 0x8640ae86af0d4a 0x14343688799116a))) (q (q (w 0x2dc05a818e8d3f 0x109427b8627043a 0x253445b868d0606 0x1afc35b81950c9e) (w 0x56415485bb14ce 0x2d63d787ab0a1a 0x23fa0c7c9eb0f31 0x1e5405586278522)) (q (w 0x52440f81390606 0x193c47b818f0216 0x1c741a084f30d2e 0x126c10784d30f56) (w 0x15dc32f891b0a16 0x1a242a3892509a2 0x176c2eb87970f5a 0x29741d1879d07b6))))))) (q (q (q (q (q (q (w 0x253c288832d0656 0x12bc3a084ab0f42 0x63e12e87a50f46 0x2b2a1edc6670a21) (w 0x29cc27988e109a6 0x253432088ef0d6e 0xd041ba86730cde 0x235c05987ab0a1a)) (q (w 0x119c1af836b0dee 0x13421bac511086e 0x93c1fe43db87b6 0x135c2f485890b16) (w 0x23c05444679236 0x2d2047c0ff0202 0x1a7a05ac6f7088a 0x2b421ddc6d10776))) (q (q (w 0xac1fe80f90d8e 0xc41b88353000a 0xeec05a8353865a 0x147c38e84c70f32) (w 0xcb423387ab0682 0xf6c24d879d0746 0x176c3cb87ad06ea 0x175c3d984af0e82)) (q (w 0x1e840c787af0f46 0x253c2be85110956 0x27ac12e87a514ba 0x1e5c3d6837507b6) (w 0x63c3d785db0bae 0x12bc3d087410f46 0xcb419587b30956 0x9743d2894f0a22)))) (q (q (q (w 0x1e5c35687ac816b 0x29743d185db0bae 0x28fc3d2418f929e 0x286a1b8c0b504ba) (w 0x1eac30d84d711a2 0x11ec19c8341141e 0x253c211842507d6 0x175c3d680b50286)) (q (w 0xdd605987b3088a 0x23dc0c08a570271 0x2cc1ba86730c9e 0x12bc3a083710dee) (w 0x9743d287b30f46 0x63c3d780b50286 0x60425587a08303 0x2d20c0c25d0f4a))) (q (q (w 0x9743d281810992 0x185432d8958816b 0x140c01681c08303 0x10dc2e2418f8a0a) (w 0xdc62a4853284bb 0xcda1bac51b066d 0x140a1ddc459089e 0xd7c54a43db8a32)) (q (w 0x118c19b44678a06 0xafc186461588d6 0x104c1cb88b28cb7 0x199e2a683368cbf) (w 0x1a36196836713b9 0xa3a32ec5f90cb9 0xac42e2469f8492 0x1b4613885ae8d5b))))) (q (q (q (q (w 0x1e523b2c50b1249 0xebc30147a7816e 0xbc41798a248c07 0x16fc27e828c8f5b) (w 0xedc49287ae8f63 0x10ac06347af875e 0x235c26b835f08ce 0x1684356442b8f3a)) (q (w 0x2a2448d8a9c88cf 0x24bc26146ad8f3a 0x22ce4ff84c0915f 0x26ea45ac0b10271) (w 0x24b426148f5819a 0x1684122858c92b3 0xa4447f89fa92f7 0x1e5c16d879905fe))) (q (q (w 0x12fc343864f0bb6 0x11fc24f871d02b6 0x1bdc54e87a3085a 0x116422e854d018e) (w 0x1e943d4879d0776 0x253c52e80b5086e 0x134c47784f291ff 0x27c210858b0cde)) (q (w 0xfac20583fd0682 0xdac35680c70f56 0x167421b83a30a16 0x92c3d346ad8f42) (w 0x31c2c6846b0dee 0x1e5c2388a5907d6 0xd0421b85db15aa 0x1ab421587af0f56)))) (q (q (q (w 0x2d42ce87a50746 0x23fc3d0894f14ba 0x10ae3d186830f46 0xde2329c6530329) (w 0x6c19083ef0cba 0x22c40448421007a 0x296433e896d129a 0x1d200dc3b7097a)) (q (w 0x294c54e403d809e 0x179613485e486f3 0x17143d185db0f2e 0x253c215865d8b3a) (w 0x162a215c0b514ba 0x2a02356c589134e 0x119432e47a78496 0x10ac05a894f0a22))) (q (q (w 0xdec19b40b594ba 0x11960f881e08857 0x144619685a913c1 0x197614882bf1571) (w 0x1eae2a582310aed 0x63a3d7c44114b5 0x159a47fc5c7056e 0x27e4236498393fe)) (q (w 0xdc2236c5470d12 0xdc311437186f6 0x236425f41e983d2 0x269e19684a291b3) (w 0x144a38ecab10e39 0x27424d6c6250d62 0x142c28349bb8722 0x26be1e389ae93a3)))))) (q (q (q (q (q (w 0x151c34489f9066d 0x27ee466868693d7 0x286e4df840d018d 0x2a7450d84d911d5) (w 0x1e741e38a69066e 0x170428d8a9b0f52 0x30446443c78b3a 0x8bc0fd857689b3)) (q (w 0x273628b89cc9437 0x276a51bc24f05a5 0xce42124a3f8722 0x23fe28a88fe94a7) (w 0xdde3ca83770ded 0x1ac247fc4d711fd 0x2a145414a578c4a 0x1e5c1f5847b0b1a))) (q (q (w 0x2cc1bb4a598bb6 0x296421180ab0182 0x23dc2ce85db0f2e 0x12fc33e894d0d0e) (w 0x2ac31385b886ef 0x2a1409c85910f2a 0x12c43d0847b14b2 0x176c3cb84b50e82)) (q (w 0x189e05a879f0f46 0x1e5412585e50515 0x189c21180ab0182 0xddc3d985db0f2e) (w 0x19fc47b894d11a2 0x1e8425f86870cfa 0x253c3d184b50e82 0xdde05a879f0962)))) (q (q (q (w 0x1eb41bd85110945 0x7bc54e853712d2 0x171415e8a250a9e 0x265c220859d0dee) (w 0x1e843d48377086e 0x253c05a879f0962 0x1e8c34187a514ba 0x9341fe80c686ef)) (q (w 0x1714145868913f2 0x1e5437b80ab056e 0xdf45428a0f0272 0x151c3d187a10b3a) (w 0x26fc3d684a28bcb 0x249428585b50b22 0xf2e195832d0796 0x14cc4818aa513b5))) (q (q (w 0xdf41f5847d06e6 0x17943d983cb018e 0x19fc47b867711a2 0x1e7425f86870cfa) (w 0x1e8c25a87410f52 0x1e944a783770a8e 0x2d43cf84b114ba 0x83c322865c818f)) (q (w 0x1bdc2bb85c51176 0x11041e3859d0bca 0x151c0638437132e 0x12d43a084b10f42) (w 0x29744a780b50f3e 0x1e8c34183770f4a 0x55c0a5871c818f 0x12d43a08a5d018e))))) (q (q (q (q (w 0x31e3d280b50f3e 0x158c1bbc9ff0985 0xf1e21f84c286fb 0xf2e0df83490a0d) (w 0x1e8a1edc34307b5 0x31e3d280c7145a 0x108a23ec9ff0ad1 0x164c49e45e587e2)) (q (w 0x197605b827c8c4f 0x31c05a84ad0f3d 0x31e2d585c4816b 0x19de1e18983094d) (w 0x2a62341c4d70b15 0x2640cb468989ae 0x17343e146f78052 0x1f54172871e8e3b))) (q (q (w 0x14da3a0c485090e 0x124c32b479583ba 0x1e7624989fc8f2f 0xb4a3d0c2a90fa5) (w 0x135c29d47a583b6 0x1eb649684a68f53 0x1efa3d9c1df05a5 0xaa432b490380ce)) (q (w 0x172c3e6494f8896 0x265e2438aa09307 0x6824bac3d912e9 0xc024edc2110426) (w 0x98c16949f98292 0x44006876a945b 0x16223b5c0070f92 0x82252cc4150816)))) (q (q (q (w 0x15bc1044a5b8456 0x296252ec1db12ca 0x102c1fe4a6389ae 0x29b60e2820c94cf) (w 0x245e10589170419 0x2612539c22b0415 0xe4c1c049858816 0x2afa53cc53b0a6a)) (q (w 0x1f243b54a5794ae 0x1f0c2ed87b68ed7 0x85c28689e89507 0x16ec47484f693d3) (w 0x2af426b8a509513 0x9142d0858a94a3 0x2a960b9830c9547 0x1daa553c1f30aed))) (q (q (w 0x173c2cd4aa98572 0x96431a86b1047e 0xe9c1c385628c6b 0x1a9434a86650766) (w 0x57c38b4387916e 0x1ac647989dc8767 0x23924eec91909e9 0x140c284850b035e)) (q (w 0x2ae60f882089563 0xf9255fc2251319 0x98c17c4acb871e 0xc0a569c1f315a3) (w 0x25c0cd49419282 0x1624133825095ab 0x65c1064ad78b1e 0xa644a04ad98332))))))))) (q (q (q (q (q (q (q (q (w 0x2b6e0e085089283 0x85443683d30dc1 0x59c3834add842e 0x2b860ae830095bf) (w 0x119629d84650a65 0x2502571c98f111d 0x18141014ae5842e 0x2ba602e86e295cf)) (q (w 0x24aa575c1fb0ab5 0x21fa576c0d701a6 0x14542824aef8b1a 0x30c064877e95e3) (w 0x3262ce8a268187 0x98c29c82cb04a1 0x14e62a685f10722 0x14e418e83bb0d59))) (q (q (w 0x16742c58589013e 0x115c1604af394b2 0x94416d86ad06f2 0x2bcc0d584eb15c6) (w 0x27c29c85b314b2 0x115e2ce858b0b12 0x98427482e30db5 0x115c2e285c11216)) (q (w 0x162c2c4831d013e 0xe4c29d44578b3a 0x16c3a243938a6a 0x1ab229cc7dd0daa) (w 0x19c3664af38852 0x16436e4af580ba 0x20ea57acaf50e9a 0xdf257bc84d0b9a)))) (q (q (q (w 0x1734436437d876e 0x19c3a94af9914e 0x2bf6060842295f7 0x1ffc3a381550dad) (w 0x220c2e6886295ff 0x2c0e2e6884c9603 0x1f0c582c5cd0fa9 0x21a42e68898960f)) (q (w 0x296457985889613 0x2bce24984be94b3 0x1ff2585c54b0a69 0x2c3e4068b0d8b9a) (w 0x754588c1fb0a69 0x98436d890b1627 0x29642e084e90b8a 0x162c2c4831d013e))) (q (q (w 0x2c5657a80b494b3 0x2bae1c98aeb0a69 0x2c5e3fc80670e8d 0x222c00680070c85) (w 0x2c6e11080069633 0x1dba58ec2210db5 0x2c7e3f3800d000e 0x1c0cc8197040d)) (q (w 0x2c7a590c1ad001a 0x6b40cc4b1f8022 0x2c860088b209647 0x1d5c003800d0c6d) (w 0x1dca592c7570022 0x2004003800d0022 0x6e4066828e964f 0x162c49187669653))))) (q (q (q (q (w 0x236646c85b89657 0xb0a596c1ef05a5 0xd32597c2610502 0x135c2844b31959a) (w 0x200c1a087fa9667 0x2cde26b8504966b 0xff259cc8b709e9 0x74c48b4b3b881a)) (q (w 0x155455f4b3d841a 0x2d062a78534967f 0x121c39e4b4383a6 0x112c3834b45890a) (w 0x27642bc4b4790e2 0x2d2e1e188da9693 0x2d2a5a6c05d0fb9 0x121c3904b4b82ca))) (q (q (w 0x151c2ba4b4f8fc6 0x2d4e15d800696a3 0x2d14396849310e5 0x1b8402e883a96ab) (w 0x2d660de820c96af 0x20225adc02911f5 0xcb42544b5d8b1a 0x2d5424444a98656)) (q (w 0x144898b2a8913 0xff25afc00b0026 0x6f41054b618956 0xf5c1ee833696c7) (w 0x2d9e014820a96cb 0x14825b4c1d31615 0x14862e185c506d6 0x2dae0f881f7040d)))) (q (q (q (w 0x1d425b6c3b70981 0x2dc63b18b6f8b9a 0x85c5b9c50d0ac9 0x2dde1188b2496eb) (w 0x130a5bcc58309b5 0x9c44df496192c2 0x2df628a857496f7 0x1d145bfc5db0ea1)) (q (w 0x1d6a5c1c2e31703 0x2e1e3a88b858bae 0x27ec25f4b898a8e 0x2e0416f8b2493f7) (w 0x2e361ef83369717 0x235a466c20f1199 0x2dc25c7c36b06be 0x2e461bd8abd0a9a))) (q (q (w 0x14ec53785db0e89 0xfe43a8863706fe 0x2e4e26b89230e96 0x2af429d81f11649) (w 0x17343b14b9589ae 0x16242d18b70972f 0xd0c5c883371726 0x135c3ab874b0692)) (q (w 0x2e4e1658b809723 0x2e661a6800507f9 0x2e6e1a583fb0c6d 0x248c5cd8ab31731) (w 0x14bc0248b930b1e 0x2ace5c884d70e96 0x165c133854f1649 0xd141d285890b1e)))))) (q (q (q (q (q (w 0x14d45c88757065a 0xe9626b8ab30726 0xc1a68ac1172d 0xe9419b87510702) (w 0x1d5c3a58ab30726 0x2e521d2cb9109ae 0x135c1fb85890b4e 0x2e4e595828a9567)) (q (w 0x2c94292818f0486 0x15242a685970862 0x7741a68ab3066e 0x2e443ab874b0006) (w 0xe9429d8abd03e2 0x199c2cb443189ae 0x1d5c3a58b9b1566 0x199e1d28abd09ae))) (q (q (w 0xcdc5cc854d0b2d 0x82c0f04ab389ae 0x2944362856d048a 0xcc429d8abd03e2) (w 0x14925cac4d71246 0x13fc5598b950a8e 0x10c43338a95069a 0x2e4426b87570e96)) (q (w 0x1e2218c3a5157a 0x173c3b14667841e 0x90c2c585a51567 0x77c3a28b25031e) (w 0x14ec55e81f103ba 0x135c2188361074a 0x7c42d28b249723 0x2e5626b853b157a)))) (q (q (q (w 0x11143c3828b0e85 0x1bdc04980fd0de6 0x165c3b383eb013e 0x18dc3568591172a) (w 0xd8c566874f1722 0xcb41af8345068e 0x1d2c3b083a50862 0x942049c4d70eae)) (q (w 0x7bc4b44347851a 0x162c1218b250a9e 0x2dc426b859d08ae 0x145c19b40938126) (w 0xcac528435f8a92 0x16842d2835f0a4a 0x2c94121858b1246 0x7740eb8abd15b6))) (q (q (w 0x1d5c3a580030092 0xd8e04988d709ae 0x91431b81bd03c1 0xe962c4858b013e) (w 0x69c1d285a516e1 0x135c049850906c6 0x2c940ea8b808127 0x9145c040938126)) (q (w 0x153c59285a50b16 0x2dc426b80930a6a 0xd8e02381268127 0x8221d2cab30e89) (w 0x10fc57144318442 0x1114384474b90ee 0x11044404787887e 0x1c125c8c7870e26))))) (q (q (q (q (w 0xf9a5cac8510896 0x15d25cdc32d0662 0x217a55cc2251572 0x20e25c8cb91172a) (w 0x9525cec7030882 0x2e7e1468289012e 0x8225d0c1d30411 0xf8457a4ba383ba)) (q (w 0x24c3af4ba5879e 0x22d60a288b4974f 0x2d4c00680110d09 0x17025a9c2bb110a) (w 0x13b419a84e908de 0x5a43a94ba9865e 0xcda487c90f0d9a 0x8b43b54bab8b5a))) (q (q (w 0x2eb60128032845b 0x17e25d7c0a50201 0x130a5d8c65900be 0x5844984bb3876e) (w 0x185415e8bae976b 0xdac1b78100975f 0xcc423745238a46 0x1bde18e86f6976f)) (q (w 0x2bb2216c42d1309 0xacc55440d981b2 0x243e4878afe930b 0x26ea554c7871729) (w 0xc7451f49bb8636 0x1b6e00886da947f 0x2cfa2bfc57f0c69 0x139c26e46358352)))) (q (q (q (w 0x147618e851c89bb 0xd7a515c1451455 0x26242cb435f89d6 0x144619a85108b2f) (w 0x14824d6c4e51359 0x5843ce4521931e 0x2bb60d58bae8f3b 0x12a2271c4e314c1)) (q (w 0x14070435386a6 0x1241c040df81be 0x1b6a070c5330a6a 0x6a455f44a9835a) (w 0x253e0b3894e8db7 0x1a62fa860900d1 0x162a304c7e7163d 0xd32530c9230b62))) (q (q (w 0x299646b84d714ca 0x13fe01684ff0389 0x2afe42683b90ddd 0x2bfe36583b90e51) (w 0x14bc02481f103c9 0x2c7e1a084f683cb 0xe0259fc1af0415 0x2edc1f24b95871e)) (q (w 0x2ede131828a975f 0xccc5dcc4eb01c1 0x28925dec4e71777 0x140e14bbf855a) (w 0x13ac2ba425584aa 0xd0444c4bc189d2 0x6ec4c64bc3909a 0x34c126828e978b))))))) (q (q (q (q (q (q (w 0x2f1e0ad872281a7 0x14162828acd0a49 0x2f2644c850d1159 0x1ea5e5c8eb0d59) (w 0x1240f04bcd809e 0x7825e7c5350a66 0x25a455e804903da 0x2f4e310828c97a3)) (q (w 0x156a5eac2710b85 0x2b625ebc5350726 0x2c6c5ecc00d0022 0x19ea110c221035a) (w 0x2c6e003800d0022 0x2cc42844bdb911e 0x2f760e7891e9663 0x2c825efc0950249))) (q (q (w 0xa2a5f0c2d705aa 0x92c5954be381a2 0x222c2c988929657 0x164c58c4be5911e) (w 0x34008867b1276 0x6725f2cbe5000e 0x139c003800d0022 0x2fa612084a897cf)) (q (w 0x17125f5c011032d 0x14342db4bed84e2 0x2c7658e820897df 0x1652184c3090411) (w 0x165618f831b064e 0x2fc616b82d51649 0x2fce4c889010c6d 0xb4c5fac2e117d1)))) (q (q (q (w 0x1a6c014828a97ef 0x2fa41454bf98496 0x82a5fec02917f7 0xb8c5924bff8372) (w 0xd942e34c0184d2 0x12b457a4c0386ce 0x301e04a828a980b 0x30265eb81f70a69)) (q (w 0xa22605c0d50515 0xd040444c0d8376 0x111405b88e48113 0x9a45f348e5853a) (w 0x30461588be6981f 0x1bd2609c2c10b89 0x1c385800d0022 0x1c34246f58e16))) (q (q (w 0x1c2e4428011001a 0x221600880070331 0x30561458269035a 0x20ea60bcbe714c1) (w 0x1c3bb4c198962 0x1dde4208011001a 0x63a60dc1090e59 0x17443854c1d8a2a)) (q (w 0xb6c2ea8608983f 0x2f9c25489671632 0xbb42d98ae30022 0x5c457a4c2185d2) (w 0x30962ce85c29847 0x1b52613cb4d0da9 0x45460d4c2980ba 0x170426785f09837))))) (q (q (q (q (w 0x13b42d489d8899f 0xcf2267c57b099e 0x133c27485bd0a36 0xaec1768305035a) (w 0xc2c26844cf9842 0x16a42f489d91692 0x13ac2a989270b82 0xaec2678555035a)) (q (w 0xc1c268430b9842 0xc2c28d856b103a 0x15542a981ad124e 0x308415d84cf09d6) (w 0x190c2a38c1e860f 0x259c0068011000e 0x15545f384eb0952 0x2d4a185cc210576))) (q (q (w 0x259c58c85d11372 0x2f9c0cd8199099f 0x66661082bb035a 0xb1c48581e1099d) (w 0x308415d8be7056a 0xb6c3f344cf83fe 0xaec0cc8007099e 0xc145a841999842)) (q (w 0x259c58c85d116a6 0x3427482db1216 0xaec5f382b50332 0x128c2f841999842) (w 0xc1c19a833305de 0xc2c0cc801109da 0x2c820cccc210576 0x289411483079782)))) (q (q (q (w 0x66661082bb0332 0x1c12185c1c50415 0x1a4a267c0c10162 0xbb40cc457b8366) (w 0x1e04243877e8333 0x3400880070caa 0x4400387808d27 0x45438b490b801a)) (q (w 0x16c41d410d821a 0x42c39041158ea2 0x1be405987c0944b 0x3400a44cf899e) (w 0x242e43b890a96a7 0x1d1260fc0111631 0x6cc44b4c2180b2 0x1643b04c2b8fa6))) (q (q (w 0x30be1e98578985b 0x30c60078013024d 0x2dd2619c0c104f9 0x27c2354c2170d52) (w 0x16dc48a84f50b22 0x27c646885ff139e 0x2d0261ac1b911f5 0x22f45424b4183aa)) (q (w 0x2ba6574883c917b 0xc0261bc1f3040d 0x85c18048bd917a 0xa640a782fe9873) (w 0x30f65fe828c9877 0x218a61fcc090411 0x19046194c418bb6 0x18be31786b29887)))))) (q (q (q (q (q (w 0x311627684e90b81 0x8664da8219100d 0x1ea4dac00b04a1 0xca42cb4c47846a) (w 0x1dda2cbc31f063a 0x92c2c64c49857a 0x31360d382c49897 0x4e2627c5db109d)) (q (w 0x7dc03d4c519176 0x1643a74c5383fa 0x193c5564c558dbe 0x3166245862498af) (w 0xbf262dc2a91559 0x194a469c5bb11a6 0xef429f4653877a 0x80c01d81908a7f))) (q (q (w 0x123c24586588077 0x122e2248a4e8323 0x2a5a527c48f18b1 0x6bc47d4a97837a) (w 0x3176033874e98b3 0x6cc27a4c5f9072 0x318e0dd88fa98c3 0x26542b385e30981)) (q (w 0x159e326892d0c96 0x170a2f1cb3f09e9 0x11a42e24c658a2a 0xd7e1af857698cf) (w 0x14da634c3e10aed 0x822635c54906f6 0x248c1fe4c6d841e 0x6bc1034c6f8b1e)))) (q (q (q (w 0x168415d85c4840f 0x31ce2a3897898e3 0x1f7a4d1c5911345 0x1a0c42b4c4f989e) (w 0x40405080e28d07 0x9c1b640a181fe 0x9a413780fb01ee 0x22ec164813886db)) (q (w 0x31de2438bb498eb 0x236a63cc1ef05e9 0x12d441c4c7b876e 0x30be2858c2e98fb) (w 0x15dc4c9839b066d 0x320602c86de98ff 0x320e345819509e9 0x26ba642c1b304fd))) (q (q (w 0x135c22b4c878b52 0x65401089e49913 0x1662010c4f509ee 0x94227bc06300be) (w 0x151c2bb49e5813e 0x3236267874e9917 0x1b7a63fc41318fd 0x2cc2647c83900ba)) (q (w 0x7dc29b4c9189ae 0x155c1ba4c9383da 0x2e321bac5770af2 0x1dea1ecc37507b2) (w 0x6ec26f45578462 0x121c4274b8d8416 0x325e1218ac2992b 0xf7c2bc4c9989ae))))) (q (q (q (q (w 0xa4453b45178a2e 0x11fc29e8a9c9937 0x10dc28589fd0aca 0x276a64ec629184a) (w 0x29417b4c9f89ee 0x328e27e80e09943 0x1e72652c05d1099 0x17343fe872d042a)) (q (w 0x22b2653c0b5194a 0x21aa654c89f0b96 0x32b62e68cab8b96 0x1f54657c29b05fd) (w 0xa6c3e74cb1901a 0x193c4fe82ff043e 0x32c2659c4bf0d0e 0x8240ed8ca9195a))) (q (q (w 0x32d625f86870c9e 0x2d4587821513f9 0xc045864cb5996a 0xb4c0ed8ca91962) (w 0x1a1c32782f904c6 0xa6c38f4cb1897e 0x329c4e48cb0996f 0x329e25a8cb5041e)) (q (w 0x32c645685cd10e1 0x12246538cb5887e 0x17342e4886e994f 0x32ee2e988aa9973) (w 0x32fe65c8cbd90e6 0x329c1458cc18496 0x50c0c6813b027a 0xb741838cb2994f)))) (q (q (q (w 0x8fa183c209039e 0x44402b87858f0a 0xa5413f85e50072 0x1ee461980c1150a) (w 0x1dc43fa87470ffa 0x2534343864111ee 0x6bc16383070cfa 0x15e65884bf0416)) (q (w 0x1914261806d0605 0x30cc31f8783125a 0x1ff43e187510536 0x2a142398afc80db) (w 0x30cc31f861f0ce2 0x20343ea87630536 0x21c2036c06d090a 0x1b4088c8ad090a))) (q (q (w 0x15e10581af00ae 0x24f2036c05b0ff1 0x50c02b42958bc2 0x172c44f405782d6) (w 0xc1e456820903b6 0x76c02b843f1951 0x26da02bcca70412 0x1643a145e5842a)) (q (w 0x121433c85e48ee3 0x1dc402c87510e8e 0x1dc602c87628cf3 0x30b233ccc2d0cf2) (w 0x15c05a8679087e 0x15e653816b0286 0x2bf4308808d022d 0x1d4432c8055150a)))))))) (q (q (q (q (q (q (q (w 0x123c24283c1102e 0x12fc26184e1080a 0x234449685bb0b72 0x192432688bb129a) (w 0x2c3414d83030c8a 0x83c09482c70e3a 0x12fc239887280ab 0x25344968a8515fa)) (q (w 0xc0c322864d1176 0x20343ea87630536 0x27f202ac20f00aa 0x202c4568871090a) (w 0x15c65a820f00aa 0x156653816b0286 0x1dfa02bc98b17e5 0x262c10581b90b9a))) (q (q (w 0x26445b78059016a 0x76408f8bf68783 0x224c5ff893b0cf3 0x26de02c80b4927b) (w 0x26441e08763127a 0x24e41028bf68783 0x8945f48b290512 0x129c242886d10ce)) (q (w 0x2c9a49ec2c7097e 0x193c16e81f30602 0x24f6107893d0d0e 0x24f449d88930cf1) (w 0x2dba49ec9911202 0x1dc41e0893d136e 0xf061e0893d016a 0x19ea3b8c5c91011)))) (q (q (q (w 0x26dc4c889010cf2 0xf0421f874b0ec2 0x50c653816b00aa 0xf063c18a3880ab) (w 0x195a33ccb3f1865 0x1734370474b8912 0x15602a893d8dde 0xb0e02a82690585)) (q (w 0x2f9c56c8b5f1115 0xb8460a8627035a 0x82c14081b905a6 0x2b624c5c2911316) (w 0x8240dc81cf035a 0x262c08f811d0416 0x2c6411288a29317 0xb4a51cc69f13e6))) (q (q (w 0xa040dc82051272 0x129c2c984851472 0x234449685b9097e 0x83c18186490c9a) (w 0x50c4c58291058e 0x16e42f084be894f 0x192432688d1125a 0x129c05a82150606)) (q (w 0x129e0c682910286 0xa3a2c9c2e11641 0x44003800d032e 0x1932147cbe9035a) (w 0x89418188a70f5a 0x224c1488593041e 0x224c3b1828f136e 0x6340a1843f094e))))) (q (q (q (q (w 0x129c1708bda894f 0xb8459344a7831a 0x2372253c18d094e 0x10fc59583b917ca) (w 0xa445ed8be70eee 0x10fc1dc884a8b27 0x2c3a3d6c4bf0982 0x1eb4343864f133a)) (q (w 0x12242c989c9016a 0x50c25384b502d6 0xb0c15780ed0522 0x268202ac93d00aa) (w 0x76c4c142c38446 0x7a2253c24505a6 0x4e409680bf0176 0x17243e884a70206))) (q (q (w 0x12fc34388f70c26 0x1c7c3a184930f3a 0xa9c3e387690f76 0x7a612b843f0536) (w 0xa9e25386270fa1 0x1e7447d85cb0e69 0x19e4619820f035e 0x29c421f83c1054e)) (q (w 0x28ec3cb87170e3e 0x10fc16182f903d2 0xb4c0f782f883d3 0x83c2bc88a6854f) (w 0x16ec181850b0ac2 0x22ec1d788d10c8a 0x129e09c89ed0c36 0x129c2c9c10b10e5)))) (q (q (q (w 0x1cf43b1829b0182 0x10fc0f484a78faa 0x1e74107830683d3 0x27245ed4627915a) (w 0x17241de89ac8cf3 0x1b0c49685e70982 0x2294323864d09c6 0x20c4107822b0602)) (q (w 0x7a418344e38f1a 0x50c02a816f02f2 0x23761c688ec860f 0xa5c14984e3060d) (w 0x10f445684930fa6 0x7a439d86270872 0x50c02a816f02f2 0x138e40f8870860f))) (q (q (w 0xc1c17f86451176 0x7a439d87d30ec2 0x1540b781790286 0x23dc40f87fc83d3) (w 0x10fc24984bf0d0e 0x203440587230f72 0x183c08b43078e8e 0x22c2e685f58bea)) (q (w 0x1c640d8805f0c1f 0x30cc13d81390e4a 0x30451d83c10f2e 0x6c621f871d0536) (w 0x1d0c38b829b0f2d 0x21320d8c43f0362 0x6c4253462780ce 0x13da0d8c2c7087e)))))) (q (q (q (q (q (w 0x276c47b8a85020a 0x1e5c25f82930d0e 0x144a253c4930f3a 0x1acc1c585e70b92) (w 0xa4c4ed85fd0c4a 0x130417f8211052e 0x1b0c322867d0602 0x10e427186191176)) (q (w 0x1d8424984a7087a 0x1e34456873b0fa6 0x2d40d88831111a 0x5e40a1830703d2) (w 0x1cb20f4c05502de 0x272458c43078b9a 0x190a289c2a70496 0x76413884df144e))) (q (q (w 0x144c12082d303b6 0xa2c16882088a27 0x15c08181390156 0x172410581bb0a26) (w 0x12fc107868711ee 0x264418384930f3a 0x12244fe40579202 0x24ec0ec8209041e)) (q (w 0x24044c8843f00ae 0x144e0558a6a80af 0x191414582d31176 0x83c111830117d2) (w 0x1d8433d81d90412 0x26444808057111e 0x1e24444862280af 0x4141f583150b1a)))) (q (q (q (w 0x4e4211805f00c6 0xa2c15380ab04e2 0x15dc1d484b68bfb 0x2fa42a581d50a6e) (w 0x92c44588a3113a 0x18dc0ef875a8d67 0xa2c16985fd019a 0x17f64c8841f0d66)) (q (w 0x20b4359c59913b5 0xa2c12587891112 0x17c03180ab0176 0x17f40818b6f0272) (w 0x23dc4a685c90b96 0x84415086870cfa 0x12fc10782170426 0xc1c249879d0f2e))) (q (q (w 0x84621f8057016a 0x108c109c3eb1895 0xa2c15380ab04e2 0x41435945fd8496) (w 0x4e44fe805f00c6 0xa2c15380ab04ae 0x26641bf84b68d67 0x2c2c575471985f2)) (q (w 0x6fc0ea84db0f13 0x24ec066828d17d2 0x9042e888a10e32 0x25342fe88ab0d66) (w 0x12fc343867d11ee 0x20d405a8991083e 0x1cf43c888931122 0x10fc02b84890ec6))))) (q (q (q (q (w 0x92c65e40578422 0x4e4055828b0bfb 0x122425f868711ee 0x8443b180570206) (w 0x17244544057887e 0x50c02b8cb08423 0x2d72359c16f02f2 0x9c421185c907d6)) (q (w 0x203414582a70156 0x1dc61258770905b 0x1dc414585131059 0x19f44a6868711ee) (w 0x1c8c249843f097e 0x1acc3a3880b101a 0x5bc0bc814303d2 0x122425f41e980aa))) (q (q (w 0x144e586843f1936 0x10fc289874b1019 0x138c3e945138522 0xe3401b85f28d67) (w 0x4e409680bf0176 0x84412582a70206 0x24b426086b3055e 0x10f421c88bb0bf6)) (q (w 0x1e5c32286470c9a 0x1cec3b082ff0926 0x22343c6880b115a 0x7a414885131062) (w 0x50c02a817902de 0x184433440379602 0x15604683f5022e 0x45e1888315084d)))) (q (q (q (w 0x2d20f4c5670601 0x6bc10082118416 0x22c3c24201841e 0x164370438d8326) (w 0x2d40ed870a8a27 0x18462e585cd0a26 0x7ac2af838b036d 0x18420dbc5e70982)) (q (w 0x157e16982dd05c2 0x2d22f3c98f0951 0xb842f346118a26 0x91443746478abe) (w 0x157c2e685c90c8e 0x253452983ac8abf 0x157a323c3010c8a 0x2dbc097803702f2))) (q (q (w 0x2544542412f82d6 0x304303455f8182 0xb8417f876b0c8a 0x2a1401c860e8c0f) (w 0x25346198117003a 0x191406088bb0f06 0x181c17f876b0326 0x4a40a182c705c2)) (q (w 0x4bc14882bd16de 0x282200ec16b006e 0xb843c9412f88e2 0x7600e819385ba) (w 0x1842303c05b1099 0x17344c8877f1202 0x183e0bc811f056e 0x1ace15b898f17e9))))))) (q (q (q (q (q (q (w 0xb84066800d1645 0x1acc169828b05ba 0xadc4c8898f0c1e 0x5ac5b7801d006e) (w 0x154429b401d8326 0x1ace11182088c1f 0x2d23a5c09b0249 0x29b443485ff190a)) (q (w 0x30454287a90c36 0x172c2e687c310d6 0x94c00182390286 0x13ec604855884a7) (w 0xeb41d0807918ca 0x3cc30a83c906a2 0x99c2e285c308d6 0xfc25b8253034e))) (q (q (w 0x1d2c001800f008e 0x40c20f82d10136 0x263c09d801d031a 0xc403c40f3806e) (w 0x14dc1bd83a9066e 0x167c2e585cd10d6 0x1712129c98f0b1a 0x3c1298a670b02)) (q (w 0x32e420f812518de 0x4c04e825285a3 0x107c25b8cb905a2 0xbe40fc81fb03e6) (w 0x21ac0ea801084a7 0x263c09285cb0b9a 0x19c05a42d1808a 0x26ca27dc1db0743)))) (q (q (q (w 0xb4412945598682 0x25ec04e8a6684a7 0x107c13885c51972 0x63401b80f304a6) (w 0x2372079c13b003a 0x4b40f3825b038e 0xbe4095830105fe 0x20d408185a1038f)) (q (w 0x171439e87911122 0x10dc21e84391976 0x1224439863b097e 0x191430c85fb0182) (w 0x1f5454288bb0cfa 0x85c45342538206 0x7cc10483d9016a 0x94a12dc2f90602))) (q (q (w 0x7401b814301e6 0x94e51d8a8481e7 0x1f52168c1030e3a 0x3cc14882d104a6) (w 0xbe2079c1030286 0x2dc2168c53703f6 0xc02079c13b01e6 0x172c2e68865036e)) (q (w 0x10f421c85c50b22 0x19f408b84bf086e 0x22ec361866d0c8a 0x30454286190c36) (w 0x10dc54641b78912 0x16844bd85c507d6 0x6840f382f88b03 0x5c14b82930b32))))) (q (q (q (q (w 0x41c082877f1382 0x21943be88170e32 0x172c2e6886b0e5a 0x16041538239049e) (w 0x12240608137083e 0xb4a00bccb9036e 0x5a0d0c1db15a2 0xdc00e80f30286)) (q (w 0x16142c38a58836f 0x6de0db871c83cf 0xa9c38e8239159d 0x50c0db8291057a) (w 0x6de079801d006e 0x83c10a89bd0169 0x1304343864f0602 0x1b8441d886b0772))) (q (q (w 0xa5e0a1818d096a 0x1d422c2c6150b89 0x172c2e6829702de 0x1cb20dbc1b7003a) (w 0x6dc14bcb450926 0x7cc5be41b7803a 0x164c2af449383f6 0x10f421c81c68b27)) (q (w 0x191433e8581097e 0x186445d88ab0bf6 0x42c40f85d30c76 0x1cf43c88891106a) (w 0x13ec16946c38182 0x1b0e361887289f7 0xcec21e83b51441 0xed624486c28677)))) (q (q (q (w 0xaf415382390b25 0x1cf40a183b50522 0x7407981b70faa 0x329405a40f3806e) (w 0x8243da459383b6 0x164c1808215041e 0x175c34388a10c9e 0x122443986ef0982)) (q (w 0x1d8c25a816f157e 0x740a181b701e6 0xa2c077846681e7 0x6de15b824b054e) (w 0xa2c16880ab0b01 0x21bc02280470496 0x4ec244812510d6 0x172c15b89910286))) (q (q (w 0x21ba168c5c90b9a 0x17342e482d1036e 0xffc21e81c685a3 0x96c24484c1097e) (w 0x3c2fd86450cfa 0x24ec30c88bb04e2 0x33416781390b8a 0x50c14580ab01de)) (q (w 0x20d415b8991131e 0x40c39e87911122 0xb4409d8763031a 0x183a0e3c2d10bfa) (w 0x6dc65e425b83aa 0x7407982d1038e 0xaf42c0401d806e 0x2c0400e8b0e806f)))))) (q (q (q (q (q (w 0x3ce0ed8a5a803b 0x6de21f8a0b103d 0x1b2a0e3c8a50e6e 0x1bb2167c81f00b2) (w 0xb463d684bf087e 0xf1e39d8aff078d 0x164e365805b0e51 0x21ca2fec6070ddd)) (q (w 0x22b439e87d5036e 0x18440ed8308836f 0xc262e585cd10d6 0x16043c946078306) (w 0x21cc06085d31156 0xb5c24486070faa 0x2dc415f814302f6 0xc240db460782e2))) (q (q (w 0x181c5b881430912 0x6de0b8818302f6 0x6da184c2710019 0x190a303c01d1982) (w 0x256c184893b0b92 0xb5c07780cd0d82 0x263c303828b0512 0x740db82b31322)) (q (w 0x12fc08188e28c0f 0x1dfc435843f149a 0x32fc2e585cd10e2 0x330414580ab0912) (w 0x1b0e0858a0c8c23 0x1cf44568873087e 0x2ac06684890c22 0x50c3038cc10516)))) (q (q (q (w 0x6dc159899102f6 0x740b88bf1003a 0x4c40c6401d9602 0x5e425241b7803a) (w 0x12920dbc01d036e 0x6de00e81b702d6 0x740db817b0949 0xa6405b89c0803b)) (q (w 0x6de2e6870682f7 0x104c303c36b08dd 0x21ca308c5c50b86 0x1c6665688a10bae) (w 0x1c764368c6510d1 0x1be23a5c9030e85 0x1bf23b8c9ab0f42 0x1bca3c2c9ab1396))) (q (q (w 0x1e3620f84cf016e 0x1c1c3d0c5cd0e29 0x20b60ea8b0a8f5b 0x1b5a444c08d0be9) (w 0x174375488d93a6 0x238e033876291bb 0x3444248ed909a 0xaf42e24885835a)) (q (w 0x174443749038b56 0x1674356495190d6 0x262e48184a89307 0x219c17182df0951) (w 0x262e622898a933b 0xb7c4c580f50bcd 0x1d7a2f3c01d05c6 0xb8c5c5475f8ba6))))) (q (q (q (w 0x207c2438a0a9343 0x26b644282d29357 0x4924e5cbe712cd 0x22724e9c011001a) (w 0x274a44ec5d30bae 0x31144818a0b896a 0xc6c2154a0d85c6 0x28344d6442b8a66)) (q (w 0x2836622890305c6 0x174c4044a39886e 0x294e2e987d09477 0x1d74535c21713f9) (w 0xb945064a71890e 0x26b2506c01d0bce 0x274c1694a0b9416 0xb7c1718a0a951b))) (q (q (w 0xb9450680f5131e 0x722f3c01d0bce 0x22744a84a0d85ca 0x2afe1718be892a3) (w 0x190a568c2b7131e 0xb8c0064ad98ba6 0xb8c16f890a95ff 0x2c8e2e68860961b)) (q (w 0x2d162588b29909e 0x15341bd82cb0a6d 0x217442c86290c2a 0x205442a85d30bae) (w 0x5aec4b1109e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125356406571143),(6,125356406571147),(8,125356406571155),(10,657604719695413264),(11,1544941849576720060109935414614885297511835786732703580191),(13,1271296301560332348942882221340195510901293090),(14,9298167922281287983191),(15,1349335297463611990350640413746811213680492578),(16,487303293079916755378264737578398718771210),(27,41377150457383478131254385018067484694),(29,747805852612901954708832616486),(30,6494033124652764766344),(42,282277532887434866873424109578),(43,12656157501750327268865161969362723937695439264721511513595936),(52,193138595101796551330933850118),(54,927847080649809937),(68,3813882065134531181969828853543102339344777250),(71,534854176828936409132123234440),(73,1094503917570736158),(80,35893496777464856511355680779783962758),(90,1425454),(97,716156463526002778),(99,1139547609419415733),(100,9335174031210079281335),(103,1085497266327126161),(105,1094475325906346131),(108,824246153117778006),(111,963870386419859607),(112,1062978719843991756),(120,55919313131750608245760140),(121,1085496715363344529),(134,711654509138894875),(136,1135043453593067613),(138,113260301598737),(139,188022327369750),(151,230284353616495751679690620950),(153,14832279698),(189,3210026233041166532633),(192,454634856505781752285016908601761049657410),(199,1044962122311057582),(200,123315045737123898500644930),(201,138551015743612),(202,194621209395299),(203,873790146729820294),(204,139104932995265),(205,873796743799586950),(206,124804368777350),(208,623992811276126011666770133146),(209,873793445264703622),(210,873797843311214726),(214,13087703212),(216,343035700252497227649200442039896765751328),(219,10201571352),(224,100067236438150),(225,126455515504774),(226,126456052375686),(227,337599987989777729290160972541189662441503),(230,13282196226605859799080),(240,837765199746654346),(241,1053937981860438154),(242,130305752514731),(243,9187573052623585460403),(244,37783101264010968750751776),(256,401447),(259,96768768688167),(264,11812519982),(265,1099011912292032595),(268,8855301942176215605295),(272,1026926829993599151),(278,7121262966551994310710),(287,11289920815357093109778),(296,837769598330101906),(297,26296534905579584641818650),(298,73148498426727470214791335),(301,1058458625931436205),(302,136905573728345),(327,8412557571359268765846),(330,37783396393906147640672288),(331,1134992876393734237),(339,76169411027718040785748122),(353,102816082665617),(359,5801155427461321985286155127750687),(360,871584748658430950584980529184),(387,10470006812),(388,134705476632715),(389,1035927981665935494),(401,1585388571379564624),(413,3579060206902842753046),(414,76473561164708137047490754),(419,56221839824645732097507474),(422,963883583378350214),(423,1035941177416278150),(424,69520909405732027682537606),(425,22199143316502619494680201824810320239071193145489),(431,596758131924678838390158278832),(433,914332989542064274),(438,6678473543791827665040),(440,1085496717980852429),(442,616566985757421333402327842989),(443,1661881594719895584),(444,626472924476854022259514900667),(446,34156139369260888915304480),(448,113263389532298),(449,128656552321162),(451,13245271208861257801798),(454,282270278373146871828672757766),(457,129207784546474),(464,11677589535),(466,138550948642846),(473,5829873742162616893457),(474,188591534372158210462638600407788138709099328817070111),(477,9187505488733838868674),(480,170978420654112),(482,2028478670243140771177216585777168),(483,7140022261010309280721860789796892),(485,1044962121035997319),(492,616566985757421325704538464401),(493,1121523315976560841),(500,1080987070167130256),(506,12470512453668838203410),(510,117661972979858),(525,101167352160422),(533,71335294353922738880110792),(534,14564352151),(536,106114617548970),(541,122408203798455938494070850),(552,8412692696941886718105),(555,9335174031210683580598),(557,64080595611984007657504902),(559,9187573055923462873301),(560,8412728726838417309849),(562,8670987639222433071242),(563,1121529912375042229),(566,76473708761182573084483798),(574,1589832797848731696),(580,138553498763357),(581,12987052816778052313120),(585,136905372786861),(586,2515266406971510306941989988876316),(594,138553499295900),(595,11419096710951787217634185689855802423732439605277),(596,125356406628524),(615,963870386016215063),(618,102266796662930),(620,86441553801713007995387935),(621,16242229475),(622,1090000867430719627),(623,15705358563),(625,708176660299664045347721961501),(635,14942159963120948469778),(637,8670811985640677826591),(639,128106460790951),(642,1117024664487215270),(647,1121529911972389045),(648,9335174029561080512725),(649,79170877382687),(651,1085494517279621265),(654,8523350641186648252554),(655,136355549880550),(656,1121530463741853880),(657,74961998034774437586477204),(658,136355549880520),(660,12618036865563303231567),(661,1139544311555645621),(668,927843788424085562),(671,13577366650333038387277),(673,29319661219450040407744537),(674,100949475365906288218857546),(683,8892294512816187121750),(684,108202661326189092844003375),(685,1135039063399170220),(687,26296202859679909463449626),(691,97020909219052508233990176),(701,31435871654542306642878486),(703,1819518576525467666),(704,41377150457384385858636764117683404822),(706,75264635309051514633781401),(713,927827294809219100),(714,1135039063264878779),(715,138555110088899),(716,14942159955973048975366),(717,13724936101522781667380),(727,1135041812513849524),(728,1135043461982617780),(753,13208661486524703760482),(754,96718529974000387191210001),(755,75263897344703626013253719),(761,2028448957264014187361744988487686),(762,1825580289944514897476308764278790),(763,14647165183078376472610),(764,15089733908562725388294),(765,3416349),(766,1135020365459718175),(767,3449143),(768,3023169),(769,1932159145617358880),(770,3547439),(771,8597191663976556691608),(772,102266662387770),(773,3514649),(774,3547417),(775,1058458625931321514),(776,75264635291046463315312792),(777,3547421),(778,9187505488733100589209),(779,1121528814205984976),(783,3514655),(784,1612380482799722594),(785,2028404384168011861222355525255174),(786,14942313105852063088706),(787,1135020364116910111),(788,1139547611231617208),(789,3350827),(791,3055923),(792,3383599),(793,9150548936445525671993),(794,9335169526511208620205),(795,711649014735487006),(796,1400672816600907808),(797,29319845686869884500394006),(800,3547447),(801,1089951383434608754),(803,4219253765789812504959487639289878),(807,3547457),(808,1080944184179867760),(809,18943791114693778954520362599643152450),(810,702641815480746012),(811,3579082729848245256224),(812,15052993570294320398402),(813,1121502421899804825),(814,11437373169657520111641),(815,1026942225639678146),(817,3481935),(818,3514703),(819,936828446482432049),(821,8154433759264942268552),(822,3449175),(824,3514711),(827,34156139337730741036646417),(828,136351522873464),(829,1116972981198831736),(833,73753441172575774621614166),(834,1053922586415644778),(836,614091710584585833374241325254),(838,76171514204266814009647305),(839,2941281),(840,1139544312227045589),(841,8412724202895677030493),(845,1094477526137757862),(846,4464634531777360429081),(847,842273746773524627),(848,11437526291494759243798),(849,16645005533),(852,299615645646426766220542205984),(853,138550948094010),(854,1099011914909532372),(856,5111783787408652626005325860470984),(857,96218878656657),(858,3579060201952221806617),(860,837771247530205330),(861,101167352135815),(864,1121530462130938039),(865,240188176272918665578061996054),(866,130304208896135),(867,116560246309013),(871,126455515504777),(872,138554908754132),(877,9150670557827942441133),(890,98967590469656),(891,116009685147786),(896,106115020226720),(901,128654941454442),(908,2064618),(909,1085489020191482032),(910,9187577528179021889626),(915,1062978719844114637),(927,8633918497494601515146),(928,6899901992032109551670),(933,927841589400092719),(943,133051510906910),(946,1139543212648169577),(947,1135043461982617785),(949,100067639132214),(951,837749804301860922),(952,1116992773347090489),(953,864771402066083904),(954,238048629882912),(955,113261778665550),(957,117659825176662),(959,80273610948698),(960,1008886590141939808),(961,3383607),(962,1116998270905163831),(963,1008889887535603799),(964,1135036313881649322),(965,1896081970556502072),(966,6715326495140123959319),(967,1950089428668399638),(969,138550546104444),(970,1062978718233125003),(971,37782510927659966457446429),(974,4612122915974116933661),(976,138548666392600),(978,1058448728716075162),(979,8966153550553824026798),(980,1094503917571096746),(981,1085496716772614289),(982,16912678936),(983,12618009843415447429145),(984,75264229494205337832972438),(985,1058448728715903115),(990,1040432131183337622),(1038,9335079445721964413122),(1039,86441553801710807428620317),(1045,626472622171585122908373622984),(1046,1085496717980688557),(1090,125356406571179),(1092,1825622382324587710372599866408966),(1094,927847086018789423),(1102,16242262107),(1111,1445708812606111776),(1112,12322934001327489499206),(1113,1661881594988331040),(1114,10551785325185745502233),(1115,3383655),(1116,2941249),(1117,3383583),(1118,26296534901072136723750938),(1119,1445673074652561430),(1120,9150621011627119288416),(1121,157784281055264),(1122,2398292919958622126102),(1123,9150666047626010296409),(1124,10551947470165694996502),(1125,708176662734954054389416337430),(1126,1950155949793017888),(1127,2941215),(1128,3449209),(1129,4464580488581832179760),(1130,3088753),(1131,1094503917638443206),(1132,36574286124867380446691360),(1133,299615645461932312132019552281),(1134,1089950282311917615),(1135,12986944725439260139551),(1136,13872496542763753201752),(1137,1134993975838105647),(1138,4464580488031405129753),(1139,1026940026280878283),(1140,3088743),(1141,133605831188693),(1142,1135020366399242287),(1143,3481959),(1144,15839617219),(1145,131957033582792),(1146,1040432681274515591),(1147,3547423),(1148,281390219126316311108330459184358956596295704282497058),(1149,129205167055014),(1150,11142297321521979711530),(1151,616567590700050082070653157529),(1152,828762948495417479),(1153,1139547609419391129),(1154,11806425149669892284448),(1155,1080949679992873053),(1156,828762948696744083),(1157,123157383315552),(1158,1523819),(1159,1008911880251637793),(1160,106393368057717874364260432),(1161,8965991420966902775942),(1162,11437526296992653131814),(1163,1053944579131490442),(1164,3023207),(1165,73450951463264434129584322),(1166,36574175493949131160223792),(1167,132502896615594),(1168,132506923163821),(1169,133605831123122),(1170,1139543212648366288),(1171,9187505493132019597506),(1172,1139547611231568050),(1173,963850593868234838),(1174,3514721),(1175,2892097),(1176,3579082725450198679584),(1177,16912957498),(1178,2064579),(1179,1008892636516057146),(1180,707150362641645626),(1181,1134987379708313724),(1182,16912613392),(1183,2629943),(1184,19647073926779507122053142),(1185,2810167),(1186,1292563883072208918),(1187,16980418780),(1188,2810143),(1189,26599578080260235488083990),(1190,3383639),(1191,544988887400325145),(1192,1982698),(1193,9150593984536427307062),(1194,2892119),(1195,9150593972441799458873),(1196,1932097572362125344),(1197,9187573042176412975271),(1198,133606032556210),(1199,16309330098),(1200,3579064711051689197600),(1201,842260551895662682),(1202,1062978718233223343),(1203,1139547611231699122),(1204,1094504467595583658),(1205,127005875372207),(1206,3383631),(1207,29319698112943136233275424),(1208,9298280537558256320614),(1209,1139547611231748312),(1210,1139543210634641553),(1211,2941271),(1212,1917114),(1213,1121529911972421813),(1214,1022417731398590602),(1215,127005875364010),(1216,15503745190),(1217,9335174031210079502548),(1218,869296444452053046),(1219,1008892084880662555),(1220,16309330130),(1221,9335174016363518066841),(1222,9150670557827942875312),(1223,16711983288),(1224,842274297670213779),(1225,132505715417264),(1226,3481969),(1227,3579078226248617820189),(1228,15772237997),(1229,138554573168849),(1230,139100771737690),(1231,1035927975893524519),(1232,139100771565598),(1233,1693488165703065656),(1234,13872496542762679066649),(1235,1008927826257715356),(1236,96768768417927),(1237,240187873930778806523334483997),(1238,8412557569709867106458),(1239,8892357580805304344770),(1240,13872496542762075086873),(1241,13208332681418425950255),(1242,837769598330101899),(1243,11677196305),(1244,1139543212648317098),(1245,1026942225639629000),(1246,129205167063215),(1247,1139544862318485724),(1248,2398328961401299927062),(1249,139102985822317),(1250,139104060407989),(1251,11745468586),(1252,1433773),(1253,9335174031206992199852),(1254,1085494518957596873),(1255,3449191),(1256,127006881923177),(1257,8412526040113086693531),(1258,74962293209726508034818248),(1259,864793395117564060),(1260,8892357587952331268290),(1261,122105197422654854925770786),(1262,1661885444017373222),(1263,13872496542762007986201),(1264,75264635363109006095352008),(1265,8486326530506415587462),(1266,950361788171845811),(1267,175933739245600),(1268,299615645461891771489036132384),(1269,76473450479740094625972418),(1270,29319698112917294823981078),(1271,9298280542513307254996),(1272,8539496118570289373311757392994342),(1273,1094477526070509718),(1274,1094477526070542490),(1275,106115221528736),(1276,1441187618107940893),(1277,29319845722916825139118112),(1278,3579082729848245190688),(1279,3023201),(1280,596758433233301074223644999712),(1281,819750799357165599),(1282,16107044923),(1283,16107044971),(1284,26599578134303431016529942),(1285,68916409512352477024190620),(1286,8264983606673420787799),(1287,10551929440923711389721),(1288,1094498968359362743),(1289,12507189738243388162054),(1290,127007620407462),(1291,1099011915513651410),(1292,139104597278893),(1293,132505111371949),(1294,1121528813870252208),(1295,1544788004408262688),(1296,29319698144468883111936022),(1297,10551803340134145040406),(1298,6862891406993494630427),(1299,1099011914909311159),(1300,74960485190089013101527190),(1301,10551947485558790660121),(1302,102816485294234),(1303,1094475876803010707),(1304,8597223194669492920498),(1305,716157013416132753),(1306,1544765462205054998),(1307,1094477525197996179),(1308,626472923148467747278160076889),(1309,133053792608320),(1310,2398328948755641090070),(1311,1026942225236975816),(1312,1396214294534086678),(1313,26599578134303431016529945),(1314,106691061284777037918363670),(1315,240188176272918695816242397215),(1316,13577312604388730871887),(1317,26599578080272879938953242),(1318,8966176068551893532811),(1319,122408351372412926619615298),(1320,76171292834334579537576138),(1321,133053121519670),(1322,12987052816778924392473),(1323,511805285337479959051515661745160391819330),(1324,9187577560622870315190),(1325,132502896590993),(1326,8892389104352958570671),(1327,188570606698528),(1328,9298276039463032750258),(1329,1094503917571219669),(1330,73450914556265487358607560),(1331,119311374639250),(1332,9187577559523492823249),(1333,34155733486843122430631968),(1334,1035927981598785670),(1335,73450914385104509913620614),(1336,39880044734452727081720918407599341597),(1337,132502896558225),(1338,238048629948448),(1339,194068164837408),(1340,1058470171071824010),(1341,1950088878576943126),(1342,109413756493959),(1343,13577312604388260962352),(1344,1035929081647349934),(1345,12483739702),(1346,10551929453568162258970),(1347,2515308503280075497729613917339700),(1348,36573843430029008950460454),(1349,13208413754460270772294),(1350,564557181837829991106438480028),(1351,950360688727310483),(1352,8523413676186859257991),(1353,1121529913046130869),(1354,70126220951341723301773506),(1355,1040455772629491847),(1356,74962256293719262832951494),(1357,1121530463808970968),(1358,1139547611231781084),(1359,34155991687204313848217632),(1360,3579082729848245190685),(1361,1121529913046163637),(1362,869295894964723857),(1363,132506990543021),(1364,1008923974476701785),(1365,9335079443521531822237),(1366,1441205211435040793),(1367,8966203116541158547657),(1368,571996609764109550677930729494),(1369,138549068783646),(1370,132506990485703),(1371,132506990485680),(1372,132506721837229),(1373,623996742166823858302160109778),(1374,1094504467595583690),(1375,1139536062601158835),(1376,1139544311555875029),(1377,1139544311555596466),(1378,454634856302932895936409607748017654521874),(1379,846853145309220565352855535686),(1380,1094503917638443079),(1381,8265082710607321956496),(1382,127008761258150),(1383,26296534905579585849786399),(1384,9335174000420867956889),(1385,1135012671227568284),(1386,873796744135131270),(1387,8966135548799832473746),(1388,1089951383434608731),(1389,8523413684433464967302),(1390,7711671317415843995695),(1391,684600475714592801),(1392,1441187618107924497),(1393,15369437304),(1394,279794095952418218034696757270),(1395,1950085030084952102),(1396,1008919575893114927),(1397,1135039063265132714),(1398,616555801939071663091001532552),(1399,9003020029747459407968),(1400,1121528813870399654),(1401,12987070831177165439005),(1402,113260302041135),(1403,16913121358),(1404,16913399920),(1405,1008893184392683567),(1406,12617969311018801094687),(1407,1139536062601134219),(1408,16913268832),(1409,138552290271310),(1410,138550679658550),(1411,16912924726),(1412,16913317990),(1413,1085496717980573866),(1414,139103254831200),(1415,16913006656),(1416,129207784284330),(1417,129207784399021),(1418,113261375897744),(1419,927847086958313519),(1420,1089970077414080626),(1421,1117018063994454136),(1422,564559297937638673671823638674),(1423,13208337187767973437478),(1424,1026919682899566764),(1425,138552827142230),(1426,98967590518814),(1427,105565197271104),(1428,16913186902),(1429,76171477315281164759933111),(1430,102816283992218),(1431,1116998273120755879),(1432,8523413693231168536710),(1433,1094503917571063974),(1434,8486466149785069477952),(1435,1094503917638443174),(1436,1860043827621675046),(1437,121510397894802),(1438,837765749569536138),(1439,11812593703),(1440,1139539913509134509),(1441,1139539913509036205),(1442,16913129558),(1443,1116976276981891161),(1444,72846340947976033335263408),(1445,36574175471427282584936465),(1446,927843781712404497),(1447,8264979100320718872634),(1448,1139543212648366256),(1449,68915413320599808318160912),(1450,138548934877277),(1451,113259362074671),(1452,127005338452103),(1453,1058448728514551943),(1454,626472923148467750578238464086),(1456,123709286932626),(1457,127005405601927),(1458,8412728724089973784721),(1459,96768768532615),(1460,1085496717980590253),(1461,130303873360038),(1462,12987016787981905813536),(1464,16912728094),(1465,13577348635934797389872),(1466,111225640025577860217970735),(1467,8892141388778314014750),(1468,134705611301043),(1469,1139543212648267957),(1470,1121528814205984944),(1471,10603683870),(1472,12483543070),(1473,139099832041502),(1474,128653464395806),(1475,15704768542),(1476,1139543212781977630),(1477,139099764932638),(1478,1053967119656812719),(1479,1094503917571219657),(1480,1117015867252736089),(1481,76171477315281164491440278),(1482,114912791191690),(1483,138549069045790),(1484,7896161342680993431751),(1485,1080981022584717456),(1486,7896134288640320413774),(1487,8929061902373466046630),(1488,129204428857517),(1489,129204428857483),(1490,1085491219281461295),(1491,1058472916629209118),(1492,1121522216330772632),(1493,75264672202539662455619765),(1494,109961297395849),(1495,554662729721712285920464666768),(1496,16617053857906804222925970538349346822),(1497,12987016787981637378080),(1498,3579082725450198679581),(1499,101167352160406),(1500,1058471821681737932),(1501,129207986045134),(1502,15772459214),(1503,7121276478999942758446),(1504,16175112368),(1505,9298194954321929101383),(1506,614091105974070521880817033383),(1507,7084252339176946802713),(1508,9298276032309361516649),(1509,1099011914909589718),(1510,7674638263316085186705),(1511,8707921672960638042284),(1512,73450951463264431780536494),(1513,108205650081569638412247138),(1514,136904768422069),(1515,9298240006267967209642),(1516,8412589094907057373318),(1517,136351522848888),(1518,132503701938349),(1519,711654513434615946),(1520,1026926830463353007),(1521,968375087236792473),(1523,15235186860),(1524,1026923531660058796),(1525,68915929865476964399267974),(1526,136903694680245),(1527,13872496542763753201720),(1528,106115422732318),(1532,1094477526137757831),(1533,8412557571909225906326),(1534,68915671629080378624761991),(1535,100617126535303),(1536,1139513522478366750),(1537,136903225057464),(1538,123705662505007),(1539,828762948696760467),(1540,9298240006267967250602),(1541,968375087236792467),(1542,1040432681274720431),(1543,15235227820),(1544,1121521114201645228),(1545,75264635255001721230229656),(1547,9298276039459945726124),(1548,14429143118),(1549,85765866643483),(1550,9187564043226314096814),(1551,1089996466230231154),(1552,837756396002205713),(1553,7600927841617372643375),(1554,1139547611231748280),(1555,927843787483856943),(1556,837748700830187567),(1557,9150620988537844391975),(1559,1085481321462112361),(1560,107214867251355),(1561,11437373169657520111647),(1562,1058448729051619463),(1563,96218878656678),(1564,1441214007527989280),(1565,1441187618577702937),(1566,68915671629080378624622727),(1567,9298240006267967234218),(1568,15033172027),(1569,15975272211790069809183),(1570,16711983320),(1571,594274090083935937877033230476),(1572,9187406391946964574286),(1573,1099011913835569335),(1574,1116998273120706712),(1575,14362820694),(1576,1860004240370647062),(1577,1067467472507240593),(1578,963857191340261423),(1579,1950111969327906841),(1580,129205167054887),(1581,1441218407722131481),(1582,963857187447889967),(1583,963883580558852143),(1584,13208337187768711438383),(1585,1058472918575931567),(1586,1121530463808970936),(1587,1121530462734844057),(1588,1085497267669303441),(1589,1085496716705767594),(1590,11745443889),(1591,1094498968627724434),(1592,1121529912375124149),(1593,139104396091578),(1594,15237276345301798739990),(1595,3579078221850571309085),(1596,864793395117514908),(1597,299615645461932311582263738393),(1598,117658415185998),(1599,72846193342493847952310448),(1600,963849490866233375),(1601,122114716163302961300955174),(1603,626472924550663518751311913154),(1604,9335174031210683621558),(1605,1139543212648169648),(1606,7896026205551489368087),(1607,963883579619328047),(1608,73450914551752541345202310),(1609,129206173704365),(1610,963823652813062173),(1611,1139544311555612853),(1612,9335147005214604058805),(1613,194076217974816),(1614,61149619872303442622764128263282753568),(1615,2028404388097315963414624241704978),(1616,76169411023210041702555797),(1617,71335294376443485393354919),(1621,15704498266),(1622,1917053),(1623,1441218405574565920),(1624,16913465464),(1627,6715317470896962609180),(1628,1982589),(1631,2064626),(1632,138551015956659)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084754,get4 s2084754 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084754 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x262a300c6010ac9 0x2d145ae80f505c6 0x179c59440f58bce 0x2ce433e4b458962) (w 0x142c42b84bf0366 0x309464484d3086e 0x217442c89670c52 0x1f0405a85d30bae)) (q (w 0x2d76258884f090e 0x2d7415e82e30ef5 0x21440a182e50e56 0x240c57f4b5d8962) (w 0xa2c35d80ef1256 0x2d145ae82b71322 0x12c42f3885501ea 0x1ff414d8ace81eb))) (q (q (w 0x50c3a888710f86 0x9ec23b86388bcf 0x30421f829b0abe 0xd2453787a88c73) (w 0x30ac26b85090756 0x186c2ff827f035e 0x20cc44f873b09c6 0x174c2eb86391152)) (q (w 0x12a2537c2390182 0x1f3c1e98c8b0462 0x1f443e682451872 0x1a1c32785d30bae) (w 0x254c38f8487097e 0x1f462588a6f0f92 0x1ee4537c43f1355 0x1f44567c80b0e46)))) (q (q (q (w 0x83c617875c8fa3 0x234418189050b76 0x12fc343867f0c9e 0x1c5c21f829b090e) (w 0x1f443a387430ec2 0x50c2f38a0d031a 0x7407a84b5016a 0x151c44f45e78472)) (q (w 0x151c3734a0d914a 0x219c55f46e98dd2 0x2d761bf8536968b 0x22a25afcbe70a69) (w 0x13ac55f48a98ba6 0x2d7e1658b5e957f 0x2d1444e82e3157e 0x9061258241003a))) (q (q (w 0x179a44eca3b0ff9 0x10fc33b42418482 0x14f443886e110da 0x19de1e98a008bcf) (w 0x1cdc3e78487038d 0xeac0028ada838f 0x12c426b8abd18de 0x71e0e3875c9477)) (q (w 0x2a142dc82590719 0x192402f88bb11a2 0x2d1614d89050c8a 0x2dbe32782010605) (w 0x10942dd833913a1 0x21a45b786730d7e 0xf0461981af0366 0x1ff4060843f0536))))) (q (q (q (q (w 0x27463a888710f86 0x2f6c27a84d30a55 0x142c11888971856 0x28344928c8b1476) (w 0xebc44f8c39038e 0x18ec2eb89cf0c8a 0x121c085861b1176 0x1cec45480c109c6)) (q (w 0x2d425a87d30ec2 0x253408b8b4489c7 0x2414322863900c6 0x18e6060829b087e) (w 0x18e439a8547038d 0x10fc4d585d30bae 0x151c61c87ce9153 0x175c34387cd0c9e))) (q (q (w 0x22a438f8487097e 0x18e439b48a9887e 0xa6c4d586770ba6 0x279c6454639887e) (w 0x193c61c81c707a6 0x12fc2eb86870f9a 0x22a431c871f090e 0x71a31cc43f096a)) (q (w 0x24142dd820f185e 0x19fc32788d10606 0xa6c24384bf0d0e 0x10fc31c87430e2e) (w 0x2d425a82c709c6 0x71c5678746838f 0x50c172818d13a2 0x7407a84b5016a)))) (q (q (q (w 0xebc4b044e38482 0xabc14746398c8e 0x2bfa076c0ed0c8f 0x1aec3bf88a985be) (w 0xb8c07688671322 0x2d72076c01d10ce 0xb8c14749e783be 0x9040764a0d855e)) (q (w 0xb7c58d40ed89c6 0xa2a447c2e3111e 0x121c36146478c8e 0x1b0c2eb87348d87) (w 0x2d165c28acf887e 0x1cdc1bf82170c71 0x18e62a386c30caa 0x151c31c8a710e2d))) (q (q (w 0x2ac06680c5168a 0x12d427582e30c8e 0x195231cc43f016a 0x1cc432380cd018a) (w 0x29c62eb870a8e63 0x2ac14582af05c6 0x289c4454acf959e 0x174c32384e709da)) (q (w 0xb8c39886c30156 0x268421f8acf13ce 0x12d40a1888f0c72 0x1cc617186468c73) (w 0x1c8c21f86c30156 0x18e440087471016 0x90427180ed05ca 0x7407a84b50286)))))) (q (q (q (q (q (w 0x9062eb887a81db 0x3b600e80ed1619 0x111c22483bd0be5 0x12fc260805f0172) (w 0x193445d892d0272 0x42c24389050c8a 0x112612284a8888f 0x138e17184b110aa)) (q (w 0x216c2f586a90d05 0x18e6258853d0a8e 0x111c32280bd18a1 0x2dea05ec10b120a) (w 0x155c195832d0946 0x216c1e98c8b13aa 0x138c31c8a3b017a 0x174c42e85d710b2))) (q (q (w 0x18cc62a81790e56 0x214c40981430f82 0x217c3fd877910aa 0x2144427874f1646) (w 0x12d405a80f501da 0x3b462a40f58962 0x111e25884b5016a 0x4b4180804d0ccd)) (q (w 0x22ec1d785fb0c8a 0x3ac09c863b0c32 0x42c24381430156 0x1d3c42781790e56) (w 0x92c39884b1096a 0x3d422385d310ba 0x21443fd884f1646 0x13625880ed10aa)))) (q (q (q (w 0x3ae42285d11091 0x1744076c88b183d 0x4b6033877681eb 0x111e5f388850a69) (w 0x138e10b83b712c1 0x17ee20f804d096d 0x186618f854d0c29 0x212231cc4eb0891)) (q (w 0x1a0e41d86678ba6 0x2372354c05d0dc1 0x174c451485d8ba6 0x1a0c42e86a890f7) (w 0xb8c31c86a9816a 0x20ec2eb88448c73 0x223e43384a890bb 0x223a46ecbe708ad))) (q (q (w 0x175c402488f94e2 0x23744474a3b8ffa 0x2d7c4a8488f85be 0x18e416f82e3111e) (w 0x223e27588848c73 0x1aa246ec3af1915 0x18e416f82e31396 0x17ec0b7801d009a)) (q (w 0xb4424383c68c73 0xee445785e485a3 0x21c43e186e1087e 0x1bb414d86d2878f) (w 0xb4449785e48d53 0x1efc425883b0dba 0xbfc10a86a8959f 0xb44343864f0602))))) (q (q (q (q (w 0x223405a8acf078e 0x5ac0b78ae9016a 0x107c0268143096e 0x2dda31cc639016a) (w 0x142c1d7857900ce 0x234449685bb0986 0xa6c17f86490c9a 0x85c53f46a9887e)) (q (w 0x29fe0cb8288911b 0x30f2591c007001a 0x2d1615b898f019a 0x17ec09e8ad10515) (w 0x17ee31c801d056e 0x179c180892f05a1 0x8662a380b50432 0x86429a84e717f5))) (q (q (w 0x92c17182cb12a2 0x128c4a342198516 0x22722f3c333066a 0x2ba414582190496) (w 0x4f40b785e7141a 0x1340a184b702d6 0x18e405a801d083e 0x1744342413d8bf6)) (q (w 0x27fc5b642198c86 0x11f45b645fb911a 0x2c0c60c447d876e 0x22760b58af48c73) (w 0x2dc24ffc16f18b9 0x42c4364a0d80ce 0x24bc4824ae98e6e 0x283431c4b5d96da)))) (q (q (q (w 0x26b25afcc5f141b 0xd3c21a49ad8952 0x2f962598af496df 0x5bc5af4bf39652) (w 0x2d409e804d17e6 0x4f40268c8e96bf 0x1345f28bf3816a 0x219424a4be5816a)) (q (w 0x18a41718c4897eb 0x24b434984c097ef 0xedc10b83010c9a 0x2a364428a8c8d27) (w 0x179c48182e31316 0x5bc0bc8c5f08ba 0x1244246865897f7 0xb8c16f87768cb3))) (q (q (w 0x205c2eb8824982b 0x130446e875a983f 0x1d744968b770bae 0x121c17f8b5d0c9a) (w 0x1d843a887170536 0xb7c58b80670e86 0x2fec60a8afb016a 0x2d7c5f2817902de)) (q (w 0x4f40268143016a 0x20e44ff8bf291bb 0x4f609e80b5009a 0x1cc24ffc4b31419) (w 0x174c42487318496 0x5e42f380d11832 0x179c0688730941b 0x2d7e5f4864695f7))))))) (q (q (q (q (q (q (w 0xe843a88afb0ebd 0x2d402689ff141a 0x5e446e813d0966 0x176c36a404d97ca) (w 0x2d428980b500b2 0x1345c0804d027b 0x173c43948dd896a 0x283649989ff8bb6)) (q (w 0x2bee269850b18c1 0x115c4e785c10fd2 0x10dc4bc859d1912 0x207c4d587ef0c36) (w 0x1edc3f087210ba6 0x2b74645886c96ef 0x1914180820f042e 0x30451188bb12f2))) (q (q (w 0x2ddc2ed87c30e5a 0x176c3f14b77816a 0x2ddc5f9c86317cb 0x2e045bbcc4f141a) (w 0x50c25a88dd02f2 0x4dc57a4bfb809a 0x30ae2e687e0982b 0x134c616c8b70ab1)) (q (w 0x322422b864510d2 0x20ec396886f15c2 0x8542ed85d512f2 0x30f62ed86e0985f) (w 0x31da617c0b5185e 0x1b4c38f83b9042a 0x5ac61787bf0f86 0x283461380b5096e)))) (q (q (q (w 0x13405a8c4f17f6 0x2d45fd8c271882 0x19c3a24c27809a 0x2132624c7dd185f) (w 0x19c5594c518b9e 0x210a559cc4918a2 0x115c14885c315f6 0x212417f859d1912)) (q (w 0x17544e78645108a 0x288c30d88bb0bb2 0x211606080670e52 0x211457dcb831715) (w 0x2acc624874b108b 0x5bc0bc80b50286 0x1346278bfb184e 0x2ace02c86d48e97))) (q (q (w 0x176c3f885e50da9 0xf1c16886870c9e 0x2bd40b58bf3159e 0x265c3e142d18286) (w 0x254c0b582150e3e 0xb443e287430da6 0x313c05a88dd182a 0x1c82168c74b009a)) (q (w 0x27442ed87f114de 0x313c5418bf3016a 0x10fc14d8656878f 0x1d0c3a884870bcb) (w 0xf1c38b87610ea6 0x19c3ee43c7989e 0x5e40b783c691bb 0x1340a1874b05a2))))) (q (q (q (q (w 0x1f5c2ed87fc85a3 0xb4602682d1078f 0x2d3436a84b51841 0x1d2e02680b50daa) (w 0x7bc30a8c6b0a41 0xc7c3d8824305ea 0x3bc23186ad0516 0x1fbc314859d184a)) (q (w 0x1f8435585d312f2 0x2d2077c2b7131e 0x3bc46e46ab985e 0x1d2c0bc816f0e8a) (w 0x3be168804d016a 0x2d43a5c5db0a25 0x142c01047b181de 0x16746128c9d0e3a))) (q (q (w 0x80c0e585d510de 0x2ac05d828d035e 0x18c445b89951446 0xc04322864b1176) (w 0x25e2010c8170efa 0x85c56e886d1916 0x1c7605a81cb841e 0x1cb438e805f0041)) (q (w 0x27fc010c5db016a 0x313c0a187b102f2 0x3bc16882b7009a 0x2dfa38ec137096e) (w 0x176c5ab47b1896a 0x2d4077871d0f62 0x1ec40b78afa8f63 0x2fcc077871d13fe)))) (q (q (q (w 0xea42bb40ef809a 0x1c762a38abd17a2 0x2f4a3d8cab30169 0x28043f4850b0522) (w 0xf4c38e8547124a 0x1a2c61c81950fda 0x19f432788b709ee 0x2ec48689790d0e)) (q (w 0x1b0c25f87ef0156 0x5e43908b4f0ba6 0x10fc2e687f30f62 0x1fc43b687d90fc2) (w 0x13462780b50286 0x265a168c0ef05a2 0xd54563471d887e 0x17c2fc86690cb2))) (q (q (w 0x288c46f80bf0176 0x193445d894d125a 0xc0424685d50c8a 0x1df440b843f1542) (w 0x176c438872d10ca 0x19642ed81ca8cb3 0xb444ff874b02f2 0x13462780b50286)) (q (w 0xb460268bf301de 0x19a639b8c8b0e69 0x138627284e10b69 0xb4609b82d1096d) (w 0xb4402684b51701 0x1b7410a899689cb 0x5ac0b787291076 0x1ec6425874d087e)))))) (q (q (q (q (q (w 0x1ec43a2816f1851 0x227644e80b4921b 0x1bb4365871d0dc1 0x21c463b873a8e3b) (w 0x193c570872c92a7 0x254c48886870bb6 0x22740c6871d0772 0xb44272890d0f62)) (q (w 0x13405a8c4f01de 0x295c1d787648e3b 0x138c24584c30eba 0x124424688d1125a) (w 0x1d8c2ea86490c9a 0x173c18089fd0eb6 0x1d243aa85d9087e 0x5e40b787170ec2))) (q (q (w 0x24343d881430e3a 0x313c07782d109ca 0x12da0bcc04d016a 0x5e410a8c3d02de) (w 0x313c05a84e5121a 0x2fcc16880ef009a 0x3be02683c7009a 0x30620bcc4a91395)) (q (w 0x122e03382d18bb6 0x12c402680b511ba 0x12cc0268b8101de 0x14542e3404d81de) (w 0x213c06087c281df 0xb942e686ee891b 0x139605a80590dc2 0x1ba448182e3088d)))) (q (q (q (w 0x17342eb86ef0dce 0x22ec21b86451872 0x1b4c36582cf1356 0x2d44db86e10dca) (w 0x2d464084e502ae 0x1bb453786ca859f 0x144c50180590dbe 0x13940ab80b5059e)) (q (w 0x18a45338c4a859f 0x1bac37785138b3a 0xadc4c885d30b9a 0x1cc437746e78dc2) (w 0x2ac2e985cd0dd6 0x1b9c376843f0d86 0x1b7c37086e50d96 0x13941678157136e))) (q (q (w 0x185413485c6859f 0x152c2a4831f0f26 0x22841e98c1d0ae6 0x224c45389711132) (w 0xc7c18c850289cb 0x13d43ba86968dbf 0x22ca373c68b032a 0x1b9c312853f077a)) (q (w 0x14fe21c843d042e 0x55c482893f1865 0x142c29f89fc8dd3 0x172c37482910b8e) (w 0x6cc0ab82170b92 0x24007877e8a7f 0x18940408385066e 0x1df4432886709ee))))) (q (q (q (q (w 0x310c34b4081902e 0x6544ed84f50526 0x167c040868b0dce 0x21940ab8cb90b92) (w 0x10e421e81b30efa 0x2a144448afc8103 0x1a1c33e88f7129a 0x146c04044f7897e)) (q (w 0x21b42e385c50a16 0xa441e08c328103 0x6cc29f85cb0102 0x20640b886502ae) (w 0xf240288551188d 0xf6c2cf83370856 0xf062ca84d714b2 0x219c2ae8cb91956))) (q (q (w 0x2f9a215c86910e6 0x28742e38231057a 0x21b41e98c1d0a2a 0x13dc04088690856) (w 0x1f0c05a806300be 0xb1c094877d102e 0x111a29fc87302ae 0x15462a38c8b0462)) (q (w 0x13dc21b82e50a7d 0x55c05a806300be 0x205c3be8129058e 0x55c3ba453f8f86) (w 0x142c2b446eb842e 0x12ee21b84bb0b8e 0x2fd42e480551179 0x237c201833f0712)))) (q (q (q (w 0x1abc25d8afd084a 0xa4437586730d0e 0x205c0ab82170dd2 0x67c01d40558366) (w 0x1b9c32281cd0c62 0x27020cfc6990602 0x67c4ed82930476 0x644527862b0bf2)) (q (w 0x6460d985c90b96 0x6440cfc2e510e5 0x16cc163843d0323 0x1f0c40b877d10ca) (w 0x22c53d8672839b 0x22e52584250bea 0x734045833f0321 0x55c031805f00aa))) (q (q (w 0x219409485b3058e 0x1f0c0d988170efa 0x154172842a80ab 0xb745f3408b816a) (w 0x307450e82310323 0x21a4045886d07a6 0x2d4246853f00aa 0x130432984f480ab)) (q (w 0x55c37586870d2e 0xb94448408b8366 0x8ee1728834839b 0x10e42e3850b0115) (w 0x1a1c25f8437087a 0x174c0e6823b0dd6 0x1ba414885cd0bae 0x1f52045c1570366)))))))) (q (q (q (q (q (q (q (w 0x22c0e6c5cd05ca 0x1bac35784ba8117 0xa4423884771412 0x85c0ab81b30dd2) (w 0x732045c08b0e82 0x2f32045c08b0182 0xdc3c9423b8462 0x229c65f83d30476)) (q (w 0xde0ab85cd05ca 0x8ec2e285a10f25 0x229c65f829107a6 0x10dc2ff82e51866) (w 0x11c45428a090c36 0x6cc01b848508ee 0x1604529403782ae 0xcfe16f87d48527))) (q (q (w 0x1dac15e8293090a 0xdc3e783d30476 0xcfa01bc08b02ae 0xf4c11d876b0b9a) (w 0x22c01b80c10f9e 0x32fc1e088a0806f 0x4ba045c8931132 0xa4e523823b88ee)) (q (w 0x17342eb82e50115 0x22e2ae80b5006e 0x17342eb82e509c9 0x15404580b5006e) (w 0x1561388c64806f 0xb94430408b857a 0xdc19fc84f0b9a 0xf060ab88bc806f)))) (q (q (q (w 0x5c439442b842e 0xc043258995193a 0x282a00bc1570522 0xe34169825703de) (w 0x19143c1827b0472 0x55c2be8017120a 0x30402f8063058e 0x205c081821710ce)) (q (w 0x262c51c4017816a 0x2674505438d886e 0x5c65f82e305be 0x5e05a88670856) (w 0x21cc25384370101 0x1df4432815716aa 0x2a32040c72d102e 0x4dc171899d05be))) (q (q (w 0x23fc435442b90ce 0x129c2e58869086e 0x10ac4398cbf0102 0x205c396801710da) (w 0x55c05a88650efa 0xb8c1c68a46802f 0x207c542873d08ee 0x2060ab88c30b9a)) (q (w 0x2021dac1570769 0x291a215c0b5042e 0x8e41da8a39025e 0x17fc619827f0522) (w 0x55c542861b0b9a 0x19a439e412f8182 0x2ba41e985cd0bae 0x204107812f0216))))) (q (q (q (q (w 0x173439e40818856 0x2f9c15e8c650b56 0xf4c60e861718a6 0xf040858ae90e66) (w 0x10ac04082010366 0x5e05a804d002e 0x1f3c1e982df0aa1 0x1f34171838d14d6)) (q (w 0x121c2e685d70faa 0x5c3e487c30e3e 0xb3c01b8157016a 0x240c3bd4017809a) (w 0x153416f8446806f 0x216417180370c2a 0x213c40a88550bae 0x5c42785cd10c2))) (q (q (w 0x13dc14a819e802f 0x205c438843f0536 0x4a416381570efa 0x173417288ac806f) (w 0x17c01b8293087e 0x3040ab80b500c6 0x291411d84be806f 0xdc0e687c280bf)) (q (w 0xf4c6454037802e 0xde01b833e80c7 0x2d44e887d1038d 0x22b2040c157026e) (w 0x274404081b10b9a 0x2060ab8137016a 0x216464582df0aad 0xf4c2e685d710c2)))) (q (q (q (w 0x18cc39580bd10b6 0x1de442787c110be 0xdc040881310a6 0xb3c0ab80b5002e) (w 0x31ba00bc137096e 0xde1258bf9033a 0xb74040c2e117cd 0x32fc4c8824b18de)) (q (w 0xb4a05ec2e5056e 0x2ac462412f95a2 0x55c125828b033f 0x1ec1d7863a8363) (w 0x6c4145820f0156 0xfc65f81b18496 0x55c09b8103024a 0x71e5aa82b71322))) (q (q (w 0x137c13884fd0b85 0x31bc01b8a4d054e 0x71c65f824b0d36 0x5c05e82b71322) (w 0x274a0e3c04d059e 0x279c2a686151206 0x494007898f05c6 0x4dc4a882b71322)) (q (w 0x4be0ef812e839b 0x2d1415b89910efe 0x4bc321423b85c6 0xb8c5a2823b0ba6) (w 0xadc4c881cd12a2 0x264405e81c70a26 0x298205ec017056e 0x32fc16e824b0102)))))) (q (q (q (q (q (w 0x14092408185ca 0xb7c4e9412f8006 0x6c60ab81b0838f 0x19320e6cb55197e) (w 0x7cc17f807b0c06 0x8ee1488b2b17ce 0x2644092803f0361 0x8ea0d8c103026e)) (q (w 0x29dc260423b807e 0xcc41c183ad075e 0x312c26b85010ece 0x31434f809d0386) (w 0xabc595823b024a 0x2d5465f81b10522 0x6c609b812f02ae 0x4dc0e3c2e3038d))) (q (q (w 0x2f404081b10bce 0x6c602682cf002e 0x264433d80571255 0x3dc20b86c680af) (w 0x33435d823b81fe 0x85c5734293805e 0xf4c2608ae90d0e 0x14040e683ad075e)) (q (w 0x137c0e480410092 0x31bc52682d3035e 0x26445aa824b0d36 0x4dc0ab829300ae) (w 0x33041534057997e 0x20405a8057055e 0x1341678017017a 0xb7c44240578362)))) (q (q (q (w 0x736171824b05a6 0xcfe01b8ad90efd 0x279c0ef8abf05a5 0xa4c19f81cd12a2) (w 0x73604085e71322 0xb8c149c4a91519 0x179c0e682af067f 0x2f404081b100ae)) (q (w 0x5c1678137009a 0x2d4a00bc137096e 0x26b202bc0070022 0x12a2040c2df05c6) (w 0x9c11d40bd84ce 0x6c606686bb051a 0x73655b8acb0aed 0x8ee0018005024d))) (q (q (w 0xb3e008800d024d 0x1ec1d4899912f1 0x1ea027c04f03e6 0x176c433438d83e6) (w 0x31443ee43b58fce 0x97612e89fc8783 0x18540188bab0b89 0x176c3b7441795da)) (q (w 0x173449d442b8efe 0x4f402782f68873 0x296221ec017009a 0x23cc4bc8cbf09ae) (w 0x2c0f08c6a88ef 0xc741fe84df066e 0x319465f858d0d5a 0x170c235846308ee))))) (q (q (q (q (w 0xaf413182710b8a 0x4f402783b5087a 0x5c1e08017009a 0x24007842a887b) (w 0x175432144778026 0x340038967094f 0x18245f380110952 0x10f41da82f305e2)) (q (w 0x146c2e3443d802e 0x4d225dc615066e 0x19c21e44e59942 0xcc080443d816a) (w 0x140604d890889ef 0xf3419b859f197d 0x18542e2838d079b 0x25e21c6c2b7131e))) (q (q (w 0x16121c6c38d0c1e 0x263c62383c9079a 0xc402a8350879b 0xf341e98077059e) (w 0x11401f813d071a 0x8ec280812706c6 0x5c09b804d1862 0x11621e82b7131e)) (q (w 0xadc4c7841705ed 0x2a0413184a880ab 0x13941cd8c470c2e 0x13c02a83c900a2) (w 0x1340228477027a 0x10f415b898f002e 0x13e0538134808b 0xf0202ac0a501ed)))) (q (q (q (w 0x2c8a022c017008a 0xadc4c780a78952 0xadc4c782f10022 0x5c02282f308ee) (w 0x66c53f4045887a 0x2d4033804481ef 0x1140ab8b76808b 0x21143df423b802e)) (q (w 0x19c0ab81370fba 0x313c05a8a0d0476 0x18a11dc045002e 0x29ac4fe87ed041e) (w 0x174c3f78629086e 0x55c3f08b4f12f2 0x55c05a813d0042 0x8ec50684b7056e))) (q (q (w 0x5c6278137008a 0x1162ed88708043 0x2ec4b083bf1761 0x17c2408483017e) (w 0x1db40ab80b513fa 0x10fc3f087e50fb2 0x2fe0ab805e80c7 0x25e423f8b7b0aa1)) (q (w 0x18c3f683d313fa 0x55c05a80590daa 0x327a031c43f0fce 0x15dc2aa860904ae) (w 0x8543f686d507a6 0x2ec031820f042e 0x1f843f8843f017e 0x28343b687d90fca))))))) (q (q (q (q (q (q (w 0x2b244344063816a 0x16d447084210a16 0xefc5fa84050806 0x25344688961077a) (w 0xc044fe86450c92 0x176443585d510de 0x205c21f85dd02ae 0x111c05285228177)) (q (w 0x19dc1188bd10522 0x151c645892510de 0x21b41e989790baa 0x1d2c32c81290176) (w 0x219c21f8157016a 0x1142ed80b50396 0x313c0268a0d00c6 0x4dc25b80170042))) (q (q (w 0x21345fb8848802f 0xd3a010c5cd0ba6 0x18e1c084350006 0x2f9c195854f06f1) (w 0x322422b89e10a22 0x228c44d89030b3a 0xa4a052cc45114e 0x2fe17180bb85be)) (q (w 0x2134420813705ca 0x4f62588c190b9a 0x4f20e5c24b0c8d 0x4f600b80b500ce) (w 0x8ee157824317c5 0x4f424584b111b9 0x220a00bc0b5002e 0x4f643185cd161a)))) (q (q (q (w 0x5e00b8bf3002e 0x20ec167c4b50ea1 0xde60b081e886c7 0x2d5439e816113f5) (w 0x5840b486ca871b 0xefe1a08a8a877b 0x6721e0c4d309f1 0x26ea1e4c4df037e)) (q (w 0x12cc5b843cd88d6 0xaf42d085c4880b 0x33e2a480ce882f 0x10f64b6894d0111) (w 0x1adc25e85e10b71 0xcdc1ff843d0cfa 0x142c2bc83af07be 0x122e1a081b31512))) (q (q (w 0x226a272c1b3163d 0x11e41d34501940e 0x19c42bc8421075e 0x18f431f850b0cc6) (w 0x6cc1a089151512 0x139443445138536 0x14fe10b8af88a47 0x384491854b0891)) (q (w 0x1e5a224c33709ae 0x145c224455782c2 0x3ea224c0cf1782 0x185425d85c5083a) (w 0x5c5b8441d856e 0x135c0038b308977 0x1394148886912b6 0x1a9432788b705fa))))) (q (q (q (q (w 0x219c25a85690d5e 0x15765f38a788a2f 0x142c2e08309110a 0xc2643384b50a2e) (w 0x30c47381df0095 0x18540288141188e 0x5a4370830908c6 0x46c17082dd03d2)) (q (w 0x219c1db83790e5a 0x17342ca83630f86 0x32fc57c80b5195a 0x14616e87928097) (w 0x584180892f16d9 0x21340c98b550e7a 0x2ca425a8af90096 0x24c2025c0b50a7e))) (q (q (w 0x30e2bb8161075e 0x7cc0fd8b550e5a 0x342ae41e985c2 0x219c184c4b5110a) (w 0x171421b879c88c7 0xb7415e82710e5a 0x173465681e908c6 0x2d54061873c88c7)) (q (w 0x145e17081f303f6 0x9722aec05d0ddd 0xbe40b082bd04e2 0x145c0c98b550e7a) (w 0x3c4519425d88c6 0xe042e2812301e3 0x7e41ec89990b3e 0x2f040678615096a)))) (q (q (q (w 0x118e15e8bec87b3 0x33c30a83d90612 0x173465688190dc2 0x118c17c45819782) (w 0x33c1ec861500a2 0x20dc37785d71142 0x2f0465f858110e6 0x12c12e820f042a)) (q (w 0x32dc39d404b816a 0x1f0c14d887084bb 0x1efc14d884a87b3 0x1dac14d8bda8b03) (w 0x1cb41db83788b97 0xe321bcc5cd06c6 0x1f54456829b087e 0x22322f0c37910c2))) (q (q (w 0x23444ca85b90bbe 0x10fc17e86490c96 0xd8c427887107b2 0xb2c53045df8b9a) (w 0x22845e484d717ae 0x175c14d843f11a6 0x21843ea8873115a 0x178417082dd0bbe)) (q (w 0xb2e29f8af9197e 0x1e7439682dd0611 0x219c43881e9087e 0x177e2e68cad109e) (w 0xa6c21f80510719 0x21843ea8517115a 0x122c43440518bbe 0x1b8422480cf087e)))))) (q (q (q (q (q (w 0x1df440b887107b2 0x165c1b187c3109e 0x32fc2e685c9195a 0xe361078bc1042a) (w 0x7c169811b0911 0xcdc49184d30a5a 0x15d42bc83af07be 0x144c54482390a16)) (q (w 0x33c44c8bc30366 0x32fc2eb88a10892 0x22b4377829b087e 0x20d4439884d106e) (w 0x21843ea87911122 0x83c10a8bc1071a 0x2d402582cb00a2 0x12ec25a804d002e))) (q (q (w 0x179c149404b9266 0x5843494051896a 0xd8c436872d0597 0x58421b8a6a871b) (w 0x8642387290042 0x58439c898b1395 0x179c2ee80a50d26 0x19f2052c5d30bae)) (q (w 0x12f42698733185a 0x1ce41db84571912 0x27f40b087370e6a 0x175c01080a5086e) (w 0x18642f840218ba6 0x1ce4052859d08ae 0x11fc24387290e6a 0x179c2eb85d30042)))) (q (q (q (w 0x1efc165871e8043 0xb2c39540a58f9e 0x294010883910b6 0xb8c02885e7071a) (w 0x138a010c2e505be 0x1cb44388161087e 0x2961b1884f10da 0x212c0b0843f13f9)) (q (w 0x24bc25e42cb8e52 0x9741db843f05fa 0x22921c6c7370e76 0x193421f892d16da) (w 0xe340b0830113fa 0x270c44642cb8596 0x192c46889950b72 0x97421f82fd0c92))) (q (q (w 0x241c243873b0e52 0x2d7212ec2cb08fe 0x1cac3198161090e 0x29412e883910b6) (w 0xb9416f80510042 0x12d45c5402185c6 0x204003896280a3 0x862052c2e305be)) (q (w 0x34003801112ce 0x8661848be70952 0x2e2c2f382e305be 0x2bd2165c2e505c6) (w 0x1d343b081610d52 0xe363a787430e2e 0x1cb42eb83090e69 0x112621f8b1a87bf))))) (q (q (q (q (w 0x584052848713fa 0xb8c17282df07be 0xb2c1c685e70ef6 0x5c05a802100a2) (w 0x8617182e505be 0x10dc4c589cb10f5 0x134c2ac889480a3 0x228c45b84571912)) (q (w 0x12fc2e985010cfa 0x1cdc0b087cf00a2 0x2292028c90710da 0x211c48380510bca) (w 0x216c39b84b502c2 0x14610b875d0f9e 0x83c5e0821915f5 0xf4c6458b848597))) (q (q (w 0xe361c686cd059e 0x3400380110ca9 0xbfa1efc20f1782 0x12fc343864f0b96) (w 0xf7c0b084870892 0xe345e082e3014a 0xb7c172820f042a 0x8402882cb0ef6)) (q (w 0x2d416f82e505c6 0x265464e4021802e 0xc042e9864b0fde 0x156448c856880a3) (w 0x309426987e90a16 0x174c3f784571912 0x2963f087b712f2 0xb2e17982f10c11)))) (q (q (q (w 0x584052829116b9 0xb2c3908b4f04ba 0x1f843ee87ed076e 0x1c845a780c2814b) (w 0x30e17981f303f6 0x9763908b4f1541 0x86448182f1086e 0x8663f080c30fce)) (q (w 0x17c4191c3af0645 0x16e42a389250b22 0x142c468892d12f2 0xbf446986490c9a) (w 0x8643f8829b087e 0x29625a87b7014a 0x142c260868f09c9 0x15d43f48161075e))) (q (q (w 0x124c3908b4f0aee 0x240c30482f303f6 0x8663ed87e70c2a 0x1c845a781610cad) (w 0xa6c21f82cb071b 0x1b544ba82190fe2 0x83c10b82150fda 0x12d43ee87e1014a)) (q (w 0x8462787450f6e 0x860258017016a 0x101417184b31715 0x842598745002e) (w 0xb340a04021802e 0x12ec065804b8516 0x296010804d056e 0x1e4c0a0c5cd10cd))))))))) (q (q (q (q (q (q (q (q (w 0x32c17082dd16be 0x21340b08b6c8433 0x24b457c83790e7a 0x12c14882fd0c9a) (w 0x7a2025cb55096a 0xbe20f4c5170b9a 0x12c0f48b5f0356 0x2e4a025c0cb0432)) (q (w 0x32fc12589f309fa 0x2d7c0fd8575131a 0x83c065853f1782 0x2d40528b710096) (w 0x12e010804d002e 0x268406585e7051d 0x12c16f82e505c6 0x142025c021002e))) (q (q (w 0x30c39087ed02c2 0x1f9c25482b705e6 0x98c61587f30fc2 0x1d1406582b70516) (w 0x14601080170096 0x1b54052c9750839 0x83c10b82150fda 0x32c3ed87e700a2)) (q (w 0x843a28c2b0fe6 0x12c0268017016a 0x1f84165825c80a3 0x151c6518b508187) (w 0xa340d889790386 0x1f84165838d0522 0x8543f686d512ea 0x10fc061820f042e)))) (q (q (q (w 0x30ac3f980510fe2 0x313c3a284b50196 0x13400b80b50096 0x92c3af404b8042) (w 0x1d4420282e30c8e 0x12cc06887450eae 0x8601080170096 0x12e010801716fd)) (q (w 0x3400380110ca1 0x30e0b0872880a3 0x10820d8c9ff0041 0x1a944a6843d0806) (w 0xedc286801b0ad2 0x1b8200dc341087e 0x16cc5718819014a 0x7e409a40a5856e))) (q (q (w 0x15342c241e985ee 0x2a7210cc98f0bd6 0x8643148537079a 0xbf410182910392) (w 0x156434b864f0c0a 0x322426988690366 0x2064433886f08ae 0x17544bc83630f86)) (q (w 0x97616380b50bb6 0x11ac4dd89990951 0x21bc10c8629153a 0x17544bc82631032) (w 0xadc145898f0bb6 0x866163825d0196 0x2f3a12ec5230f85 0x29d2166c53503de))))) (q (q (q (q (w 0xa44396869702c2 0x18542e2849d04ba 0x167454e850b066e 0x2d4455b8b7d019e) (w 0x21b4370886f0a8e 0x25e41b1881910ce 0x83c16385db0baa 0x21b212ec215042e)) (q (w 0x97406585db014a 0x8641078217042a 0x29605a82c7189e 0x8662c489e50b15) (w 0x263212ec49d05e9 0x21bc2a382cd09ae 0x17544bc886710da 0xb1c10782170bb6))) (q (q (w 0x6c402580a5016a 0xbde02680170042 0x1f0c17e88b90ab1 0x26fa17cc36307b2) (w 0xa2c07d85830266 0xc22099c0cb145e 0x4cc157898d03e6 0x134c26b886905f2)) (q (w 0x219c2a3846d059a 0x162c17884a88267 0x5840fd85eb0e5a 0x21a426b84e3059a) (w 0x10fc099886d0036 0x205c433887110de 0x17544bc83630efa 0x29417b85d90bb6)))) (q (q (q (w 0x2d462781b10096 0x84163804d002e 0x6c2598b7e8037 0x310400bc021002e) (w 0x862e688828037 0x5c00d813d0fc5 0x6e1208862802f 0x1f5c16f82e3164d)) (q (w 0x2c3c025c7fd0bb6 0x16842e14017802e 0x2961958688809b 0x1c8a099c14b0e45) (w 0x60c57a413d890e 0x7b444241b1861a 0xbde0c18c228483 0xbe6254801118dd))) (q (q (w 0x1fa43f68bef0fe1 0xbb41748be686f3 0x52c0aa86ca871b 0x227c2eb8870879b) (w 0xf7e01480f887b3 0x5c202c2db12f1 0x11262548c6e883b 0x162a236c4b305f1)) (q (w 0x3ea245c26304e2 0x1f7225dc42f0852 0x2f9c23644e38d56 0x14062548c1688db) (w 0x29a20ec41d0e31 0x1b32053c1ad0022 0xb321d9c3cd0766 0xc245f383cd89d6)))))) (q (q (q (q (q (w 0x151c1c682cc8a27 0x148e61e86d48a2f 0x440068219094d 0xb3427585eb000e) (w 0x7cc253c38d0c12 0x107400b82e9061a 0x223c5eb453f941a 0x288a2bacbe7059a)) (q (w 0x7344cc45858296 0xbdc29f41cd8a96 0x3c217bc017016a 0x26341c084d709ba) (w 0x7bc0fc89991616 0x2f0406785130a96 0x5c415c82bf0466 0x2f040e6830881e3))) (q (q (w 0x7341178512839b 0x1e4a078c2b901e2 0x22aa0e6c6090b9e 0x1fba117c5d50b9e) (w 0x135c11787f30b92 0x152c0f78b0b131a 0xafc1198bc1039a 0x145c05a8af50572)) (q (w 0x5c20e82f701e2 0xe3c01883e281e3 0x26640fc807b00ea 0x144c1768a0c839b) (w 0x5c17b82b9083a 0xf8e17684a6845f 0x60c1f181cd0ae9 0xbdc07882b9083a)))) (q (q (q (w 0x8bc58a40f1802e 0x5c17b830501e2 0xc245f38bba81e3 0x2eec14941cd85aa) (w 0x2eec442422f97ce 0x73217bcbe714f2 0x4b45f841cd85ae 0x10740e682d505ae)) (q (w 0x3c60788017016a 0xa2c0f982630a25 0xacc0b880cb061a 0x2f9c1e684a8825b) (w 0xf360a3872e82e3 0x1074078812d096d 0x98c0b843e3802e 0x10740f983e317c6))) (q (q (w 0x6c400b80f10566 0x1074078812d0566 0x8ba078c0b5002e 0xb640e682d505ae) (w 0x3c600b841d01e2 0x129a096c14b1355 0x25e400b82ed05d2 0x5c16d8171941a)) (q (w 0x60c00e8c548363 0x32fc4338500803b 0xa4a0e6c7930b9a 0x5c2117c2d505ae) (w 0xa4a1f1c01705b2 0x263c16a865b03e6 0xb5c0e6441d857e 0x6c400e841d05aa))))) (q (q (q (q (w 0x5c41f184b1016a 0x7600b80f1096a 0x29a0b8c2db1701 0x6c62f382ed05d2) (w 0x5c00e82b305de 0x1e4c0a080a687c7 0x50615982e705d6 0xacc4c7822f1419)) (q (w 0x73220ec4b50282 0x283411781ab0352 0x7425a8141083a 0x5e07883e3002e) (w 0x763888167100d 0x3c62e985db0fdd 0x5060ab81510df9 0x73638385db0df5))) (q (q (w 0x3c43f085d510dd 0x55c0b386f281e3 0x2cc220805e845f 0x1bf40a087fb00bf) (w 0x7fc00b87fd0e8e 0x11221f1c4b10972 0x1dfa20ec01117ce 0x1126008800d000e)) (q (w 0x129e3f485db10d1 0x137643886c30e75 0x235c436850d094d 0x124452b850b124a) (w 0x25e42ea84bf0806 0xce41aa83af01e2 0x27b452188d10cfa 0x42430d88bb0d6a)))) (q (q (q (w 0x219439687e10b0a 0x73426e805f102e 0x2cc0e644918bba 0x12e45c88c4f0922) (w 0x1c1c2eb870e8923 0x124616d849089bb 0xbbc24882b50361 0x12e40ff80170962)) (q (w 0x12465f88b808363 0x52c37841b18362 0x56c38b450182a2 0x6c4280c5010de6) (w 0x12e40ff801705de 0x14644380508363 0x12da0d8c1b107c5 0x112c42543e38972))) (q (q (w 0xb443ee45138e06 0xf8c03382db05a3 0x2e0416b8b2487c7 0xf8e1f184908a2f) (w 0x1fc2224c8670891 0xac4063453f8896 0x6c41f18b16818f 0x1c2c2e88b188363)) (q (w 0xf8e184846d0022 0x12e417785e705da 0x1b9402b446d85d2 0x6c4236804a80af) (w 0x1c5422588ac8097 0x11b629f86fa8363 0x14fe38a844110c1 0x13b451385c91115))))))) (q (q (q (q (q (q (w 0xb5c053879317ce 0x3b22baca0d05aa 0x2f9c59585858b92 0xad450682d70f26) (w 0x231a15ac575055a 0x12fc2608513076e 0xb6450645138972 0x11242e687928aeb)) (q (w 0x12c15a8b0e8b67 0xad62a38bce8097 0x11222e4c5db1075 0x36c0ce45cb94e2) (w 0xbec02545df81aa 0x17ae0ef853a8bc3 0x340d6800717d5 0x17262e487dc8bf3))) (q (q (w 0x1482307ca050fd9 0x2d3c3f045218b3a 0x18ae08587e08c33 0x9565408255173d) (w 0x18c651188c90e59 0x3fa0efc1df01ed 0xda401a46338066 0x1e3201ac07500f6)) (q (w 0x12c431c436984ea 0xb2e17282ca8c73 0x263214bc5dd052d 0xcbc346463d9782) (w 0xdd60d483748c87 0x31fa1b2c3650c85 0x52c36146439782 0x77e2ca81de8c8f)))) (q (q (q (w 0x3b22cac1f11109 0x17543f1464b8baa 0x194e0598a228ca3 0x112232ac31d0b11) (w 0x194443f46578ba6 0x3b632b80ec8ca3 0x1ab232bc1171025 0x238232cc4ed066a)) (q (w 0x1412334cb7311aa 0x10fc3f146778376 0x25ac05a467b8fbe 0x1b8c1e687528d1b) (w 0x10fc43043b38766 0x22dc31043cd9106 0x216c21f887c8c43 0x19ec3f8468f914a))) (q (q (w 0x1a6602d86d48d27 0x302a354c2ed0951 0x73c44246ab8492 0x1b0e1268c0a8d6b) (w 0x1d1a372c2a913d1 0x1b5a373c141045e 0x59c37d416582ca 0x17345a346e98fae)) (q (w 0x70c34f41b18362 0x7640e382d28d3f 0xddc2b441c78496 0x1bae03385c886ef) (w 0x20120b2c1650df9 0x4cc3a3470f8bb2 0x1c761fb858c8267 0x1c5a09ec13d0ff9))))) (q (q (q (q (w 0x4ce099816102ae 0x1fc2398c157078d 0x20ac19b4045808a 0x152e2a586da8e67) (w 0x1fe204fc09f151d 0x2742c74737966a 0x59c36447398136 0x1cc45c046c982d2)) (q (w 0x1f5c2ea88088e63 0x1d2e47584a08e83 0xef4391815f0dad 0x1d5c0ab880082bf) (w 0x1ad635a820c877b 0xcf6195854d0679 0x15ca2a6c5a30e39 0x3232274c4e909d6))) (q (q (w 0x7d4029436986d2 0x168e0ec8a6c80a7 0x2b5a350c2390d41 0x1c7618f831d0026) (w 0x3e407f826b0151 0x1d3e2a380e08153 0x2c523aac7850f71 0x52436547578416)) (q (w 0x16c37046cb82a6 0x1d440ab87fc8eb7 0x1d440a4872c8ebf 0x1bf40a287468ecb) (w 0x53c37847678e46 0x1dd656f87fc8edf 0x22fa3bcc29d1561 0x2ee23bfcc3b0162)))) (q (q (q (w 0xcb4250478589ce 0x168454d478d8656 0x1c240b186e28f2f 0xe6c3a541638d92) (w 0x1c6a364c91b09ae 0xe6c4ea471b872e 0x324c38d474b872e 0x25c5b7479d8722)) (q (w 0xfec12847b1800a 0x1ae604b86b88f83 0x27823e4c2b717c5 0xaec3e047cd988a) (w 0x1b042e285890b16 0x1b060a4876e8577 0x1dbe41d83b710d9 0x1fe43a681530db9))) (q (q (w 0x1cbc0a4875282a7 0x25e2099c1330ffe 0x7bc61b47c1858e 0x8ec0dd867717ce) (w 0x4e23e8c4ab002e 0x8ac55b47df928a 0x20162a38ab68fdf 0x135c1cd8ac10945)) (q (w 0x12ac43148099236 0xcac4d348158bb6 0x151c115863c9057 0x1840418622908b) (w 0xbfc09582a100ca 0x87410d864f0c26 0x2db45da863b0d0e 0x5c422886d076e)))))) (q (q (q (q (q (w 0x253c02d87070a46 0x1ff439687511836 0x21943be883b10e2 0xb1c23f85db102e) (w 0x12e44ff88090966 0x20ec524886c8107 0x144c34089950bb6 0x10bc254826501fa)) (q (w 0x162c597850b06de 0x17a456688d7142e 0x2abc1a2853d0a9e 0xcdc23f891b09ae) (w 0x20c24f8785093a 0x4ae4ff87c1102a 0x16c00b87ef0a45 0x12e416389fd168e))) (q (q (w 0x20ec2a38805041e 0x13d210dc4b30ea2 0x14f407084d30402 0x11f445b89951492) (w 0x2db4286867d0d02 0x1ff4434821b10da 0x4ac2ed883b10e2 0x127c24e8785066e)) (q (w 0x27fc23f88150106 0x584396412b8f82 0x85c17e421b8ffa 0x9962a387ee843b) (w 0x4ac25987311029 0x5943ff412b858e 0x1ae4494416582c6 0x28fc03142a1885e)))) (q (q (q (w 0x9a422389990722 0x20ac40487cd0a8e 0x12ac2ce8c450c52 0x127653b8b6c80c7) (w 0x176c41d87fd10da 0x184e31482911882 0x240c30986e71881 0x2aac28d82f302f2)) (q (w 0x12cc15087c100c6 0x18a462285c10956 0xb1c23f812b0b3a 0x1ec4128412b93fe) (w 0x128c206854d05d2 0x1f04404874b0543 0x27fc2f3812b058e 0x111a309c4ab1056))) (q (q (w 0x292429e82e905da 0x52c5b68681132a 0x21b43a888690a1a 0x20ec43888630e5a) (w 0x1f0440485e70bb6 0x27fc255847f0966 0x1e3a309c12b0c26 0xbbc30946b998ea)) (q (w 0x23aa309c12b13fe 0x8a438d84a3171a 0x178400d478f8956 0x1e3e255878f016a) (w 0x1d2c2a3838d01c1 0x27fc2f3878f1012 0xa2a3c7c4ab1056 0x344159823b0d52))))) (q (q (q (q (w 0xa8c15586228477 0x2bc46d806103d6 0x26540e68563015a 0x18ec340847d0476) (w 0xedc5b68c1b0a1a 0x21b43a888690296 0x20ec43888630e5a 0x176c40b88650efa)) (q (w 0x179c3c787c11012 0x4ac4ff82c708fe 0xbbc30984b30956 0xaea057c9ff0256) (w 0x4ac057859d071a 0x2072057c9ff058e 0x30c3fc412b88a6 0x20ac404874a8187))) (q (q (w 0x21a45c7897883d7 0x20c3e042a391b6 0x12cc09985db10c6 0xa8a041c0af098a) (w 0x83c321886d076e 0xaa4343864f0606 0x218c3af8707097e 0x176c41d88710ffa)) (q (w 0x20c24f8aab08a2 0x131425989890cbe 0x27fc163847f0852 0x7aa041c0af086e) (w 0x23e2151c9eb093e 0x20242518869070a 0x149c3be88650bba 0x19fc4688681132a)))) (q (q (q (w 0x11fc41d83b7097a 0xa8c43682ef10c6 0x219c438812b0f82 0x10dc4ff80830bb6) (w 0x72041c0af0826 0x12fc25e80c3076e 0x128c1cb8642803b 0x1cb40ad89fd041e)) (q (w 0x104c431847f086e 0x20c22e870708aa 0x1482061c7fd015e 0x1a1c3278aad0522) (w 0x10dc3fe80c3003a 0x176c431845d0e0e 0x11fc4ff87c11012 0x76057808308aa))) (q (q (w 0x7417682e90891 0x2aaa00ec9ff0bb6 0x1f0400e849f0f0a 0x27fc057808308b2) (w 0xca425584a0803b 0x11dc00e4083864e 0x56438b401d858e 0x2be3b386c10de6)) (q (w 0x30e12d8c4715e9 0x4ae39e81491019 0x12920a4c10b1169 0x19c3da42ab8956) (w 0xaee489873e8567 0x36e0df80db13e5 0x672193c00717b1 0x2db2228c11f023a)))))))) (q (q (q (q (q (q (w 0x19c3d14453925a 0xe6c1c8896488ab 0x12962a584a888ef 0x1d8c0ab8c6d08f9) (w 0x2be440688831792 0x2c7425986390b9a 0x1634122824f094a 0x12843c2840d0832)) (q (w 0x76c25586c908ee 0x12f6506871908fe 0x238a290c29b13e1 0x2d425986390b9a) (w 0x128225ec4bd0ac7 0x312a309c333066a 0x30a311c40d0832 0x12cc09880b50e96))) (q (q (w 0xe5c309878d0556 0x188c2508391073a 0x2f9a061c7190d92 0x1034475897b123e) (w 0x4c60ed84770942 0x103420c897b1825 0x25ec4428536873b 0xeec214825b0736)) (q (w 0x2c44a046a99376 0x1c54107822f0366 0x226444187d50ec6 0x12842e6871b101a) (w 0x5c05a86a9073a 0x2834309878d0262 0x12f425586c90966 0x10643e6422f8e32)))) (q (q (q (w 0x184c3c684a10776 0xe7423b8562873b 0x1b2425e8a0d045e 0xaac2ba84ab0e32) (w 0xc59e84e2845f 0xa041418435069e 0x103420c85c50b1a 0x119c304879d0942)) (q (w 0x14ca141c01d0f1a 0xe6c3ce850f17ce 0xa0c4dd83bb0852 0x1b243c684bd0966) (w 0x12ac11786130e32 0xa340dc80f68507 0x77460885df0d86 0x14dc62480b503a6))) (q (q (w 0xe6c1c884b30a66 0x12f400e8283073a 0x12ac11787190d92 0x14cc60887a681ef) (w 0x11dc1c8839b0f3a 0x2fe435581de8507 0x14cc29b825b1822 0x12841cd83910506)) (q (w 0x1b2425e80f70c46 0x3de11787190956 0x163412284a508a9 0x1d2c250840d0832) (w 0x1b243c6883b10ce 0x14840ed820683bf 0x2a7c33f87a3041e 0xedc2868b6d16ba))))) (q (q (q (q (w 0x1d443af81df10da 0x1b2443188690966 0x11fc3fe829b0956 0x743f0883b0e32) (w 0xb6407b88710f86 0x3dc00e87e10556 0x11dc098839c83bf 0x1d4425586c908aa)) (q (w 0x20ec38c81df0966 0x4c600e80f70fc2 0x18140d7862d0075 0x1a1c2a0869b0bee) (w 0x17ec14882a5053e 0xee10b8b5d16da 0x1dd401d828310d9 0x1ff406187c90e0e))) (q (q (w 0x1df4432852708fe 0x1b24431824b10e6 0x128423b87a31076 0x1f8409886230956) (w 0x178407b8719003a 0x218c25084770f46 0x1f8409886230956 0xee00e871901ee)) (q (w 0x1bec343829918ad 0x11fc21b845d097e 0x30e3f1872102c2 0x7ac07bc49d0fd9) (w 0x5843ee87e708fe 0x7401d87e30e42 0x104c3d884d48263 0x4c4251840d0a9a)))) (q (q (q (w 0x12ac01d882b1012 0x1edc3eb829b12f2 0x5a098c01d0fe2 0xee423686d504ca) (w 0x193449684c1097e 0x1f8c402820f0606 0x1d140ab80f703bf 0xa6c0988aab0966)) (q (w 0x1f9c01d847f0fae 0x1fc43db89790fba 0x3de00e84ab0fc6 0x1f9c0f582a30541) (w 0x3dc01d88091056 0x4c600e84ab12f2 0x2e445b85991905 0x19f403080650402))) (q (q (w 0x14345b6863b08fa 0x52c09887ed076e 0x1fa425987450216 0x15f423f87211012) (w 0x1f743f0876d0076 0x1edc4bc85270fb2 0x7425587e30fe2 0x2e601d80f705de)) (q (w 0x3de32686031915 0x9a417a82ff03e6 0x58431487cd0522 0x11fc41587210186) (w 0x30e3eb859d0fc6 0xeec5f382690c51 0x1f9c061849f05e6 0xe3464484570f6e)))))) (q (q (q (q (w 0x12ac4bc80b908ae 0x1b3205cc03b003a 0x1482061c71702ba 0x31b418141318366) (w 0xe441cd853283d7 0x2fa103cac10946 0x2e425585e70966 0x10a449440bf8076)) (q (w 0x96e1048016845f 0xec05c82e5017d 0x137c3518a268173 0x30341348292817f) (w 0x1b0c0d14265844a 0xb7c1498aff058a 0x1ccc06d8265002e 0x12ac311824b0e36))) (q (q (w 0x2a62132c3970966 0x71c4f984330bbe 0x28a2141c4b30376 0x354092428d8496) (w 0xb7c57f82bb051a 0x12cc06d87d10506 0x2fc255882b0bce 0x179c41584a304ca)) (q (w 0x25e4311803b0956 0xec4bc82e50172 0x35642284e2817f 0x11f406dc2011671) (w 0x1fb45b6850d0cfa 0x1fa402d86d501aa 0x11fc103880909a6 0x1fc43ee80bf0076)))) (q (w 0x1f8c259874502ae 0x35600e87d70956 0x1fb4236850b06f9 0x2abc3e888d70a7a) (w 0x1f7405c83451236 0x99600e84ab0fc6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125356406571143),(6,125356406571147),(8,125356406571155),(10,657604719695413264),(11,15033811097),(13,15705309280),(14,1094496219915993147),(15,1349335297463611990350640413746811213680492578),(16,138553498271835),(26,6493974573458757091462),(27,73450139590326567721648266),(29,9298253509369530007746),(30,6494033124652764766344),(34,16644522104),(37,100611824025647),(38,1121529913448792245),(39,66498779112442267255906444),(40,131953476337776),(41,918831641232777354),(42,55617266144289887205113992),(43,98967590404112),(47,3579078225696647274521),(49,344407132474565962838420770999372338135190),(52,193138595101796551330933850118),(54,927847080649809937),(64,139103523266714),(65,138553297920195),(68,3813882065134531181969828853543102339344777250),(69,1121528813870031001),(71,534854176828936409132123234440),(73,1094503917570736158),(79,116010826260627),(80,35893496777464856511355680779783962758),(82,614091710584585833374241366214),(83,1026921882392625324),(84,534854175943384603354314457224),(87,864778000343957537),(90,1425454),(92,8966113033551816966326),(93,9335079424827954806940),(94,134705476690092),(95,614091710363161845297374052544),(97,5829873768003287654430),(99,1139547609419407541),(100,9335174031210079281335),(103,1085496716571312273),(105,1094475325906346131),(106,5030639287365791521460665055658140),(108,824246153117778006),(109,1860043827621675057),(111,963870386419859607),(112,1062978719843991756),(117,133056612122702),(118,16241819820),(119,1121528813870317752),(120,1982650),(121,1085496715363344529),(122,133052987965547),(123,794833978671693847984507420704),(134,711654509138894875),(136,1135043453593067613),(138,113260301598737),(139,188022327369750),(149,9298023790048297885727),(150,29319808829440772280672285),(151,86871888846983),(152,1042418959786412277015595376687),(153,1008911880251736097),(158,864776896872423488),(160,864774697848676383),(164,10551947467966604615705),(169,7600923336367873310753),(175,864776900026572833),(177,1008889889078911009),(178,1008911879848984609),(184,139101174218782),(188,9335174031210213441708),(189,3210026233041166532633),(192,454634856505781752285016908601761049657410),(199,1044962122311057582),(200,124807120519325),(201,138551015743612),(202,194621209395299),(203,873790146729820294),(204,139104932995265),(205,873796743799586950),(206,124804368777350),(207,5571209470626490474522),(208,623992811276126011666770133146),(209,873793445264703622),(210,873797843311214726),(214,13087703212),(216,1135043455740551257),(219,10201571352),(224,100067236438150),(225,126455515504774),(226,126456052375686),(227,5132051337498636936644635561001099),(229,73450656099160081095139478),(230,12483493912),(239,23112760260770772519283636861063771186377966157856),(240,837765199746654346),(241,1053937981860438154),(242,130305752514731),(243,9187573052623585460403),(244,5111711971772808855189187672096916),(245,11806704430571753766944),(256,401447),(259,626471110792931659140730380444),(264,11812519982),(265,1099011912292032595),(268,9003105606937009897652),(269,864776896872398881),(270,1441214007528063023),(272,1026926829993599151),(278,7121262966551994310710),(279,9335174031209475530930),(285,76473524235184043636220057),(287,11289920815357093109778),(288,125356406612139),(296,837769598330101906),(297,26296534905579584641818650),(298,73148498426729669506531502),(301,123157114863769),(302,76472712510878161151885484),(306,337600488052881174532684020538371716104224),(327,8412557571359268765846),(329,8412557569709464338588),(330,37783396393906147640672288),(331,85770296369245),(337,2821381868102298412942059222109423704664031426),(339,76169411027718040785748122),(345,1135002771931127839),(346,76473450479738993033724076),(353,102816082665617),(357,16979828794),(358,1062978719843827886),(359,13892272158),(360,118211325935694),(379,1058459174210732170),(380,8966144564797059268780),(387,10470006812),(388,1058471268838637727),(389,1035927981665935494),(401,1585388578895831128),(403,1026927379749396652),(413,3579060206902842753046),(414,76473561160204537420161218),(415,9335079424828491677852),(419,56221839824645732097507474),(422,963883583378350214),(423,1035941177416278150),(424,69520909405732027682537606),(425,22199143316502619494680201824810320239071193145489),(431,596758131924678838390158278832),(433,6040436766),(434,1135044011537080521),(436,7896026205551489114135),(438,6678473543791827665040),(440,1085496717980852429),(442,75264524556531677361733805),(443,34155991763778153507848224),(444,931005871798895159290219675704),(446,34156139369260888915304480),(448,113263389532298),(449,128656552321162),(451,13245271208861257801798),(454,16980402369),(457,129207784546474),(464,11677589535),(466,138550948642846),(473,1008893188419747873),(474,1876154),(477,9187505488733838868674),(478,1031429878388105249),(479,108203325476538538166771791),(480,1612413468081176614),(482,2028478670243140771177216585777168),(483,12886425664),(484,8634098644228005576842),(485,1044962121035997319),(486,9298167937122211668057),(492,16644915320),(493,1121523315976560841),(495,65288156192370657376403591),(497,125356406571167),(500,1080987070167130256),(506,12470512453668838203410),(510,117661972979858),(514,16980459713),(523,1121529912375025817),(525,101167352160422),(526,1094500068139368620),(533,102264380407942),(534,14564352151),(536,106114617548970),(540,1134987379708313691),(541,122408203798455938494070850),(542,562165413741641321675455296180960576946210),(547,1062978719977996460),(548,12081004634),(552,1022419930287661190),(553,15827815375333176762400),(555,9335174031210683580598),(557,64080595611984007657504902),(559,9187573055923462873301),(560,8412728726838417309849),(561,136903694655641),(562,8670987639222433071242),(563,1121529912375042229),(566,9150422813660022513722),(571,1058467422225785007),(574,34155991763780352463994912),(580,138553498763357),(581,16309305525),(582,963870381855465495),(584,12953305118),(585,136905372786861),(586,2515266406971510306941989988876316),(595,15436562534),(596,125356406628524),(605,7933050312382290796692),(615,963870386016215063),(620,86441553801713007995387935),(621,16242229475),(622,15704719384),(623,15705358563),(624,206716307021912),(625,927843789497942074),(626,108202698242195238399959087),(628,16175112400),(635,534850550051387489403224064134),(637,8670811985640677826591),(639,128106460790951),(640,711654513232846881),(642,1117024664487215270),(647,1121529911972389045),(648,9335174029561080512725),(649,871584749913088801011032358944),(651,106114952970270),(654,8523350641186648252554),(655,136355549880550),(657,12483428368),(658,136355549880520),(660,12618036865563303231567),(661,1139544311555645621),(668,927843788424085562),(671,9298122867041077305433),(673,29319661219450040407744537),(674,100949475365906288218857546),(677,9150670557278186627245),(680,76473450479740094021795985),(683,4612122915974116999197),(684,108202661326189092844003375),(685,1135039063399170220),(686,1134986279256711215),(687,26296202859679909463449626),(691,97020909219052508233990176),(701,31435871654542306642878486),(703,1819518576525467666),(704,9150512902143969075257),(706,133052987965565),(713,927827294809219100),(714,130307430187179),(715,138555110088899),(717,13724936101522781667380),(721,8486344547104015343750),(727,1135041812513849524),(728,1135043461982617780),(729,16912908460),(740,13825949774),(741,15704948908),(751,1022435325195247754),(752,106115153797167),(753,13208661486524703760482),(754,36573585126071831024295968),(755,139103590678684),(757,1058470170803527819),(761,2028448957264014187361744988487686),(762,1825580289944514897476308764278790),(764,125356406571175),(766,1135020365459718175),(767,3449143),(768,1445717610041507888),(770,3547439),(771,8597191663976556691608),(772,102266662387770),(773,3514649),(774,3547417),(775,16107651184),(776,75264635291046463315312792),(778,9187505488733100589209),(779,1121528814205984976),(780,1008908581582118970),(783,3514655),(784,1860078462305099874),(786,14942313105852063088706),(787,1135020364116910111),(788,1139547611231617208),(789,837701418608730139),(791,3055923),(792,10552240204141474078742),(793,534850550051387489403358281862),(794,9335169526511208620205),(795,711649014735487006),(796,16913195086),(798,1117025214578606256),(800,3547447),(801,8892326058356624605360),(803,3579078226246335963158),(805,133052987965499),(807,3547457),(808,133055940870240),(809,86441406101644783734988825),(810,134156727894211),(811,188030850195478),(812,133606032556246),(813,1121502421899804825),(814,11437373169657520111641),(815,1026942225639678146),(817,3481935),(818,3514703),(819,133054732132430),(820,36574286196933771584536624),(821,8154433759264942268552),(822,3449175),(824,3514711),(827,9150666051479267631279),(828,136351522873464),(829,8265105217604838694970),(833,16242032718),(834,1053922586415644778),(836,614091710584585833374241325254),(838,127005875372078),(839,9150666047630171045977),(840,1139544312227045589),(841,9150593984536695742522),(844,837748700830187551),(845,1094477526137757862),(846,4464634531777360429081),(847,69520134534379144305860742),(848,11437787536557365993494),(854,1099011914909532372),(856,5111783787408652626005325860470984),(857,96218878656657),(858,1026923531458699430),(860,1072180897788982561040507330582),(861,101167352135815),(866,130304208896135),(867,116560246309013),(869,702640711069343775),(871,126455515504777),(872,138554908754132),(877,9150670557827942441133),(879,15571148995),(882,299615645461891771488432029721),(883,864778000075071521),(884,7084387477404552478753),(885,113262180294687),(890,98967590469656),(891,116009685147786),(896,106115020226720),(901,128654941454442),(903,128655745876027),(908,2064618),(910,133603750527158),(915,1062978719844114637),(920,864793393640513569),(923,8486466157489234174016),(924,133605830647955),(928,133053793386560),(933,74962293182703810289180872),(935,9335137998015013961932),(938,9150449851754151936057),(939,927838291402932368),(941,79170877644831),(946,711654509071835169),(949,100067639132214),(951,1080977166776877137),(952,1116992773347090489),(953,864771402066083904),(954,864774697849143329),(955,113261778665550),(956,571996609764109550677863374870),(957,117659825176662),(959,2398324445156013719577),(960,1008886590141939808),(961,3383607),(963,1008889887535603799),(964,1135036313881649322),(965,1896081970556502072),(969,138550546104444),(970,1062978718233125003),(971,9187573055923462799541),(976,138548666392600),(978,1058448728716075162),(979,8966153550553824026798),(980,1094503917571096746),(981,1085496716772614289),(982,16912678936),(983,12618009843415447429145),(985,1058448728715903115),(990,1040432131183337622),(998,9187577558973267247304),(1007,16926990787607296603275286),(1028,42041764574133294031844150251710070940),(1038,9335079445721964413122),(1039,86441553801710807428620317),(1045,123160135016604),(1046,1085496717980688557),(1070,15705161806),(1090,125356406571179),(1108,139103523266699),(1111,1445708812606111776),(1112,12322934001327489499206),(1115,3383655),(1117,3383583),(1120,9150621011627119288416),(1124,10551947470165694996502),(1125,708176662734954054389416337430),(1126,1950155949793017888),(1127,2941215),(1128,3449209),(1131,1094503917638443206),(1132,36574286124867380446691360),(1136,13872496542763753201752),(1138,4464580488031405129753),(1139,1026940026280878283),(1140,3088743),(1142,1135020366399242287),(1143,3481959),(1144,15839617219),(1145,131957033582792),(1146,1040432681274515591),(1147,3547423),(1149,129205167055014),(1150,11142297321521979711530),(1152,828762948495417479),(1153,1139547609419391129),(1154,11806425149669892284448),(1157,123157383315552),(1159,1008911880251637793),(1161,8965991420966902775942),(1162,11437526296992653131814),(1163,1053944579131490442),(1164,3023207),(1165,73450951463264434129584322),(1166,36574175493949131160223792),(1167,132502896615594),(1168,132506923163821),(1169,133605831123122),(1170,1139543212648366288),(1171,9187505493132019597506),(1174,3514721),(1178,2064579),(1179,1008892636516057146),(1180,707150362641645626),(1181,1134987379708313724),(1182,16912613392),(1185,2810167),(1187,16980418780),(1188,2810143),(1189,26599578080260235488083990),(1190,3383639),(1191,544988887400325145),(1192,1982698),(1194,2892119),(1195,9150593972441799458873),(1196,1932097572362125344),(1198,133606032556210),(1199,16309330098),(1202,1062978718233223343),(1203,1139547611231699122),(1204,1094504467595583658),(1205,127005875372207),(1206,3383631),(1207,29319698112943136233275424),(1209,1139547611231748312),(1211,2941271),(1212,1917114),(1213,1121529911972421813),(1214,1022417731398590602),(1215,127005875364010),(1216,15503745190),(1217,9335174031210079502548),(1218,869296444452053046),(1219,1008892084880662555),(1223,16711983288),(1225,132505715417264),(1226,3481969),(1228,15772237997),(1229,138554573168849),(1231,1035927975893524519),(1233,1693488165703065656),(1234,13872496542762679066649),(1236,96768768417927),(1239,8892357580805304344770),(1240,13872496542762075086873),(1241,13208332681418425950255),(1242,837769598330101899),(1243,11677196305),(1244,1139543212648317098),(1245,1026942225639629000),(1246,129205167063215),(1247,1139544862318485724),(1248,2398328961401299927062),(1250,139104060407989),(1251,11745468586),(1252,1433773),(1254,1085494518957596873),(1255,3449191),(1258,74962293209726508034818248),(1259,864793395117564060),(1260,8892357587952331268290),(1261,122105197422654854925770786),(1262,1661885444017373222),(1263,13872496542762007986201),(1265,8486326530506415587462),(1267,1062978718568767627),(1268,299615645461891771489036132384),(1269,76473450479740094625972418),(1270,29319698112917294823981078),(1271,9298280542513307254996),(1273,1094477526070509718),(1274,1094477526070542490),(1275,106115221528736),(1276,1441187618107940893),(1278,3579082729848245190688),(1280,596758433233301074223644999712),(1286,2064570),(1287,10551929440923711389721),(1288,1094498968359362743),(1289,12507189738243388162054),(1290,127007620407462),(1291,1099011915513651410),(1292,139104597278893),(1293,132505111371949),(1294,1121528813870252208),(1295,1544788004408262688),(1296,29319698144468883111936022),(1298,6862891406993494630427),(1299,1099011914909311159),(1301,10551947485558790660121),(1302,102816485294234),(1303,1094475876803010707),(1304,8597223194669492920498),(1306,1544765462205054998),(1307,1094477525197996179),(1309,15705047104),(1310,2398328948755641090070),(1312,1396214294534086678),(1313,26599578134303431016529945),(1316,13577312604388730871887),(1317,26599578080272879938953242),(1318,8966176068551893532811),(1319,122408351372412926619615298),(1320,76171292834334579537576138),(1322,12987052816778924392473),(1324,9187577560622870315190),(1325,132502896590993),(1326,8892389104352958570671),(1327,188570606698528),(1328,9298276039463032750258),(1329,1094503917571219669),(1330,73450914556265487358607560),(1331,119311374639250),(1332,9187577559523492823249),(1334,1035927981598785670),(1337,132502896558225),(1338,238048629948448),(1339,194068164837408),(1340,1058470171071824010),(1342,109413756493959),(1344,1035929081647349934),(1345,12483739702),(1346,10551929453568162258970),(1347,2515308503280075497729613917339700),(1349,13208413754460270772294),(1352,8523413676186859257991),(1353,1121529913046130869),(1354,70126220951341723301773506),(1355,1040455772629491847),(1356,74962256293719262832951494),(1357,1121530463808970968),(1358,1139547611231781084),(1360,3579082729848245190685),(1361,1121529913046163637),(1362,869295894964723857),(1363,132506990543021),(1364,1008923974476701785),(1365,9335079443521531822237),(1368,571996609764109550677930729494),(1370,132506990485703),(1372,132506721837229),(1373,623996742166823858302160109778),(1374,1094504467595583690),(1377,1139544311555596466),(1378,454634856302932895936409607748017654521874),(1382,127008761258150),(1385,1135012671227568284),(1386,873796744135131270),(1387,8966135548799832473746),(1389,8523413684433464967302),(1394,279794095952418218034696757270),(1397,1135039063265132714),(1399,9003020029747459407968),(1400,1121528813870399654),(1401,12987070831177165439005),(1402,113260302041135),(1403,16913121358),(1404,16913399920),(1406,12617969311018801094687),(1408,16913268832),(1409,138552290271310),(1410,138550679658550),(1411,16912924726),(1412,16913317990),(1413,1085496717980573866),(1414,139103254831200),(1415,16913006656),(1416,129207784284330),(1417,129207784399021),(1418,113261375897744),(1424,1026919682899566764),(1426,98967590518814),(1427,105565197271104),(1428,16913186902),(1429,76171477315281164759933111),(1430,102816283992218),(1432,8523413693231168536710),(1433,1094503917571063974),(1434,8486466149785069477952),(1435,1094503917638443174),(1437,121510397894802),(1438,837765749569536138),(1439,11812593703),(1440,1139539913509134509),(1441,1139539913509036205),(1443,1116976276981891161),(1444,72846340947976033335263408),(1445,36574175471427282584936465),(1447,8264979100320718872634),(1448,1139543212648366256),(1452,127005338452103),(1453,1058448728514551943),(1455,8412557571358731739286),(1456,123709286932626),(1457,127005405601927),(1458,8412728724089973784721),(1459,96768768532615),(1460,1085496717980590253),(1461,130303873360038),(1462,12987016787981905813536),(1464,16912728094),(1465,13577348635934797389872),(1466,111225640025577860217970735),(1468,134705611301043),(1469,1139543212648267957),(1472,12483543070),(1473,139099832041502),(1475,15704768542),(1476,1139543212781977630),(1477,139099764932638),(1479,1094503917571219657),(1480,1117015867252736089),(1482,114912791191690),(1483,138549069045790),(1484,7896161342680993431751),(1485,1080981022584717456),(1486,7896134288640320413774),(1488,129204428857517),(1489,129204428857483),(1490,1085491219281461295),(1491,1058472916629209118),(1492,1121522216330772632),(1494,109961297395849),(1495,554662729721712285920464666768),(1497,12987016787981637378080),(1499,101167352160406),(1502,15772459214),(1503,7121276478999942758446),(1504,16175112368),(1505,9298194954321929101383),(1506,614091105974070521880817033383),(1507,7084252339176946802713),(1508,9298276032309361516649),(1509,1099011914909589718),(1512,73450951463264431780536494),(1514,136904768422069),(1518,132503701938349),(1519,711654513434615946),(1520,1026926830463353007),(1521,968375087236792473),(1522,123157785346139),(1523,15235186860),(1524,1026923531660058796),(1526,136903694680245),(1528,106115422732318),(1529,15033909344),(1532,1094477526137757831),(1534,68915671629080378624761991),(1535,100617126535303),(1536,1139513522478366750),(1537,136903225057464),(1538,123705662505007),(1539,828762948696760467),(1540,9298240006267967250602),(1542,1040432681274720431),(1543,15235227820),(1544,1121521114201645228),(1549,85765866643483),(1551,1916995),(1554,1139547611231748280),(1561,11437373169657520111647),(1562,1058448729051619463),(1564,1441214007527989280),(1567,9298240006267967234218),(1568,15033172027),(1570,16711983320),(1572,927843788423381039),(1573,1099011913835569335),(1574,1116998273120706712),(1575,14362820694),(1580,129205167054887),(1581,1441218407722131481),(1585,1058472918575931567),(1586,1121530463808970936),(1587,1121530462734844057),(1588,1085497267669303441),(1589,1085496716705767594),(1590,11745443889),(1591,1094498968627724434),(1592,1121529912375124149),(1593,139104396091578),(1596,864793395117514908),(1597,299615645461932311582263738393),(1598,117658415185998),(1603,626472924550663518751311913154),(1604,9335174031210683621558),(1605,1139543212648169648),(1608,73450914551752541345202310),(1610,963823652813062173),(1611,1139544311555612853),(1612,9335147005214604058805),(1613,194076217974816),(1623,1441218405574565920),(1624,16913465464),(1631,2064626)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084754 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3445f185870869 0x38414882a90df6 0x151c0ef82a3156a 0x1f9c05c803b08fe) (w 0x1d140ab87f10fba 0x7425587e30966 0x38426985e281a3 0x85c52480b50a7a)) (q (w 0x11f445b8995041e 0x2db4286867d0d02 0x9943f480d10fda 0x55c06a849f1556) (w 0x12ac25987e30e8a 0x1f9c3ee87f10fae 0x2fc01d801d08fe 0xb8c2f380ba817f))) (q (q (w 0xb9425984ab0076 0x82a05dc03b017e 0x2fe2a38229178a 0x15a427a820f167d) (w 0x2fc3f683b70a1a 0x81c40484d30fd2 0x265433e88b70fba 0x54423684bf0d02)) (q (w 0x12c05a823b0df6 0x1d143f382fb0fe2 0x1fac25587e30966 0x2ec01d87e10bae) (w 0xbbc23f801d0172 0x2ec16d80bb0076 0x119c30440bb8076 0x1f9c24f82f30776)))) (q (q (q (w 0x197c2ef8062817f 0x2e41158c8b1746 0xec25582070176 0x2ec05f87e709c6) (w 0x74259803b0172 0x266428782f480c7 0x18c3e689bb0852 0x20243a2805b0daa)) (q (w 0x2fc25584b31056 0x743f387dd12f2 0xec05d859d0172 0x18a4216828a80c7) (w 0x92c62582e31822 0x182205fc59d0192 0x2fc03182e905da 0x7401d80b90176))) (q (q (w 0x20c2f68588803b 0x7600e831f063a 0xa2a01dc6cb0185 0xa3c5f4806384d2) (w 0x2e618f86548107 0x2ee26783690e85 0x2fe18f84e713b1 0x30e35685a105f1)) (q (w 0x3261ea856b01c1 0x21a442784e50f85 0x4e44648a2481a3 0x77e13682c081ab) (w 0x1a32103c0651425 0x8ee1808c39041e 0x236201808d0be5 0x2a6a132c555154d))))) (q (q (q (q (w 0x7dc50e42838b52 0x21409c428d8c2e 0x1eca042c0ad01ce 0xedc45740ad8246) (w 0x166c317823e851f 0x61423084d0847f 0x92404a82d2853f 0x9264e4800c812b)) (q (w 0x13e2109c5910425 0xa8633788ef18b2 0xa2a025c04b0ffd 0x6fc54842a3855e) (w 0xfac1f88aee854b 0xaee13485c48557 0x7e403f42f98b56 0x2484193407f83e6))) (q (q (w 0x9a40f78884863b 0x145436f43698b8a 0xe6e3b88754872f 0x1dda1cec8f1104d) (w 0xeee54d85ab0926 0x1c2a983db08b5 0x185c5f38011001a 0x16ac1dd89af051a)) (q (w 0xa0c28a86df09da 0x259c07a42839536 0x12a444289b90d0a 0x2f9c008800d000e) (w 0x3d617c826509d2 0xc7c258898312a1 0xe761ce85270652 0x209c4b985d1105d)))) (q (q (q (w 0xe761ce85470ad6 0xeee59382e3078d 0x24b42608b0d17e5 0x243c1dd82ff0c9a) (w 0x3d41e983cf075e 0xf5658686508777 0xf6e179864b0595 0xc041078bc10525)) (q (w 0xf3c4878b2705ea 0xb8c078442d87a6 0x1a1c32783db085a 0xf4c48783af0982) (w 0x18a41ea8629079e 0x3d41e783bb0522 0xf5617f87fe8777 0xf6e31880d50fc1))) (q (q (w 0x321a1ddc2f90775 0x261c3bf442d89da 0x10ce3ff87c50e12 0x4f61ea82ff0279) (w 0xe742168a690be1 0x12d407a83bb08fe 0x14cc1c780e081eb 0x12fc1688b9c873b)) (q (w 0x20f417f864d125a 0x17c4171847f103a 0xbcc381872902b2 0x171428d8291056e) (w 0x155442088110b82 0x26e2168c0c70eee 0x17543ee80eb03aa 0xb442ce84db1092)))))) (q (q (q (q (q (w 0x3d43fc80c70eee 0x115c34140c78506 0x2f9c17185c881d7 0xb4626d862904d2) (w 0xa0c07a80c701d6 0x115c12585c8818f 0x1a0c075c59d0b16 0x3aa07ac2d110ba)) (q (w 0x3d442e868309ae 0x3d60a7877e81d7 0x1072141c2e50e51 0x213442482e305be) (w 0x20ec19a85cd0ba6 0x2a541ae850285a3 0x199c26b885c8777 0x14921eac4ad1076))) (q (q (w 0x12ac1ea83bb06ce 0x1dda1ddc4ad1022 0x212417183d58a56 0x17242e685d3109a) (w 0x1dda216c4ad1076 0x12b426687011392 0x1a94310820a88ab 0x11543fc821f0ad2)) (q (w 0xeec421850d075e 0x10b4269884b108e 0xc0a22ac4ad0dba 0x1a6c3fc81530b02) (w 0x21341718c0f05b6 0x13d42e485cd035e 0x1abc352864f116e 0x12bc22a820f0ad2)))) (q (q (q (w 0x210c28683af1076 0x134c256884b108e 0x2c541dd842d09b6 0x17220a9c4ad095e) (w 0x20440a98b6505a2 0x54e25684ab1082 0x1fe410b89bd0f3d 0x173442682d185b6)) (q (w 0x12b441d85c910ba 0x135c5a043bb841e 0x17342e9884d1092 0x10b641d85c910ba) (w 0x246c24b85e90d59 0x115626b84ab095a 0x173426b83d51099 0x12b441d85c910ba))) (q (q (w 0x116e24d884c87ab 0x12b441d83d50ccd 0x210c21684ad1086 0x28ac38143d5895a) (w 0x126c40e872906a6 0x20ec4208811098a 0x12b43a684ab1072 0x27e43944353895e)) (q (w 0x10b616d82e50ff2 0x193c2e485cd109a 0xf5428685690d5e 0x1d3441d88470776) (w 0xeee256884b095e 0x13240a9851f06a5 0x10b410782d086a7 0xd4c45d864510ba))))) (q (q (q (q (w 0x20ec42385d31092 0x13bc25684af0e9a 0xb46256883b1606 0x174c424845510b9) (w 0x2044168884315ee 0x12b42e484ad1076 0x1c0c0e587be85a3 0x210405580b30182)) (q (w 0xb6c2c087f88397 0x16ec2da85911896 0x72c212894d0d6e 0x17242e6884d05c6) (w 0x1d341ab835906aa 0x21241f5884b095e 0x20ec255883907e2 0x36c35b4353895a))) (q (q (w 0x210c28688e10cd2 0x28442c884d309ae 0x28ac14140db9896 0x277c35f828391ee) (w 0x1c0c3df829d0b22 0x53c0bd43599096 0x163416d82390ff2 0x213406d87bf06b2)) (q (w 0x11142e4885d0b9a 0xe141c5829f0e06 0xfb44248353078a 0x204425c83eb07e2) (w 0x20ec420880f107e 0x212c257874d1072 0x36e03584ad0956 0xa7c19e85a50eed)))) (q (q (q (w 0xb8c25688411022 0x108c1418672853f 0x72c14f8703088a 0x174c426884905c6) (w 0x20ec2e4885d0b9a 0x212c257874d1072 0x108a141c4ad0956 0xa0a14fc4450166)) (q (w 0x211c1dd82d101b6 0x72a06dc153095a 0x174c426884905c6 0xa0e41d85c90b9a) (w 0x87c3fc42d18846 0x21341a9c2db085a 0x19cc32785c90b9a 0x12b4257874d1076))) (q (q (w 0x12bc3a6883905a2 0xb4625686dd0956 0x4e445d86450859 0x50c41c82838506) (w 0x5f4394810b0956 0x87c257874d1076 0x2c0c25681870ff2 0xb4421b84d10b92)) (q (w 0x5f625686dd1076 0x126c394810b0505 0x1d3441c883b1606 0xa0e25684ab095e) (w 0xb4639485cd08b5 0x12b42e4821f0505 0x1fe416d8b028507 0x172436e883b0506))))))) (q (q (q (q (q (q (w 0x51c1684283895a 0x1d3441d817d0506 0x5f625686dd095e 0x2c0a141c4ad0b91) (w 0xb46256883b05ca 0x4e445d864506a5 0x173442682e30396 0xb4439481470216)) (q (w 0x5f41f888490506 0x20e441d88470e06 0x54c25584af0e9a 0x54e25680db0dba) (w 0x164426b88e11085 0x157a0becc4b1422 0xd6414e858d0472 0x2124426817d0f7e))) (q (q (w 0xfc442e85cd11a2 0x28ac521861b07d6 0x1114072883b0216 0x1ca20bec5c91096) (w 0x5342e4817d05a2 0x211c06d86dd02a6 0x12ac257874d1072 0x122c00640db895a)) (q (w 0x12b426b8a791392 0x74c359414d83b6 0x5f619e892682a7 0x1734426859d12e6) (w 0x20ec420881110ba 0x20ec33380db095a 0x53c53a41cb895a 0x16740be862885a3)))) (q (q (q (w 0x204442e85cd109a 0x36c256883b1082 0x171219ec4ad0d06 0x3ac581417d82fa) (w 0xcf42df84ad1076 0xda06dc1cb01b6 0x209a0e5c24b180e 0x98c2c6433d8bae)) (q (w 0x61c4fb435384e2 0xf4c2bb4187896e 0xe2e257801686b3 0x12fa1ddc06701b5) (w 0x158426143c5890a 0x191433e85bb0606 0xf5630d88bb11a2 0x10c21f8c26917a9))) (q (q (w 0x5c237442d839e 0x17040ef85c68863 0x116e0ed8c3e83bf 0x271a230c1f71379) (w 0x1854314446d839e 0x7ae0ed81ea88fb 0x130224ec56d0411 0xb7c3bd449f992a)) (q (w 0x2ca462782e3189e 0x129617f87fc8943 0x2b1225ec4410985 0x10f4210832107de) (w 0x176c2ec896d129a 0xc861a084c30cfa 0x28421f7c4d714f1 0x1a6c0dd86f709be))))) (q (q (q (q (w 0x1ff221ec1d903b6 0xa6c3eb44cf8eca 0x133c25244d58fe2 0x138e16a8292894b) (w 0x18f20a0c1410ffd 0xb5c02b44e58aaa 0x27ac063450385aa 0x109c20083f4818f)) (q (w 0x77429d43f5884a 0x287c211440186fe 0xb8c16f80ec8a3f 0x21b2076ccbf01e2) (w 0xabc22440f196a2 0x15064a687ae8a43 0x3c22a6c4ad002d 0x2d2078c50b0a1a))) (q (q (w 0xb8c22445538776 0x158e32f86428ac3 0x3b22bac37d0ea5 0x54438645818496) (w 0x5022c3c75910f2 0x1b9c3848753029e 0x162641680068283 0x215c43c805f0e19)) (q (w 0x1d722ccc8690eb2 0xef443b45758aea 0x5c25880dc877b 0x50c01a816281bb) (w 0xadc5d441638006 0x76c29a459b931e 0xb5c16a80a68b53 0x139c51385848b57)))) (q (q (q (w 0xb6c44982d70356 0x16162d581ab89da 0x2efa2d5c30517c1 0xb5c156890b0bc2) (w 0x6ae2c281ab0b56 0x29a00ec4b10039 0xba42f38b21060a 0x3b2053c2ed05de)) (q (w 0x12cc63e42ad8486 0xa8e13182a2860b 0x28322c2c1ab17e5 0x1612053c1ab014e) (w 0x29e05380b50bc2 0x2d2036c06d0dad 0x5fc03e45858446 0x16ae134888482ff))) (q (q (w 0x304427e804d17cd 0xadc23485c6809b 0x2cc40018b3c8b6b 0x276423745bf8376) (w 0x3bc50e84151326 0x109220acbc118ca 0x1706220846f816e 0x29a2e8c9270b8d)) (q (w 0xb543bb42838506 0xb5c14181ab095a 0x7bc04a41ab8506 0x16ac5f3895c8507) (w 0x9a412589f503de 0x12fa2d5c24b0516 0x8ac2bc45d5887e 0x17862c082888bb3)))))) (q (q (q (q (q (w 0x1c2a2f1c2df0e31 0x179e2f1871905c6 0x78a2f4c2e30e31 0x6740dd80950506) (w 0x254437b8a1109be 0x1c6443388a883c7 0x2fe434d828b03c6 0x78e2f385d712a2)) (q (w 0x1d443fe84cf1479 0x17b617f8b268507 0x16522f9c2e50e31 0x9a42b0459589d6) (w 0x179c2eb81e30e32 0x158638787d683c7 0x2cc0a78a5f0845 0x78e0f189788bcf))) (q (q (w 0x1c8c3a381470dad 0x745e5403b8076 0x17de0a28652828f 0x19620e8c1d1123d) (w 0x1434f45fb89ce 0x118623085a88c07 0x3722b1cbc10ac5 0x13a44ea40dd895a)) (q (w 0x184e195874a8c13 0x31a0d6c1ad064d 0x54402f40c78332 0x23618a808c80bf) (w 0x1662193cc450d61 0x12d406e45878b0e 0xcce199861281bb 0x3221b4cc4506d1)))) (q (q (q (w 0xae400340c9879e 0x1024043823e8573 0x26c4073827b04b2 0x183422280b7053a) (w 0x253435b86730c82 0x8fe2eb8684810f 0x1c6417182df0b95 0x143447243cf92f2)) (q (w 0x101438c44098366 0x166621f88d8880b 0x179a2e5c33d1031 0xb7c5f345e7888a) (w 0x1cb230bc2e30c27 0x28ea310c7350bae 0x1c644bc862385b6 0x29c0bb81708c5b))) (q (q (w 0x24e0498b8682e3 0x5dc3a88171172d 0x2e8405a4171814e 0x92c4bc417780ce) (w 0x140c29141e383c6 0x6240b881ab00b6 0x16c5924171814e 0xb54506418980ae)) (q (w 0x12bc0c482e90a07 0x2d44e480a70356 0x12bc0d583a315ea 0x2ef42024523814e) (w 0x89c4e487011642 0x5c429181ab0746 0xba45f883a482e3 0x6ac0b880b500ce))))) (q (q (q (q (w 0x19c28b80a7095e 0x12bc0d58171016a 0x2ef400640a7814e 0x306c315417185ee) (w 0x1d8c0b986ee8357 0x5ce186806700ba 0x162424987a712a1 0x17843d381c309b6)) (q (w 0x124c0d481a7141a 0x2a7405c85628387 0xb8c12a859d0c52 0x124c0f981a70386) (w 0x28320e1c9c903f6 0xf9401a818b05e6 0x15dc198832d174a 0x14dc2bb8b950006))) (q (q (w 0x29c0e182b703f2 0x9560f781fb03e6 0x9544fa84db1059 0x7bc29b8b95008e) (w 0x7ec0f985770926 0x15dc0f785370752 0x1c3212ac1fb03e6 0xbde1a08879097a)) (q (w 0xbdc428849f0e55 0x19344b6892d074e 0x11044b742f78c8a 0x1ffc37e87370ff6) (w 0x50c0b682f705fe 0xf9400180350966 0xcb405383a3172a 0x5b61d783730662)))) (q (q (q (w 0x1c1a17bc0a70095 0x1304220853f090a 0xbda1d2c41f0986 0xe94343864f05fe) (w 0x2e5217bc3af1602 0xbdc25a804b02c6 0x6a40b680c7060a 0xcc4194829103f2)) (q (w 0x15dc48f80b504aa 0x7bc0fd853703e6 0x29c24981c3056e 0x247c05a8255095e) (w 0x1ba43f140c783de 0x1d4c52a876082c7 0x1d745c48a9c82db 0x5b63a98b6d02da))) (q (q (w 0x70e54e81fb1715 0x15d428680930eb1 0x24e3ae87610e9a 0x26943a380a70e85) (w 0x9562f8859118b6 0x95429e8b890125 0x23440e187610896 0x5b4343867f0c9e)) (q (w 0x1d4c38b84870e9a 0x140400e8b970ea2 0x1d4425587530962 0x5c2049c4b30de6) (w 0x26d4530416d96d2 0x74c2308b4307de 0x135c0b681710cee 0x9562ad80e08387)))))))) (q (q (q (q (q (q (q (w 0x15241ce82410aed 0x2c43e142f78726 0x5c16240b18e0e 0xc1605387bd0516) (w 0x5c2194c1d307dd 0xe5429943a59742 0xedc307439f873e 0x107e0f7817087cb)) (q (w 0x12c40b88b110962 0x7ec254444b8e32 0x1eda242c967153a 0x2d1c4f6448789aa) (w 0xf9460d85db0162 0x1af21f2c5010126 0x1c841bc814b08a6 0x1d143f087ed169e))) (q (q (w 0xde625584b307ca 0x5c217bc2f70e9d 0xf9625880e10a9e 0x25e41f2841f0725) (w 0x201a1f2c4b10896 0x200c40586fd18f6 0x2d2a20fc7ff0ff2 0x1bcc3ae86cd053a)) (q (w 0x1d4c3ac87430ec2 0xb8c0b883ce88a7 0xf96258844b07ca 0xfc29b83950701) (w 0x185c38c403f83fa 0x29dc20f41fd87ca 0xe5631e839b0a26 0x1164473857711e5)))) (q (q (q (w 0xe542e285c3089e 0x5c16080930866 0x7f426b8999074a 0x2b4c0fd84890266) (w 0x92c30b82d705c2 0x12ac25984b10b06 0x7f61f28be709ce 0x62c1d2807b1629)) (q (w 0xd3c2d8843508ba 0xfec19583310b1a 0x6745ca838117be 0x7cc4cc812f008e) (w 0x135c01f82d705c2 0x12ac25984b103aa 0x2f9c0fe8b2d05c6 0x17a45f3403f87ca))) (q (q (w 0x283401fc3e5007e 0xf945f382ed025f 0x7f60fd8a9c8317 0xe921a7c03f12f1) (w 0x5c1a7839583e6 0xf945f384ab0962 0x13941bc85c8869f 0x153c2f881f30b22)) (q (w 0x7f425884df05e6 0x135c4bc4379803a 0x7f41cd8379083f 0xd3c09783e517ce) (w 0x2fcc00e803f0316 0x2a02097c03f0956 0x7cc4bc84d71746 0x28642c1828b0bbe))))) (q (q (q (q (w 0x7600e81fd189a 0x19c0bb85850dc1 0x74506434f80b6 0x744e48016803b) (w 0x2f9c01f818b025e 0x31ea00ec3e50956 0x12ac580403f853a 0x162c30b8be4825f)) (q (w 0x7409785a504c6 0xbe2097c4ab10c6 0x62e00e8263045e 0x8be2d085a51159) (w 0x21cc2ed82d50fe5 0x721bcc01d05d2 0x177428143e584e2 0x12ea1bcc379003a))) (q (q (w 0x10ce2c6826904de 0x9c421ac01d04c6 0xf94219444b803a 0x10bc07e43e5848a) (w 0xd4c00e40fd8852 0x10cc13780fc8867 0x1c400e8269003a 0x63421a40718896)) (q (w 0xde425984ab00e2 0x72038c01d04e2 0x12ac0c68a0d07ca 0x10d21f2c3790966) (w 0x12cc0c683e50b4a 0xf961bc801d0956 0x8240d281dd079d 0x9bc1fd80fd005e)))) (q (q (q (w 0x74131858d04d2 0xf9403884ab002e 0x1c600e82710172 0x1a1c32781eb0741) (w 0x18e40d884bf161e 0x12cc099812f141a 0x1c41bc839b0126 0x3f638c84ab0912)) (q (w 0x253c07a8c1b0fe1 0x6c654181cd078e 0x22ec09c85db0161 0x186409e8c1b0c8a) (w 0xe6c07e82df0362 0x12cc099812f003a 0x1c404984ab06f2 0x25ec21482ba80e3))) (q (q (w 0x1c42d0818b141a 0x2c144cf4071803a 0x2832049cb090366 0xbc4038801d05ba) (w 0x18a038c01d00e2 0x1c400e8243085e 0xeca00ec01d06a6 0x165429d407185ce)) (q (w 0x326464440b18a66 0x12fa07ec3f111e6 0x25dc213412f9936 0x11ac4818178827b) (w 0x5e4076418b865e 0xbcc25141b184d2 0x57437142bb8362 0x57e0af872f0ffe)))))) (q (q (q (q (q (w 0xde640383b70ff1 0x28342ce841f028d 0xbcc0c543e581da 0x2ac5db418b9056) (w 0x10dc09686471506 0x266420e8903057a 0x7340c58aab0e42 0x1f843f18b8100be)) (q (w 0xd043ee84ad096a 0x313c1f287e909be 0x51c3f387db003a 0xf960768a0d0b3a) (w 0x8ac3eb815f13f9 0x23cc2b18199041e 0x10c46128aab0fc6 0x10dc209846b08d2))) (q (q (w 0x7423f8903057a 0x25e426b87e70fb6 0x3b4506859d028e 0x74134861082bf) (w 0x57c0768a0d0b3a 0x29d434b84f28333 0xa4428587d7015e 0x126c0be897318e2)) (q (w 0x57c0cc84af098a 0x1fa426987e70fb6 0x16740a3897909ae 0x26640bc80ed141a) (w 0x3b450687e712f2 0x12b4624419987ca 0x82405a80170716 0x11f415f82cb13ae)))) (q (q (q (w 0xe443f387db02be 0x16740a389790a62 0x57e0768a0d0332 0xdbc20e807f0a71) (w 0x131440e897305f2 0x12b426384af0992 0x28343f387db003a 0x31c288407f81da)) (q (w 0xb2c1c684a30582 0x184413484d7083a 0x104c15d43e58b3a 0x57c03f861107ca) (w 0x51c0cc839112f2 0x743f38a0d0b3a 0x6c4308407f81da 0x7455582f30316))) (q (q (w 0x167405c814709ce 0x83c550415f81da 0x3f41748563078e 0x3b42ce80b908fe) (w 0x2664224843712f2 0x128c415872d0722 0x218c4bc841302be 0xbfa0afc07f0bb6)) (q (w 0x128c10d851101ee 0xf1c1c882f303e6 0x9a41c685370892 0x135c23f85ef06d2) (w 0x176c431814712f2 0x18a4148859d00fe 0x73207bc0ed02be 0x23dc25285f7057e))))) (q (q (q (q (w 0x142c27986970c9e 0x25cc39682910682 0x126c0be85c91702 0x3dc25684af098a) (w 0x313c4bc84d7094e 0x2e403f85db003a 0x16740a384e709a6 0x135c058407f81da)) (q (w 0x1fe03f8a0c81ef 0x57e2d08a9314b1 0x2c20bec6650a89 0x151c07e418b82be) (w 0xbe41f883cf06d6 0x7f40bc80fd953a 0x3b4506807f128e 0x59c620816280ff))) (q (q (w 0x14a20b1c3c7039a 0x1120cccbb312aa 0x4c4541404580fe 0x7fc5ba8a810d4e) (w 0x4c6022850d09de 0xa6c107860105f9 0x1142868a830412 0x1a946368b728363)) (q (w 0xa240d784f5116e 0x14b409880b50362 0x10741318ac309a6 0x153c29e84eb003a) (w 0x10aa098c0450a1a 0x6c600680070022 0x6c41748131078d 0x2b0a098c4eb0a9e)))) (q (q (q (w 0x4c425384d704c6 0x183c275854f0362 0x246454541318a8e 0x88c592421b96e6) (w 0x91407642bb937a 0xda615b8c66848b 0x45625784ad0229 0xdae26783010ff9)) (q (w 0x8e412189151505 0x3b42d2858d05be 0x191443881af0f06 0xdac48183fd041a) (w 0x83c224800b0082 0x1f43d181f500a6 0x1b84018806700ee 0x20643fe881d022a))) (q (q (w 0x12b43a8883b10ce 0x126424b849b0956 0x12bc26284c9098e 0x3fc13580f88083) (w 0xdae24d8620822b 0x3405482af01c5 0x7d402980030016 0x12ac257807700fa)) (q (w 0x131c24c84970936 0x7d619784c50992 0xff41c8c58d01d9 0x23c13986c70146) (w 0x12ac0fa80a38202 0x131426484970936 0x17ec2e9888a83eb 0x14c007881d07cb))))))) (q (q (q (q (q (q (w 0x12ac0fa807700fa 0x132426384990936 0x13a411b40538082 0x7cc11b40778352) (w 0x1b20d4c05300fb 0x67c08a406d895a 0x2bd405a8225035a 0x12b408581a900da)) (q (w 0xec02084c50992 0x1dc107849b095e 0x12b42c984c700a6 0x23a036c0530936) (w 0x300403bc10104de 0x12bc036819f9702 0x131426484970936 0x132424b819e80db))) (q (q (w 0x67e24d84af098a 0x131426484970145 0x3012051c4ab0936 0x31e410441a9895e) (w 0x126c13581a9016a 0x30cc17f87b883eb 0x1d5c14881af050a 0x186c45d85ff0c8a)) (q (w 0x7d407c80ab01aa 0x12ac2568c4f0146 0xec02084c50992 0x1b424d84af00a6) (w 0x12b458a40a3833e 0x6243bb40d5895e 0x4e4055811501f3 0x12b445d836b0216)))) (q (q (q (w 0x8240e789bd0076 0x126c26484c501aa 0x1b40cf80a3095e 0x17b208ac04100a6) (w 0x73c08a864504d2 0x1dc14880d50412 0x132424b806d0146 0x12bc029803b098a)) (q (w 0x434390403b8936 0x2c419e40538216 0x1f9c3ed881c80db 0x1dc018869880ef) (w 0x12bc25687dd0e8a 0x176c020403b8076 0x12ac1f2403b8076 0x4c092808080ef))) (q (q (w 0x126c03b881d001e 0x10625780410076 0xec020832f067d 0xec16f84af0936) (w 0x12bc17680f88077 0x1ac01d82e9095a 0xae407180a88083 0x19ac17680a70022)) (q (w 0xc4176805680d7 0x126c257804100d6 0x12ac17484c5092e 0xc640e84c90076) (w 0x10660d80530fc1 0xc6018807710cd 0xc7c18d806d1031 0xc601d82e90062))))) (q (q (q (q (w 0xbb417485fb0839 0x2e0a01dc0ed0956 0x3b42fd841d095e 0xb8c20e40538956) (w 0x15e25580ed0bf6 0x25e2035c5191039 0x5dc06d406d80ae 0x15c01d89d704ca)) (q (w 0x17ec20e849b00a6 0x1b407684c70956 0x15e11c817a80a7 0x11144a582ff1669) (w 0xb7c029406d8c9a 0x732040c97900ef 0xf6c30f804500da 0x2ec1cd8b810082))) (q (q (w 0x290a036cc4f015e 0x10402281cd088a 0x90c2c683eb1702 0x28e2d28c4f015e) (w 0xbe4051806d0b91 0x169405c808108aa 0x126c25584ad095e 0x14c01d8031098a)) (q (w 0x3b2018c0ed00ee 0x7cc0bb403b8afa 0x2714134813080a7 0x21c2029c05305ea) (w 0x14a036c869077e 0x25e406d80ed0062 0x2d203bcc7300a7 0x260438e8af5178a)))) (q (q (q (w 0x15dc634863d13b2 0x2a744e2869113ae 0x12b4076805300ee 0x2e042578031128e) (w 0xbb420e4053895e 0x14c17484ab128e 0x1ff2029c0ed0062 0x107203bc7070532)) (q (w 0xbcc2558031128e 0x14a040c0ed00a6 0xa4a029c08105e2 0xb7c16389470596) (w 0xc60298031095e 0x14a040c8f10b95 0xc0a018c03105c6 0xa8c0d640538ace))) (q (q (w 0x9a40bc40a39392 0x1ce2054c629188a 0x58437e40af89ae 0x1cba05cc6f10e12) (w 0x12bc02540d582b2 0x2a60fe80a881f3 0x4362a387270e9d 0xcda08ac01d01d9)) (q (w 0xf7a098ca63171e 0x26f41e74177805e 0x29c25a814082f7 0x29c256804a8313) (w 0x7d605383c6833f 0x1dcc61a819f0169 0x28ea0cfc0a703ea 0x243a0cfc19f014e)))))) (q (q (q (q (q (w 0x3b20fac0a7096a 0x1641b141e383c6 0x2ccc07640598dc2 0x27d41708bde846f) (w 0x1c0ea80ed13e6 0x99600185e10562 0xac409282e10bf1 0x140018bf90b56)) (q (w 0x166c13280ed0052 0x2fe40538017058a 0x78c61a8bf904d2 0x99607684b5095a) (w 0x2562135c4b100fe 0x152142c64d075e 0x7cc01e4055855e 0x4cc1de8055000e))) (q (q (w 0x50c0fa802f096a 0x5a017c0cd014e 0xa4415481cd1202 0x7bc12e403d808a) (w 0x90c2c189af137e 0x29c35d8a7d075a 0x14cc00e82650012 0x139202ac5470a6e)) (q (w 0x154134844703da 0x28342a38537157a 0x3b4135801d04ca 0x7d45c88a0080ab) (w 0x9ac2a587ab002e 0xc002819f095a 0x9a412186ba819b 0xc745e880cc83db)))) (q (q (q (w 0xea464581ed0362 0x11401e854700aa 0x9940cf8a0d076a 0xc07684ad003a) (w 0x1560f18009000a 0x129a066c21706ed 0x183c285850d0796 0x6220cfc04500aa)) (q (w 0x2334105402f805e 0x2d41078bfe8313 0x1afc32789050606 0x2fcc627843f0b76) (w 0x12b400e803d005e 0x183c02283c7033e 0xbe02a80a701da 0xbe01784b104c9))) (q (q (w 0xf604e80990b55 0x1561258a1118de 0x2741a989c90359 0x14c404a82d30c06) (w 0x257c017837f033a 0xf3c00e805509ae 0x266414940958496 0x257c0e5811d04da)) (q (w 0x67e005801d0496 0x6c6438805f0ec1 0x22120e5caa90d39 0x67c4fa8b2d06a6) (w 0xf3c4af84b51896 0xf601e80950496 0xcc41a88a5d0ab5 0x2f9c1a983fd065a))))) (q (q (q (q (w 0x47c04180dd038e 0x6744f38a4d03f6 0x135c04a831f007a 0x744af83cf00aa) (w 0x3b4017824b096a 0xa2c1348010807b 0x9341e7895f03a6 0x278c25683048107)) (q (w 0x69c01e807f005e 0xf4126808303c2 0xf4017842b01da 0x9a405182c48107) (w 0xbc053828b13c6 0x135c01e895f00fe 0xbc215824d079e 0x153c0084095807a))) (q (q (w 0x283404a8535192e 0x10ac126895f079e 0x3b4017803d0106 0x283464b80b08107) (w 0x78c1bf80ed007a 0x151c50040958106 0x17c307805907a6 0x5c0e682a90dca)) (q (w 0x2e0450683a3016a 0x12b45f9843f096a 0x114076801d189e 0xa2c148891c80b3) (w 0x3430782430a1a 0x83c0fb853d0a8e 0x1640ee82090a6e 0x2fcc6278731087e)))) (q (q (q (w 0x129c25a84ad003a 0x28341bf809509ae 0x78c02283c7076a 0xf4053808301da) (w 0x6bc4ee8b728107 0x82410684d3041e 0x25628681dd0802 0x73406ec5910395)) (q (w 0x67e04c80c50b1a 0x14f404a842b012e 0x740228083005e 0x2fcc398805901da) (w 0x78c1e384b5095a 0x67a04ac0a7007a 0x29c1e3842b15aa 0x1e5204bc04501da))) (q (q (w 0x23c404b819f86fe 0x74041802f012a 0x2fcc398805901da 0x78c1e384b5095a) (w 0x4204ac0a7007a 0x2b5404c858d0b4a 0x151c478819f0856 0x16404a860f0c6a)) (q (w 0x20c03f802f094e 0x3b450683b5078e 0x12b45f9873103c6 0x16625a80a7007a) (w 0x23c455e837f012d 0x1cc400e8083005e 0x12d405384ad17e6 0xf407681e300b2))))))))) (q (q (q (q (q (q (q (q (w 0xbc2a7841c805f 0xed400e80591932 0x78c076803d141a 0xf600185a2805f) (w 0x141202cc1bd0a09 0xa3c4824083837e 0x17e45f38af0812b 0x67e1218c6e812f)) (q (w 0x71e4de82d50441 0x10920e5c43f15e5 0x9f20f6c341087e 0x111423741f5853a) (w 0x9b450b87408443 0x7743b98099110a 0x318c400897f03a6 0x97660687bd014e))) (q (q (w 0x9740158b330e81 0x318c0dd80a70f7a 0x29c631874084bb 0x25a2132c0a70f32) (w 0x25ac1208b2703ee 0x97405388010486 0x7de053879904ca 0x9a435a425d92a2)) (q (w 0x29c40089170d36 0x9940ec856084cb 0x1e644bf81bb04ba 0x3e20ecc0a703ee) (w 0x1ac4b940f9814e 0x6ec2f0406b8152 0x58c17287ac84bb 0x99617d80b98172)))) (q (q (q (w 0x1702147c45701d9 0x10243ac42b98ce2 0x1bcc3a1875d0ec2 0x1d0c02f87c28597) (w 0xd041dc8a2085a7 0xcbe59b80ec860b 0x3b205ec4ed0179 0x8bc076433d8b1e)) (q (w 0xcfe36f8822845f 0x2a921a8c4d71811 0x28b433c436b8466 0x28dc076437783b6) (w 0xa343cb80968753 0x4ac2e684ce812f 0x2dc2095c1330062 0x4ac09983b58062))) (q (q (w 0x4ce0188b0e8257 0x2ac05980a30df9 0x28e00e87fb1002 0x1b5c1bc80f30fad) (w 0x252c02d8a210212 0xbc3fc87370146 0x743ff87fb0e46 0x7dc05a812b0e8e)) (q (w 0x632051c04b1476 0xdbc593808f02a6 0x17142e3859f066e 0x202c37e8467056e) (w 0x28c21b843f0882 0x20043fb804b016a 0x28ec00e87ff0ff6 0xb8c0bc408f8266))))) (q (q (q (q (w 0x17342ed880d0fae 0x202c37e84170ffa 0x200421b843f0882 0x743fd81330ffe) (w 0x42609687fc81e7 0x1ffc04787b901e6 0x1fec39187470266 0x8ac067408f803a)) (q (w 0x28c08487b8819f 0x743ff87fb0e46 0x26640bc40a38e8e 0x1ff41bd85cd101a) (w 0x202c37e8417096e 0x28c21b843f0882 0x1fec40087ff1476 0x23e099808f003a))) (q (q (w 0x13e2051c0310e31 0x2ac0d78139119e 0x3ce125828b0d36 0xd3c05985210e0d) (w 0x134c07982910506 0xed4051812b00aa 0x20ec00e884f0682 0xa6c14140b3895a)) (q (w 0x2832084c7c3091a 0x7408480b38166 0x4261da8031011e 0x76c15382690f4d) (w 0xfd2099c9f50496 0xa6c53a8673040e 0x41409987c3091a 0x42408181ab020e)))) (q (q (q (w 0x20ec43488710682 0x173440b877d109e 0x23c00e812b0afa 0xc41da80a3095a) (w 0x2cc4344105860e 0x2d2059c0310b9a 0x142c10780d1074a 0x19142e384170602)) (q (w 0x22ec21b8291139e 0x292c14187070c36 0x23c09580f5150a 0x12343e180a3095a) (w 0x12844348341076a 0x6841d040d1803a 0x105c1538b791626 0xa4403b846918ce))) (q (q (w 0x8e427d40f58062 0x40c0d580f51382 0x17343e1848d01a2 0xed4051808f0256) (w 0x346183801d020a 0x19d414d82990899 0x2d4000835703d6 0x19c0308065074e)) (q (w 0x109c23c83f307da 0x283433686630c8a 0x292c30d861d1176 0x2f0c08580c1103e) (w 0x20d439e88730faa 0x23c09580d10f22 0x28c01884ad0972 0x2bdc00e84a1076a)))))) (q (q (q (q (q (w 0x2ca000c4ad0062 0x213441d87290216 0x41da8031095a 0x40c099804080c3) (w 0x41da80a30062 0x1544e48c0e80cb 0x3cc1d0801d0002 0xed4095805509a6)) (q (w 0x12b45e1889900c2 0x403280b310c2 0xc4506801d0062 0x107412182a48003) (w 0x2d40dd85bf1922 0x2ef400e80550dd6 0x426b83b5095a 0x15b407040618146))) (q (q (w 0x79c1fe80590662 0x6f46378ad7166e 0x135c00e800516c6 0x2a6424e80e080b3) (w 0x694196833103ba 0x70c13382470d5a 0x324427f84d7177a 0x74c61f4065803a)) (q (w 0x296428a80bd0167 0x30fa068c4d700ca 0x1ab4133816d0b2a 0x2994195832d01c2) (w 0x34600e84d701a2 0x29945a4832b04a9 0x12b45de8031003a 0x29412a40f389ae)))) (q (q (q (w 0xd7a052c4d7177a 0x3cc27f80a50192 0xfbc19482050186 0x3444918c6f0016) (w 0x1bac05a80591922 0x2ef4018801d0e3a 0x1072061c4d7095a 0x7424580c9905a)) (q (w 0x5342a940d189ae 0x122c06484ad177a 0x12b45de801d0186 0xed4000806109ae) (w 0x251c24240018146 0x62a00ec59d028e 0x1f342cf8b65063e 0xf741f08c4501ee))) (q (q (w 0x2d94023804e80c3 0xf5c18d83810086 0xaf42d68c66808f 0x30e11181ac809f) (w 0x28c0b889211629 0x12b45cd804f095e 0x20641ce823e809f 0x15bc004800f0026)) (q (w 0x311425689d9017e 0x7cc20e40098996 0xc44f78417001f 0x13c2658c450956) (w 0x90429b87188027 0x132c6228031057a 0xd9c1f3838f0732 0x12b402780090026))))) (q (q (q (q (w 0x1b44138841c8027 0x12bc633807d030e 0x31142558031095a 0x4c02780090996) (w 0x4e2c18a308013 0x4c2c782870a11 0xd3431980c516c2 0x132c25584ad11ea)) (q (w 0x16bc4798367099a 0xadc1b4804f0062 0x13da009c5b506ce 0x1f613382730d76) (w 0x2064ec856b0101 0xadc1b3807d0026 0x311426685b506d2 0x202009c04f0996))) (q (q (w 0x2c5203ec4cb188a 0x20625684af16ce 0x20407f89a91629 0x132c2668009095e) (w 0xcc0504081895a 0x196c25780010102 0x12ac00984cd0012 0x402019c4cb1806)) (q (w 0x16bc13980fb175a 0xc46338c030066 0xce02784cd0996 0x13f4040c1a90421) (w 0x28625585bd0d5a 0x2fe25589c90839 0x7042838a150699 0x2fe25584ad017e)))) (q (q (q (w 0x2fc04081bd1629 0x12bc25680ed0142 0x2402784cb188a 0x20601982bd0026) (w 0x140e78b6115ad 0x2bd405a830b0412 0x28625684af09be 0x12b405083a51629)) (q (w 0x132c622841d095e 0x1f419340a18956 0x204050836513de 0x240098033057a) (w 0x262658031009e 0x319c2cf893516c9 0x3b40048c450062 0x18405140138996))) (q (q (w 0x4c15f8001008e 0x12bc00480ed082e 0x311426684c7095a 0xd4401a40098996) (w 0xc024859f0f9a 0xc6c5ca8043066e 0xf741eb80a300c2 0x133401884ad07c2)) (q (w 0x2600484cb188a 0x26645ca8ba31629 0x4e25684af03e6 0x12bc17082d70001) (w 0x4c255841c8067 0x1c642658c450012 0xc42d940098062 0x2600480ec8027))))))) (q (q (q (q (q (q (w 0x2201ac00101d9 0x3c186400984d2 0x168462284cd0956 0x132c00485c501da) (w 0x10741708a0c801f 0x168462280310956 0x426580090b8a 0x625780ed001e)) (q (w 0x24f2004c0311419 0xc45b8805b0062 0xc4581400f895e 0x3e00784ad1076) (w 0x1afc14f821313bd 0x10e07682d10ce6 0xe72023c4af0769 0xf8401884ad1336))) (q (q (w 0x13e0188719001e 0x18601884ab1651 0x2a2a036c06d109d 0x173443088ad1786) (w 0x2d2036cb0900da 0x15a4033820f02f6 0x110c0c0407d9792 0xd04044850d070e)) (q (w 0x21c443288170efa 0x1a9403e85cd109e 0x1a5445b86650ce2 0x149c26b8b0900da) (w 0x1c645068af90afa 0x2d941ff84d301da 0x11c027831f09ce 0x400783e101b6)))) (q (q (q (w 0xc425584ad075e 0x2aec2d38a168003 0x11e4b480ec801f 0x1fa027c4d702bd) (w 0x91c076406d85aa 0x2062d080ec80fb 0x3b2044c5a501d9 0x135c07640a18b16)) (q (w 0x31648980ec817f 0x3b2064c59d01d9 0xfe407640db87ee 0x3d61fd80ec81e7) (w 0x3b207bc59f01d9 0x93407640fb849e 0x4164f980ec8203 0x3b2083c50f01d9))) (q (q (w 0x117c07641099576 0x4ce46b80ec8217 0x3b20bcca2f01d9 0x2af407641819246) (w 0x62e35680ec830f 0x3b20c6c46701d9 0x1a2407641a18f4e 0x6ae52c80ec8353)) (q (w 0x3b20e0ca5101d9 0x2cac07641f79546 0x84653080ec840f 0x3b2109ca6501d9) (w 0x165c076423f9586 0x91e4bd80ec8487 0x3b2125cad701d9 0x3264076424d8a56))))) (q (q (q (q (w 0x95663780ec849f 0x3b2139cc8901d9 0xdc07642838f52 0x86610c80ec806f) (w 0x3b2143c48b01d9 0x1c74076429f942e 0x79e0f380ec854b 0x3b215ec9f501d9)) (q (w 0x53407642bf883a 0xb4621e80ec829b 0x3b2183c35301d9 0x51c076404d809a) (w 0xc2e2d580ec828f 0x3b20fec1fd01d9 0x57c076430d8652 0x3f607e80ec82bf))) (q (q (w 0x3b20e1c1c301d9 0x2bc076419f833e 0x4c609880ec815f 0x3b2054c0a901d9) (w 0x34c076405580aa 0xc6e64880ec81a7 0x3b2035c06b01d9 0x23c0764097812e)) (q (w 0x16602c80ec811f 0x3b2032c06501d9 0x34407640a5814a 0x7600e80ec81a3) (w 0x3b2019c03301d9 0x13c076400f801e 0x2a0c14d8044809f 0x9b405e828881db)))) (q (q (q (w 0x774536426d834e 0x10fc43841dd8006 0x59c132428990c6 0x25ba18fcb271216) (w 0xb6c3ea4327876e 0x1ee416d8a828653 0x56638f8159069f 0x261455282e90459)) (q (w 0xc43e2422d85da 0xbb21a8c16105db 0xbc43b543538296 0x8b43a1435785e6) (w 0x1c7c1a883530f72 0x56437c422d86ae 0x59c1764159845a 0x8b437c82ef0f72))) (q (q (w 0x5a4176415982b2 0x56436982ef0f72 0x1c7c0ae834e82d3 0x2c1c0ac86d302d2) (w 0x57622d818e82b3 0x25e20b4c0bf08b5 0x7cc0f784e5008e 0x1fa116c55505c6)) (q (w 0x8b611682ed85c6 0x1f8c33d812d0e89 0x4b625087210fc2 0x243a15ac38d0569) (w 0x29cc00b407180e2 0x1e040aa801485df 0x3560b380d4802b 0x2e406a8bc70ffd)))))) (q (q (q (q (q (w 0xd3e19682128173 0x1ddc485837d00a1 0x286428584370a7a 0x18442e185c50be2) (w 0xc94292833e80a3 0x12e02581d8864b 0x7661cb82310829 0xcd427684e70315)) (q (w 0x6142684231822a 0xf34456418587a2 0xcfe21f851e866b 0xd461d684ad07d1) (w 0x283449e8b5b136d 0x7942f88a0c86a7 0x12b400b820d16b6 0xc06f83510706))) (q (q (w 0xbc071802b0052 0xff420783311676 0x10fc08841e58132 0x19b433e84230982) (w 0x202a088c61b1176 0x446088833f1196 0xbc07189bf06a5 0x2cec0f283fd081e)) (q (w 0x137c143433f8132 0x15c4120850706a3 0xeb400b8b67041a 0xac01480030706) (w 0xcfc5b843538462 0x7942568353137e 0x2cec01780e301be 0x2641fe840f0662)))) (q (q (q (w 0xbbe01482ee83cb 0x4aa131c2630301 0x1bc0398111026a 0x14b41d685f1075e) (w 0x118c11382630a62 0x8c40c280170186 0xd445ad812717e6 0x30c23185250a0e)) (q (w 0xbbc00b8b67041a 0x104420781e5030a 0x299c59d83fd065a 0x37c00180290056) (w 0xfac05580e30942 0x12c4118802f0132 0x5600a863680df 0x2c82037c4b500dd))) (q (q (w 0xcda039c23105d6 0x8c408440998462 0x46118801081bf 0x1a006c2310019) (w 0x8c430a40078462 0x42611881a881c7 0x2c82088c2311691 0x8c45fe41278462)) (q (w 0x6161188b5e826b 0x15420d4c2310525 0x8c444241e58462 0xa4e118830884c7) (w 0xc72177c23107c5 0x8c40d643098462 0xafe11882be835b 0x532124c2310491))))) (q (q (q (q (w 0x8c4271414d8462 0x9061188240863b 0x174219bc2310bf1 0x8c417b433f8462) (w 0x4c6118813085ef 0x1aa0e3c231038d 0x8c4068406b8462 0x30e11880c281a3)) (q (w 0x25a007c231001d 0x2dc0fa40978462 0xac409a85e083eb 0x30432b4135834e) (w 0x175c40b42319026 0x272416e833686a3 0x17c37f435391f6 0x1f6439283530a9a))) (q (q (w 0xd4441284d9103e 0x45c33988f7102e 0x45e25888130182 0xb9c11980730a99) (w 0x1fd436c87250dfe 0x55c0aa814b02a2 0x176c40b4073822e 0x52e08a84b6822f)) (q (w 0x1ce40d8073026e 0x20d40aac5cd102d 0x1ce039803102af 0xa4a119cc8b02ad) (w 0x20b40398749050e 0x1ce1a88825017e 0x1cc08bc1170fb1 0x6bc47d811680e7)))) (q (q (q (w 0x195c33986411866 0x204c25a87490182 0x142c2ec86d885cf 0xe9c279805b075e) (w 0x195c337866311de 0xc5c18983110182 0x16e03988211026 0x24943ec85cf1069)) (q (w 0x6bc1d7850b11f6 0x9f41d3835389e6 0x19bc320866311de 0xc4c18886570ce6) (w 0xd5e0398821062e 0x23bc1d3835309f1 0xc4c188866f0cc6 0x118c1844353862e))) (q (q (w 0x12bc40d843f1062 0xd4c2108437061e 0x2dc37f8311062a 0x203c02d874906ae) (w 0x1cc410881305ce 0x185c4dc405b822a 0x205c2e68835022e 0x8541ac86d885cf)) (q (w 0xb6c1d387f5101e 0x80c1078c8b075e 0x20d42a382e70392 0x199408b88170b9a) (w 0x13e434b86950c0a 0xc4402d879b0366 0x1cc41083170626 0x1fd410a86d880b7)))))))) (q (q (q (q (q (q (w 0x83c2a382db06b2 0x1a5c30288fd02ae 0xc5c18881b309f2 0x171a101c0731042) (w 0x31ac187821581c6 0x3dc2e242e783b6 0x38c173851b0132 0xa6c14c88310dfe)) (q (w 0x31ac4de82290fea 0x80c3cd81db01c7 0x80e02d8291061e 0xa6441882150dfd) (w 0x8a42a487f50536 0xa4418785790ae6 0xee440d421580b6 0xe9c41886ff18ce))) (q (q (w 0x199414d829904e2 0x1a543fa86d917ce 0x894114822b0b52 0x142c104849d09e6) (w 0xa4418b83130622 0x8960ed80731042 0x13e413b81150cad 0xebc1d38661139e)) (q (w 0xc441a98225042a 0x208402d83170626 0xebc119421580e6 0x199447e83a7041e) (w 0x13e434b86950c0a 0x203c10a879b0366 0xc5c18983110406 0x1bfa101c0731042)))) (q (q (q (w 0xe2c4098657016e 0xdac3fa4225822a 0x1b641c586ff0532 0xa44033805d0e92) (w 0x2ec32b405d8f36 0x203c25a81150a9a 0x13e434a867100ba 0xc5c188879b0366)) (q (w 0x16c039882104ea 0x854071880e80bb 0xc3c10181c900ba 0x307c08b805b0522) (w 0xc5c18889b280b7 0x1a54338822480bb 0x55a039c79b00ba 0x1cc41080e384e6))) (q (q (w 0x9d4071407384ea 0x8c2071c351104a 0x17434a8671022a 0x1cc3a480e31042) (w 0x1763cd8351104a 0x2a2c34b864f0439 0x16c41483170622 0x142c0c740738536)) (q (w 0x8e405085910b6e 0x234405f827504f2 0x6bc28240e38bfe 0x85c17e864901c6) (w 0x2fc14d805b1052 0x1e6c41880731042 0xd443fa805d104a 0x11c0ea826280bb))))) (q (q (q (q (w 0x7dc28585650a7a 0xb6c41a4073817e 0x17608b805d02aa 0x6bc03f88fb079d) (w 0x23bc54584f91062 0x12d43a482310cde 0x17418b83110962 0x38e02d88291042)) (q (w 0x55611884af0e91 0x6bc0abc8fb00b9 0x19844e784f9079e 0xc44255881b1162) (w 0x20a441083170626 0x45c071880f00b6 0x22c40aa881a83ef 0xc4c18886650ce2))) (q (q (w 0x38c407805b1052 0x55c08b40e383ee 0x38c34a84f9035e 0x307c4108311062e) (w 0x2d0419b850481c7 0x2fc0b48273049a 0x16c13a811702ab 0x16e0718c1f00ba)) (q (w 0x26fa02ecc0f040d 0x152071c9250646 0x176c3ec82e30c26 0x173441a805b0f76) (w 0x1ffa02dc115102e 0x94208bc88305b6 0x55e13380bd0066 0x4241c080d108c9)))) (q (q (q (w 0x55c0c5832d0662 0x2fc256811504aa 0x1411b81bd037e 0x55c12a41098006) (w 0x2fc08481ab0956 0x42611b81bf000a 0x92c12a81e700c9 0x2920abc2a5017e)) (q (w 0x1f4027818106be 0xc3453c8171040a 0x53415281570016 0x45400084ad0062) (w 0x8dc09980bf15b6 0x14bc166407d8212 0x45402a846514f2 0xcdc0248788814b))) (q (q (w 0x294005819f0162 0x2fc08a84ad0062 0x1f611b807d0376 0x2f419f854f01bd) (w 0x26456680470502 0x572052c0bf0726 0x92c01880df012e 0x2c12a83fd014a)) (q (w 0xd841a283810316 0xa0c04c834306ba 0xc6405f83930262 0x1ac575409780fa) (w 0xc641c981310216 0x1ae05f809700fa 0xb40cb837f0425 0xc6405f85050a4a)))))) (q (q (q (q (q (w 0xe04001834c814b 0xe4c14180db095a 0x2fc04b832d00fa 0x1b1408a834c8163) (w 0x1f40238b0b095a 0x3c05f8097065a 0x292058c06b0162 0x1f414180b1022a)) (q (w 0x1ae0358097065a 0x1ac00584ad0701 0xc405f83930506 0xd0c1bd809880d7) (w 0x16f41a340978632 0xcf4002802d0056 0x2e641a682130066 0x57c25582bf0316))) (q (q (w 0x692015c07d017e 0x2e64108834b01ea 0xcac01580df0a3a 0xc6405f809701c2) (w 0x61c024803100fa 0x12b4070404980d6 0x12605f80490662 0x15b4068820b08c9)) (q (w 0xd341098003005a 0x12b4196807d022a 0x14bc01883310382 0xb605f806b0092) (w 0xac06f81151731 0xae016803100fa 0x95402a800b03c1 0x62c10280bd031e)))) (q (q (q (w 0xd841a281c10222 0xc6405f832b159a 0x7c4297803100fa 0xb6016806b0092) (w 0xae01684ad0055 0x10e449c402d8e32 0x1c08f811d058e 0x12617282dd05c2)) (q (w 0x474228811504a9 0xb7417080070b02 0x1f6017862680d7 0x25e47e820f02e5) (w 0x6b2052c1c511f5 0x2c60ed89c9145a 0xcf2068c0f30131 0x19f41f588b70782))) (q (q (w 0xd044318bb30332 0x213c3a88363095e 0x267c57240db822a 0x12bc3a840df8f86) (w 0x1c1c3ba814f10c6 0x59c40640f38ffa 0x220a07ac5cd1106 0x4262e687ad00be)) (q (w 0x1eb4049865d0fa9 0x11e4193410b8b9a 0x2b426f41118332 0x45402a8581006e) (w 0x1204543403782f2 0x84208ec05b0906 0x2cb40b8411f817e 0x283438c82dd018a))))) (q (q (w 0x4640058005106e 0x42c4a185c08017 0x9d443980e51786 0x218402b82548217) (w 0xa9a02bc719017e 0x15c05780fb0016 0x12d408580bf050e 0x4243b18719141a)) (w 0x21cc07284b910c2 0x2e14c816705f6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1843409),(3,12081004679),(4,1843386),(5,623986461906410456391648403481),(6,12081004683),(7,9298276035065322029237),(8,12081004691),(9,15100969132),(10,67705675727151245697269793),(11,15033811097),(13,15705309280),(14,139104932872372),(15,1349335297463611990350640413746811213680492578),(16,138553498271835),(21,15772475617),(22,16913326305),(23,1695927),(24,2072801),(25,15101026477),(26,123707944321180),(27,1035930730981941407),(29,115),(30,1035930730847658123),(31,299615645461932311582196629529),(32,837756402578743323),(33,463044887513483506840194244633),(34,1523832),(35,129758144553130),(36,12550643867),(37,1040454672111296576),(38,9187519005028131373223),(39,136904970133685),(40,344407132494860752749085832416253409689632),(41,309519165554777856006695551008),(42,124259176767671),(44,71032915225965307861786759),(45,67),(46,9298276008673955733676),(47,436899197472727065),(48,1843286),(49,100617462104214),(50,41210834812539131576569956174191255686),(52,193138595101796551330933850118),(53,102816619405467),(54,16711688373),(55,14161666199),(56,1008905832937685025),(57,911199133217330073354690764848),(59,864774697379110967),(62,1135007719733190687),(63,2039994),(64,16712114357),(65,9150666051479267631239),(66,708186330525489717430808944659),(67,6957173539756478022558477596229657),(68,16980549813),(69,1121528813870031001),(70,2028471242300489109506482273075206),(71,105563720745024),(73,1135033562148757543),(74,279803768576604373966018437152),(75,50183468486001164750181054761994149930),(76,116561924391106),(79,116010826260627),(80,16376414386),(81,1917153),(82,8671005645374336917638),(83,1581239),(84,139104932823256),(86,1058448728715944075),(88,129205167055002),(89,9298240006267967234221),(90,1425454),(92,1008911880117485601),(93,963870386419859479),(94,16443138220),(95,15772475619),(97,98967926202513),(98,873801144060690566),(99,9187564045424464945325),(100,16980582645),(102,279805884528870633537433624608),(103,1085496716571304081),(104,950371684984570003),(105,100616455315603),(106,1008892082800304153),(108,824246153117778006),(109,440740809940434142669966671902),(110,606658326991625831150218641433),(111,4665404853169659186734289431765014),(112,1062978719843991756),(113,871586261218094943512927412312),(117,1139547609419595854),(118,102266795728953),(119,1121528813870317752),(120,76473228853040000707387482),(121,105563317551137),(122,9298167925025368449049),(123,16712114389),(124,100615984775215),(126,139104932823221),(128,12282388627),(130,102816619479190),(131,136903292018869),(132,9298167903035136335903),(133,41875347331502466345712351286732906521),(134,9335137998015014084814),(136,2292167330180540375683442506514464),(138,215),(139,1008909129190473792),(142,2515308503280075556285756197109812),(143,9298276035065321783474),(147,98967859093676),(149,105563720744993),(150,554661821994100195746759786551),(151,6825732207019830026272),(154,1121499123834855559),(158,1616840100485316630),(160,1008911880251703329),(163,16376414429),(164,10551947467966604615705),(165,15034073246),(169,129204361732241),(170,8855495628299160699055),(172,12214255649),(175,136904970092725),(177,1008911882130751521),(178,1008911879848984609),(182,8892389113699075784879),(184,129206442164396),(187,65288156192370657376477319),(189,12550799535),(190,129661463581753731118129226),(191,8301971678659351814280),(194,842273747176202390),(196,15975668589031089176608),(197,134155586945236),(198,136903694672053),(199,1044962122311057582),(200,124807120519325),(201,138551015743612),(202,194621209395299),(205,873796743799586950),(206,124804368777350),(208,1035930730981941422),(209,873793445264703622),(210,873797843311214726),(212,842272097908801692),(213,1121530463406276790),(214,12081029292),(216,9150296695278270079001),(219,10201571352),(225,9150643533479788576943),(227,129205569806511),(229,106390084357094681826557981),(230,12483493912),(232,132502896615563),(236,616566985868110791848290877585),(238,1058472368484507787),(239,9187523502581048852632),(241,1917111),(242,9335137998013805789329),(244,5111711971772808855189187672096916),(245,96722736381154319414001696),(246,103367622153040725921095702),(250,11437526309087280939033),(254,139104932823213),(256,401447),(264,1135043460707287218),(265,8671014676764995207368),(268,1099002566376079540),(269,36574175493948582075613232),(272,12618117929805699014681),(278,16980517037),(279,134702322122872),(285,11806956639300933394464),(287,139103388999858),(288,12081045675),(289,16913465539),(290,12550840499),(291,136903292051637),(292,12081029259),(295,1139539913844646069),(296,837769598330101906),(297,26296534905579584641818650),(301,123157114863769),(302,1040434330609311919),(306,1008889883777048600),(309,136903090692231),(310,134702456807590),(313,1139547610694869174),(322,1445770385861312544),(323,1851573),(324,1117015858930720855),(326,1121528813870252205),(327,1139547610694828214),(329,129204697268383),(330,37783396393906147640672288),(331,85770296369245),(335,134156191064274),(336,103674059843938439719043142),(337,100617461899414),(339,76169411027718040785748122),(341,73752739939530917873901651),(342,12282405043),(345,1135002771931127839),(346,76473450479720851091865772),(348,15827743312240104103961),(349,71031291795387182184800286),(350,102816619511962),(351,14362771628),(353,102816082665617),(357,5030631862444421202007187568058398),(359,13892272158),(360,6899911046515867869335),(361,6715326464903554187289),(374,16980582573),(375,12081004703),(379,9335137998015013961908),(380,139104932790453),(386,255044967790932804960025493521),(387,1720501),(389,102816619380886),(397,8671010163818981802118),(398,869297543963721884),(399,8265006135117924728865),(400,1271282688770091462077457424766480533688680471),(402,136355549569126),(404,869297544634531894),(407,129208187412646),(409,1117025214175879373),(410,9298276029016866521177),(411,12081004711),(413,3579060206902842753046),(423,8671014676764995264718),(433,6040436766),(438,6678473543791827665040),(440,1085496717980852429),(442,75264524556531677361733805),(443,9150643509288452178040),(448,113263389532298),(453,11678245017),(456,16376283314),(457,129207784546474),(458,1058459174210756781),(461,1116998272919207993),(462,1062978719844016334),(463,129207784546445),(464,11677589535),(466,1058459174210764975),(468,102815746965651),(473,1008893188419747873),(474,15100788766),(477,131956495212575),(482,12987070831177367224352),(483,12886425664),(484,8634098644228005576842),(487,234),(490,710614156725252678529719926816),(492,16644915320),(512,1058470171138973835),(514,1917121),(525,101167352160422),(533,102264380407942),(534,106115422871725),(541,122408203798455938494070850),(548,12081004634),(552,1022419930287661190),(553,5030631862445970836599073125040158),(560,1058470169796796589),(561,136903694655641),(566,12550791341),(571,1058467422225785007),(579,9150449853955188408377),(580,138553498763357),(582,963870381855465495),(584,12953305118),(585,136905372786861),(586,2515266406971510306941989988876316),(592,1753174),(595,15436562534),(606,12986944724889504055321),(622,15704719384),(623,15705358563),(624,206716307021912),(671,9298122867041077305433),(672,15237447501882203758617),(673,29319661219450040407744537),(683,4612122915974116999197),(684,108202661326189092844003375),(686,1134986279256711215),(687,26296202859679909463449626),(701,31435871654542306642878486),(703,1819518576525467666),(704,12550856883),(707,8486511197881273352294),(716,36574286124867380379582496),(728,1135043461982617780),(736,12618009843414642122777),(740,13825949774),(746,12987052816778924843040),(752,102816686727334),(753,15705006261),(754,36573585126071831024295968),(755,36573216146142265327476761),(757,1058470170803527819),(761,15705006237),(762,1825580289944514897476308764278790),(766,1135020365459718175),(767,3449143),(770,3547439),(771,8597191663976556691608),(772,9150670557827942711496),(773,3514649),(774,3547417),(775,16107651184),(776,75264635291046463315312792),(779,16980402363),(783,3514655),(785,139103925919808),(786,14942313105852063088706),(787,1135020364116910111),(790,1916992),(794,9335169526511208620205),(800,3547447),(803,3579078226246335963158),(807,3547457),(839,9150666047630171045977),(841,9150593984536695742522),(848,11437787536557365993494),(860,1072180897788982561040507330582),(871,126455515504777),(877,9150670557827942441133),(890,98967590469656),(896,106115020226720),(908,2064618),(920,864793393640513569),(923,8486466157489234174016),(941,79170877644831),(951,1080977166776877137),(952,1116992773347090489),(956,571996609764109550677863374870),(961,3383607),(963,1008889887535603799),(965,1896081970556502072),(969,138550546104444),(976,138548666392600),(978,1058448728716075162),(981,1085496716772614289),(982,16912678936),(983,12618009843415447429145),(1007,16926990787607296603275286),(1115,3383655),(1117,3383583),(1120,9150621011627119288416),(1128,3449209),(1138,4464580488031405129753),(1140,3088743),(1142,1135020366399242287),(1143,3481959),(1147,3547423),(1149,129205167055014),(1154,11806425149669892284448),(1168,132506923163821),(1174,3514721),(1179,1008892636516057146),(1181,1134987379708313724),(1182,16912613392),(1188,2810143),(1190,3383639),(1191,544988887400325145),(1195,9150593972441799458873),(1202,1062978718233223343),(1207,29319698112943136233275424),(1212,1917114),(1214,1022417731398590602),(1228,15772237997),(1233,1693488165703065656),(1240,13872496542762075086873),(1246,129205167063215),(1252,1433773),(1254,1085494518957596873),(1261,122105197422654854925770786),(1263,13872496542762007986201),(1265,8486326530506415587462),(1268,299615645461891771489036132384),(1270,29319698112917294823981078),(1280,596758433233301074223644999712),(1286,2064570),(1287,10551929440923711389721),(1292,139104597278893),(1293,132505111371949),(1296,29319698144468883111936022),(1306,1544765462205054998),(1310,2398328948755641090070),(1312,1396214294534086678),(1317,26599578080272879938953242),(1319,122408351372412926619615298),(1325,132502896590993),(1327,188570606698528),(1331,119311374639250),(1340,1058470171071824010),(1345,12483739702),(1346,10551929453568162258970),(1349,13208413754460270772294),(1355,1040455772629491847),(1368,571996609764109550677930729494),(1372,132506721837229),(1402,113260302041135),(1406,12617969311018801094687),(1408,16913268832),(1409,138552290271310),(1412,16913317990),(1415,16913006656),(1430,102816283992218),(1441,1139539913509036205),(1445,36574175471427282584936465),(1452,127005338452103),(1456,123709286932626),(1461,130303873360038),(1464,16912728094),(1469,1139543212648267957),(1472,12483543070),(1475,15704768542),(1480,1117015867252736089),(1482,114912791191690),(1491,1058472916629209118),(1495,554662729721712285920464666768),(1497,12987016787981637378080),(1505,9298194954321929101383),(1518,132503701938349),(1526,136903694680245),(1528,106115422732318),(1529,15033909344),(1537,136903225057464),(1543,15235227820),(1544,1121521114201645228),(1575,14362820694),(1581,1441218407722131481),(1597,299615645461932311582263738393),(1623,1441218405574565920),(1624,16913465464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2084754 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x15e45686a10421 0x14640ea83930131 0x6ac0c7817101ee 0xce415c4099817e) (w 0x22b402b87790c7e 0x20dc05f82870132 0x2dc13a8719141a 0x1d8c29f84b503fe)) (q (w 0x39425c88610212 0x2b453c405790e6 0x15640e4823909a6 0x1904477809704fe) (w 0xa44339866f0c0a 0x2f0c049810b0b82 0x12d442680571132 0x1d8c38c800b101a))) (q (q (w 0x21cc07284b90212 0x218405b8275141a 0x2f0c15085c08017 0x2c3b180b5096a) (w 0x2834439886100be 0x62202bc8990e32 0xb644068299029e 0x52427c873d035e)) (q (w 0x19cc33788f711de 0x17f204bca0d10e6 0x91c3c983a50446 0x109c11083eb115a) (w 0x2dc38c8a0d012e 0x21341598bc31132 0x220c25784ad0ec6 0x1c6426980bf00ae)))) (q (q (q (w 0xafa02bc11510c2 0x25e08a828708c2 0x220c25784ad11d9 0x15c04b87b50016) (w 0x2e38c8a0d022a 0x2fc19789a30141 0x9f411c81af079e 0x15e2ff88d104f6)) (q (w 0x2dea031c2ad00c5 0x4d40034099821a 0xafc6078bec815f 0xf3c04b89bd03e6) (w 0x303c07f40e58966 0xb8c09d813f004e 0x25c1bb80a511f6 0x3941ec88ad0e26))) (q (q (w 0x10fc21b80450b9a 0x13bc25984a10882 0x3c044829e804f 0x2262e6822e801f) (w 0x2840c58065069d 0x25c02c81c30112 0x10fc41984b5017e 0x225c1ec84b30942)) (q (w 0x9c25984a1087e 0x5b405982ee80b3 0x12d413980bf009e 0x2261ca82ee80cb) (w 0xf3c032870d08c6 0x10dc220802700b2 0x9e25984a1096a 0x4f202cc4b50111))))) (q (q (q (q (w 0x2dc13084f30556 0x1c2426985c50a16 0x118c0af808103be 0x12cc25084af0f8a) (w 0x19443c834100b2 0xf3c25984a1095e 0x226257801a80b3 0x38434583850875)) (q (w 0x16c29384d3032a 0x30c11f8b008143 0xe7c0c5807b017a 0x12d41ce80e10662) (w 0x54c0b784b3095e 0x11dc2f8833480f7 0x16dc5f985cd0b22 0x230454588b70d6e))) (q (q (w 0x1a3a052c8791102 0x12bc25980a5019e 0xe044b28bf2817b 0x77443c8341017a) (w 0x12d4050807b017e 0x2e4444084a110ea 0x1a3a03dc4b3095e 0x296c1a0820f0436)) (q (w 0x2fc29688790412 0x12bc44084b309a6 0x25c5f940a18a7a 0x22403d80a1017b) (w 0x1ee25984a1095e 0x28625780bd0111 0x2f625781db17e5 0xcac05286090d1d)))) (q (q (q (w 0x12bc2598b950702 0x2f429b40a5896a 0x12bc43c8341014a 0x1a3c10f821a814b) (w 0x14f42e683350a8e 0x77443c8341014a 0x1b8c05084d3017e 0x22044ab808900f6)) (q (w 0x9c3ff843700b2 0xec25984a1095e 0x15ec28581de804f 0x1ffc14c88790682) (w 0x12bc3e28709016e 0x6a02cc4b30942 0x145443e804500e6 0x354172800a80e7))) (q (q (w 0x193c48280450b9a 0x85c03982990d5e 0x1640ef851510fa 0x10dc3e287ff0e12) (w 0x2e442508787016a 0x12cc25780270716 0x1eb430b828e80b3 0x2e443c38045079e)) (q (w 0x12cc2508441095e 0x9e013838b00b2 0x12d407584b51605 0x20f421f84b51096) (w 0x12bc25a8437004e 0x1122013c4b30942 0x1c1c00b84631392 0x218c21f844110e2)))))) (q (q (q (q (q (w 0x12bc25984a1004e 0xb8415f4027886e 0xbda02cc11505ba 0x40c05840738132) (w 0x276c05a407b950a 0xf3a044c30303d6 0x6ec0694099817e 0x2960d981f48143)) (q (w 0x2c608a802f096d 0x12fc1e282590239 0xd54468867d0b72 0x27b42af861b1176) (w 0x2f60608a851496 0x125200fc05b003d 0x16c31240c380b6 0x34e02d8a4e819f))) (q (q (w 0xc82070c05b0be9 0x16c03440e580b6 0x1a603582bc80b7 0xd2020c1370081) (w 0x29c0254035895e 0x1ae13586268097 0x41c158809f14cd 0x64c095409f831a)) (q (w 0x5a075c0a7026e 0xb143c981f3137a 0x12e43f980a704d2 0x2d44e4805c81ef) (w 0x220a02ec7f300fa 0x1d8c07b807d895e 0x130202ec3cf00ba 0xebc0ba88830912)))) (q (q (q (w 0x1b3c2ae807900ea 0x21344de8105016a 0x48449d826b01ae 0x1a415e8581015a) (w 0x283c08a886080eb 0x22ec49680750ec6 0xbfc02386450c9a 0xaf40fd81f30206)) (q (w 0x7e4053880d03aa 0x2ac03589e280eb 0x684148805d147a 0x29c4068581058e) (w 0x11c1e7406b816a 0x7ec153810300d6 0x16040d382e103de 0xd40a5406b814e))) (q (q (w 0x9c416e839100de 0x1604053828b0f26 0x1e4134879280f3 0x5ea035c13700d6) (w 0x22ec3228301041e 0xb4415e81030272 0x20342c0828b0156 0xf3a035c06b014e)) (q (w 0xadc3c9871500ea 0x1ac148805d0562 0x253c456406b858e 0x2cb438a8489009a) (w 0xdc09f80cb00b2 0x20342c085e10516 0x220c08a8055014e 0xf24082404d895e))))) (q (q (q (q (w 0x1d40918121027e 0xadc6088715165a 0x154026829100ba 0x1d8c2c082c7022a) (w 0x59c441404d80d6 0xc2c0658715095e 0x3ac3b180a7101a 0x58403e405d809a)) (q (w 0x1d8c02e811b0e7a 0x29c406804d01d6 0xc4016404d941a 0xcb45b08390805b) (w 0x8d4120860904da 0x2bd202ec001014e 0x14b4057805d02fe 0x15401a806903aa))) (q (q (w 0x9401487190b02 0x12bc0188005014e 0x7fc00484ab0002 0xd2002c4ad005a) (w 0x24053830b0092 0x23ec0514005800a 0x2400280b50372 0x21400c80e0800b)) (q (w 0x2ca00cc03901d2 0xb6439640259686 0xb605f818e8053 0x1e003800d0029) (w 0x3610582410419 0x16a00ac73117e5 0x24b425e4039836a 0x29041c84049875e)))) (q (q (q (w 0x166434385910c82 0x3245c8405b897e 0x454384853f022a 0xbe450c86f480bb) (w 0x45403f8b9080d3 0x1d630b814680d7 0x17421b806900d6 0x4545c887090a7e)) (q (w 0x32403a405d836e 0x1e608a84a080d3 0x2a202ec05d0882 0x218c035802100d2) (w 0x45402e8b91086e 0x1a61348bec80bb 0x32c2035c06100b9 0x174018806b088a))) (q (q (w 0x1f602c803480d7 0x2cb2042c07f00d5 0x15401a82bf08a2 0x29c002818d0b02) (w 0x2c3ea4005822a 0xc4054c5cd0147 0x1d6a002c0050157 0x1a410482bf0446)) (q (w 0xf3c03380b503b6 0x12b408a80051076 0x10dc035808516e2 0x1eb402e84af0062) (w 0x30a002c05d0062 0x124326405d8712 0x1262a38caf1402 0xcda033c0630589))))))) (q (q (q (q (q (q (w 0xb8c06c810500c6 0x17340f18861015a 0x313c42785810162 0x75c0234063822a) (w 0x93c18d83370a9e 0xf1a001c003022a 0x11e02280a70552 0x20c05a80a10855)) (q (w 0xc039860f012a 0x12d42e481e3017e 0x7c23a896e8007 0x2804269801f875e) (w 0x31ec307854700e6 0x1f9400184a70682 0x78c2ed85c90eda 0x29c02383c7096a))) (q (q (w 0x14058804500c6 0xebc0728a20808f 0x31ec30785471402 0x78c00184a70682) (w 0x20ec3fe87e10552 0x18c05380470efa 0xec05884b5008a 0xda001ca0d000a)) (q (w 0x2b405f897d00ce 0x160405381e3008f 0x11a031c11500aa 0x45402a8581014e) (w 0x2c40318002808f 0x1a1c3278c5a8007 0x151c50083af097a 0xaa402140638552)))) (q (q (q (w 0xfac06e829e8087 0x253a033c2a90bce 0x1d4a035c2a9052a 0x21445f98043008e) (w 0x29c3ff8881022a 0xe001801b0006 0x642041c0a702c5 0x2d404180550586)) (q (w 0x2e40b2811501f2 0x62a02ac0a70282 0x45405f8213065a 0x20c0014085896a) (w 0xb74596831e8107 0x2e404185810236 0xe05380030282 0x19e08a8067174d))) (q (q (w 0x2394089810f0071 0x37c2868b4b150a 0x21b43be87e107aa 0x2a0c5c0804900be) (w 0xe8c0338587141a 0x11401d814b0176 0xc08a84a10ee2 0x15c33f4039800a)) (q (w 0x183c01f8bb3094e 0x28345418049016e 0x11401c84b50b92 0xc25080050ee2) (w 0xb2451a4039822a 0x186c19c8a850b82 0x2dc05f80570ef2 0x1ae435b403f853a))))) (q (q (q (q (w 0x8a415a40498d7e 0x14343074057845a 0x16ec078805700cf 0x1f8401f85870092) (w 0x1408a849100be 0xfe14e80b7141a 0x129c024c0bf1561 0x2dc2e081ed0672)) (q (w 0xec40674057853a 0x26c4203823d0afe 0x9ec25e84bf09c2 0x190433e86b701ce) (w 0x19cc4a680870c1a 0x12d42e4833b00ae 0x177405b829d007e 0x1141e38a0d1506))) (q (q (w 0x128401d80050072 0xe64bc81150006 0x16c33e83eb0a81 0xd6c08e403f897e) (w 0xf1427089df04be 0x1adc07380e9097e 0x19cc4a6860d0cfa 0x16e05b85c11442)) (q (w 0xb2c22982bb0169 0x27a403d80b48107 0x20c02f886d07aa 0xb7c19c80490b0e) (w 0x2c04380630b82 0x2ec0d8806b05a6 0x454250803b000a 0xc3b88039058e)))) (q (q (q (w 0x2d404a88a480c7 0x20e425809700e6 0xebc45282df03c9 0xc142a181110dda) (w 0x20c05f88970682 0x212c2e680b7115a 0x45425088710fa6 0x2d404a87ce8107)) (q (w 0x25e3df809700e6 0x1f3c2a3801f1401 0x2fc3e5834118f6 0x1efc3ea809709a6) (w 0x128403587690f8e 0x11c44a7401f822a 0xb1c00f80870f5e 0x1408a84a100d6))) (q (q (w 0xce40248868803f 0x2dc04385c103da 0x1ac00f883b0f86 0x1403184b50106) (w 0xb1c08a84a10076 0xf3c00187710072 0x18e5f88746803f 0xeac08f85eb0189)) (q (w 0x2fc02482870692 0x24b40e5801880d7 0x1f7c31f860b0c3e 0x71c05a8093014a) (w 0xb6c439806b0b0e 0x17c3be88190ffa 0x6c4169829d00c6 0x1284002814b0176)))))) (q (q (q (q (q (w 0xe416381150006 0xb6c4564019803e 0x17e438880b0b9a 0x2f0a031c3290f71) (w 0xce4024873705b6 0x18c05b829d00b6 0x16e08a84a10b9a 0xce411c8a350b81)) (q (w 0x2fc02482870422 0x12fa035c29d016e 0x253433e82d9052e 0x21cc035886903da) (w 0x1f0c3fe80b705b6 0x6425a805b1076 0xe400f805f0076 0x45400280030942))) (q (q (w 0x2c3c16c84888033 0x2dc14e803f0c46 0x7c02f85cd00c6 0x1400184a10072) (w 0x1ff201cc019022a 0x7c00c8039080a 0x186c278878a8033 0x12d43a98a850fbe)) (q (w 0x12443c8341107a 0x884211833908f6 0x6c2ed85cd010e 0x1f1405b829d10c6) (w 0xec00280191102 0x6608a80030942 0x11200fc07b0741 0x56c39d880b05b2)))) (q (q (q (w 0x129a01cc01902ce 0x142c04280e300ce 0x1adc4d885bb0b22 0x172402b894d0cfa) (w 0xa745c08a0d096a 0xb6c17280b8807f 0x173401480f28093 0x56c00181590016)) (q (w 0xe401f80490032 0xc2508159000a 0x18b400c8151022a 0x352001c01902ce) (w 0x176c2e68117126e 0x64001886317e6 0x2e05587c28007 0x12bc004804316e1))) (q (q (w 0x2c01880a7161e 0xc03080311962 0x7c4a482208017 0x2dc4584883b0682) (w 0x12bc01880090156 0xac6588275095a 0xc01880610016 0x20340a787628017)) (q (w 0x29c07980198b9a 0xc01884af0016 0xae05580f2803f 0x2dc450681450051) (w 0xac25780310156 0x1c64001800b003e 0x1bea001c0030062 0x191c37885db05ca))))) (q (q (q (q (w 0x1eb400180050e0e 0xbc05d400b8006 0x45438484b70016 0x1eb2005c0030de6) (w 0x2e001800b0062 0xc00580470399 0x7340aa80b4803f 0x2fc0398711012a)) (q (w 0x12bc1328709000a 0x2c25a87030dfa 0xa600f839b0006 0x151c65782851401) (w 0x1c341a081110e22 0x1c1438980050052 0x12bc1328709022a 0x1c1c25a87030dfa))) (q (q (w 0xe6c00186f90016 0xc38387a1003e 0x2c16d81cc8017 0x137400187ad0006) (w 0x2e03f80038006 0x7640778c03175d 0x7e0018115051a 0x27a014c1370161)) (q (w 0x164005402b822a 0x170a014c029006a 0x1a4134840b0c0e 0x20408a807f048e) (w 0xb7403f40398006 0xd60018039006a 0x1dc2ab82e10e59 0x1ff443187c310e6)))) (q (q (q (w 0x1403f82e30212 0xd408a82bf00f2 0x2a014c0030052 0xd415f80290066) (w 0x6bc13e400b822a 0x2e9c5c340298312 0xf3a019c03b0016 0x184201ac003009e)) (q (w 0x3240fe847f025e 0xe60018005022a 0xc00e80bf0035 0x45406480508037) (w 0x142c066401d8006 0x1403280b5005a 0xe4026402d8006 0x8201cc5cd0096))) (q (q (w 0xbbc25780390036 0x7c00e80a88037 0xbbc257801b0582 0xa00dc033006a) (w 0x193c11d401d8926 0x744368bb30d0e 0x12bc4318363000a 0x1dbc01683ce803b)) (q (w 0x74160801f10da 0xbbc00d87fd10c6 0x2c01984af006a 0x2c1da84b68037) (w 0xbb4001401d822a 0xb62e6804c803f 0x7cc4cc8b9506e9 0x1fc2c080ad018e)))))))) (q (q (q (q (q (q (w 0xc08a802b057e 0x80402940339032 0x21b43b7829101b6 0x1fc01980370b02) (w 0xb44348873079e 0x7c5878003000a 0xac15f801b0016 0xb600e8003022a)) (q (w 0x218c010c01f0041 0x74257802d0067 0xc08a802b057e 0x1d4405584b6803b) (w 0x1d407e402d822a 0xd6001808100fe 0x19f404480d3097d 0x25341e7807f0c9e))) (q (q (w 0xa642e0833b0ce6 0x21a43e18341016e 0x17341b1877d10ca 0x1401a8b0f0146) (w 0x6c00e81150942 0xde00182570016 0x218c2e680351105 0x7401684af006e)) (q (w 0x1eac49e40378016 0xc141d7876f079e 0x1f0c1a080b70a86 0x28c2e6836310d2) (w 0x1284002801f161e 0xafc005801b003a 0xafc0198115006e 0x2c01684af006e)))) (q (q (q (w 0xafa002c115003a 0x17343b1801f006a 0x1425a8115059e 0xbcc07a40058016) (w 0x59c010400b863e 0x3cc0158055063e 0x2a200dc003000a 0x1400d80f3006a)) (q (w 0x1407980b90016 0xc425780188017 0x1600280f30016 0xa005c2d700fd) (w 0xafa00cc00500da 0x45400280190016 0xd437a40038006 0x1c1c2e68715003e))) (q (q (w 0xadc12e40038006 0x1c040a981ac800b 0x44003400b844e 0x1e03883b305d6) (w 0x49a008c42d0639 0x8a400cc25b03de 0x6200dc003002e 0x50c00382270e02)) (q (w 0x4a003c003002e 0x106a000c0011436 0x4e00181bb055e 0x1fc200cc08b0005) (w 0x2ae200ec7b7025a 0x94c541401f8a2a 0x23c020802f01da 0x860a58115189e))))) (q (q (q (q (w 0x2a5c4e680d10349 0x2fc007840106e2 0xa63208028801f 0x130c1aa80230119) (w 0x24b42128afd04fa 0x297c24781130f06 0x179451e86450c9a 0x1752011c29b195e)) (q (w 0x19cc3438afd08e6 0x1a4c06080bd0052 0x1f5c3f287f1090e 0x5c01d87e30f6e) (w 0x176c08a8c4f0006 0x100c02e402b8162 0x2bf426185d506aa 0xa43398687084a))) (q (q (w 0x21c4144829b0046 0x218c3e1848d0fc2 0xac3fe877d10ca 0x4546278003002e) (w 0x8605880210252 0x45400c801f057d 0x5403f80208033 0xba450640159702)) (q (w 0xafa010c015003f 0x6c00a402385d6 0x60c005401b8042 0x27b41e186e10c5a) (w 0x176c246828910da 0x313c17d8003002e 0x74020801b000e 0x2fcc08a8015014e)))) (q (q (q (w 0x5408a80210046 0x1e03f80150922 0x2e4bc80bf050d 0x5c00581c312f1) (w 0x2e00384b50006 0x5600180cb0545 0xccc251840d060d 0x6e0058a0d16f6)) (q (w 0x25e400d82f11419 0x4040dc819a8037 0x1b6c121821116d6 0x7617781d10c6a) (w 0x5c506863505e9 0x8600d800b0006 0x5c08a8635057d 0x248414940238006))) (q (q (w 0x24420c81e88053 0x8442d882510136 0xa426f801d0432 0x6c010816b0046) (w 0x2c0038003002e 0x16ec4748a8a8037 0x183c076850d0682 0xf1c02285c9094e)) (q (w 0x742698286803b 0x45400584b5189e 0x1c00a80270036 0xdcc0be8694802b) (w 0xd0426985371516 0x183c01281d30a9e 0x1142e48979094e 0x4546278003002e)))))) (q (q (q (q (w 0x6c0058007096a 0x5400382ef17e6 0xbba005c01f141a 0x1c00b800b1392) (w 0x32003c07f0006 0x6a2005c1bb0026 0x4e16f800d97ba 0x4c121800f079d)) (q (w 0xc00b80070296 0x1c0018017001a 0x2c0aa85e2801b 0x3e0018017000e) (w 0x1c6400382e30351 0x2c0068155001e 0x360018017000e 0xafa007c099050d))) (q (q (w 0x5c003800f17ba 0x17ca009c1150006 0x2c006801302aa 0x2e0038003002e) (w 0x2d640d181210751 0x45419282bf039e 0x4c007824909de 0x2c0038003002e)) (q (w 0x640aa83ce8017 0x1c0018017000a 0x61401e40058016 0xe4404e806f024a) (w 0x91426f82710f4a 0x2e00181a7050e 0x3608a846d057d 0xc00b814b0016)))) (q (q (w 0x5da005c005000e 0x6741b6826f14ce 0x4fc09d820d0722 0x1e940ed82710242) (w 0xa1c12284df015a 0x2c0068003022a 0x140038003002e 0x24001c00700b2)) (q (w 0x1403e8002800b 0x12bc16c8010800f 0x400140098006 0xb5400480b50776) (w 0x2dc40028003000e 0x184af0062 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h7 h59 h61 h84 h94 h95 h109 h119 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2084754 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4072,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u7 Z1135 7),(R u34 Z2119 34),Z3335⟩,⟨⟨Z406,Z4139,Z406,Z406⟩,Z1369,Z2330,Z3761⟩,⟨Z617,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2636,Z3927⟩,⟨Z819,(R Z1900 u109 109),Z2946,Z4000⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4091,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1210,(R (R Z2191 u47 47) u59 59),Z3467⟩,⟨⟨Z486,Z4161,Z486,Z486⟩,Z1407,(R Z2376 u109 109),Z3817⟩,⟨Z656,(R u34 Z1723 34),(R Z2696 u84 84),Z3945⟩,⟨(R u18 (R Z900 u2 2) 18),Z1955,Z2995,Z4023⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4107,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1262,Z2230,Z3579⟩,⟨Z531,(R Z1441 u84 84),(R (R Z2459 u47 47) u64 64),Z3866⟩,⟨(R (R Z771 u71 71) u95 95),Z1763,Z2768,Z3963⟩,⟨(R Z964 u84 84),Z2029,(R (R Z3118 u123 123) u128 128),Z4039⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4123,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u82 Z1316 82),Z2262,Z3683⟩,⟨Z563,(R u94 Z1534 94),(R u34 (R u18 Z2557 18) 34),(R Z3908 u109 109)⟩,⟨Z793,(R u98 Z1828 98),Z2878,Z3979⟩,⟨Z1070,Z2057,(R u61 Z3183 61),(R Z4055 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4076,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u34 Z2137 34),Z3385⟩,⟨⟨(R u1 Z421 1),Z4147,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1389 u95 95) u123 123),Z2339,Z3765⟩,⟨Z621,(R u94 Z1646 94),(R (R Z2646 u119 119) u123 123),Z3931⟩,⟨Z823,(R u34 Z1916 34),(R (R Z2959 u123 123) u125 125),Z4011⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4095,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1217,(R u111 Z2197 111),Z3496⟩,⟨⟨(R Z510 u66 66),Z4165,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1413,(R Z2380 u109 109),Z3829⟩,⟨Z671,(R u98 Z1732 98),(R u61 Z2705 61),Z3949⟩,⟨(R u82 Z912 82),(R u111 Z1986 111),Z3003,Z4027⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4111,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1273,Z2240,Z3616⟩,⟨Z543,(R u61 Z1466 61),(R u111 Z2465 111),Z3895⟩,⟨Z780,Z1791,Z2782,Z3967⟩,⟨Z1023,Z2041,(R u63 (R u61 Z3125 61) 63),Z4043⟩⟩,⟨⟨⟨(R u7 Z323 7),(R Z4127 u109 109),(R u7 Z323 7),(R u7 Z323 7)⟩,(R u94 (R u82 Z1325 82) 94),Z2268,Z3706⟩,⟨Z590,(R u94 Z1539 94),(R u98 (R u82 Z2583 82) 98),Z3914⟩,⟨Z797,(R u98 Z1838 98),(R (R Z2884 u55 55) u64 64),Z3983⟩,⟨(R u18 Z1088 18),Z2063,Z3220,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4080,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1184,(R u98 Z2152 98),Z3449⟩,⟨⟨(R u65 Z440 65),Z4151,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1394,Z2344,Z3787⟩,⟨Z631,(R u34 (R u1 Z1663 1) 34),Z2655,Z3936⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1936 98),Z2965,Z4015⟩⟩,⟨⟨⟨Z185,Z4099,Z185,Z185⟩,Z1224,Z2211,Z3536⟩,⟨Z518,Z1424,(R u127 (R u111 Z2425 111) 127),Z3848⟩,⟨(R u94 Z713 94),(R u98 Z1739 98),Z2745,Z3954⟩,⟨Z934,Z2013,Z3017,Z4031⟩⟩,⟨⟨⟨Z288,Z4115,Z288,Z288⟩,Z1282,Z2253,Z3620⟩,⟨Z548,Z1490,(R Z2487 u128 128),Z3900⟩,⟨Z784,Z1796,Z2789,(R Z3971 u109 109)⟩,⟨Z1052,Z2046,(R u63 (R u61 Z3135 61) 63),Z4047⟩⟩,⟨⟨⟨Z396,(R Z4131 u109 109),Z396,Z396⟩,(R u94 (R u82 Z1332 82) 94),(R u61 Z2282 61),Z3722⟩,⟨Z599,(R u94 Z1545 94),Z2604,Z3918⟩,⟨Z809,Z1850,Z2904,Z3987⟩,⟨(R u82 Z1109 82),Z2076,(R (R Z3224 u125 125) u128 128),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4084 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1192,(R u98 Z2160 98),Z3462⟩,⟨⟨(R u65 Z447 65),Z4157,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1400,Z2369,Z3799⟩,⟨Z645,(R u98 (R u65 Z1689 65) 98),Z2681,Z3941⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1943 98),Z2989,Z4019⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4103,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1235,Z2224,Z3572⟩,⟨Z524,Z1432,Z2435,Z3860⟩,⟨(R (R Z747 u31 31) u47 47),Z1746,(R Z2751 u125 125),Z3958⟩,⟨Z960,Z2020,(R (R Z3094 u59 59) u64 64),Z4035⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4119,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u18 Z1297 18),Z2257,Z3641⟩,⟨Z557,(R u94 Z1529 94),Z2537,Z3904⟩,⟨Z789,(R u34 Z1811 34),Z2801,Z3975⟩,⟨Z1063,Z2053,(R u63 (R u61 Z3139 61) 63),Z4051⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4135,(R Z402 u71 71),(R Z402 u71 71)⟩,(R (R Z1363 u31 31) u59 59),(R u61 Z2293 61),Z3745⟩,⟨Z613,(R u94 Z1552 94),(R (R Z2620 u55 55) u59 59),Z3923⟩,⟨Z814,Z1877,(R (R Z2910 u119 119) u128 128),Z3995⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2100,Z3325,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4073,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2122 34),Z3337⟩,⟨⟨(R u1 Z408 1),Z4140,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1370,Z2331,Z3762⟩,⟨Z618,(R (R Z1631 u31 31) u64 64),(R (R Z2641 u119 119) u123 123),Z3928⟩,⟨Z820,(R Z1903 u109 109),Z2947,Z4004⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4092,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1211,(R (R Z2193 u47 47) u59 59),Z3488⟩,⟨⟨Z488,Z4162,Z488,Z488⟩,Z1410,(R Z2377 u109 109),Z3823⟩,⟨Z658,(R u34 (R Z1729 u2 2) 34),(R Z2697 u84 84),Z3946⟩,⟨(R u82 Z902 82),Z1958,Z2997,(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4108,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1265,Z2231,Z3613⟩,⟨Z539,(R Z1442 u84 84),(R (R Z2460 u47 47) u64 64),Z3874⟩,⟨Z777,Z1778,Z2776,Z3964⟩,⟨(R Z966 u84 84),Z2031,(R (R Z3119 u123 123) u128 128),(R Z4040 u109 109)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4124 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u94 (R u82 Z1319 82) 94),Z2265,Z3684⟩,⟨Z564,(R u94 Z1535 94),(R u34 (R u18 Z2560 18) 34),Z3909⟩,⟨Z794,(R u98 Z1829 98),(R (R Z2880 u55 55) u64 64),Z3980⟩,⟨Z1072,Z2058,(R u61 Z3185 61),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4077,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u98 Z2145 98),Z3437⟩,⟨⟨(R u1 Z423 1),Z4148,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1390 u95 95) u123 123),Z2341,Z3773⟩,⟨Z622,Z1649,Z2647,Z3933⟩,⟨Z826,(R u34 Z1917 34),(R (R Z2960 u123 123) u125 125),Z4012⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4096,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1218,Z2198,Z3506⟩,⟨⟨Z512,Z4166,Z512,Z512⟩,Z1414,(R u127 (R u111 Z2414 111) 127),Z3830⟩,⟨(R Z694 u30 30),(R u98 Z1735 98),(R u61 Z2708 61),Z3950⟩,⟨(R u82 Z914 82),(R u111 Z1995 111),Z3004,Z4028⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4112,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1274,Z2242,Z3617⟩,⟨Z544,(R u94 Z1478 94),(R u111 Z2466 111),Z3896⟩,⟨Z781,Z1792,Z2783,Z3968⟩,⟨Z1038,Z2043,(R u63 (R u61 Z3126 61) 63),Z4044⟩⟩,⟨⟨⟨Z353,(R Z4128 u109 109),Z353,Z353⟩,(R u82 Z1328 82),Z2269,Z3716⟩,⟨Z596,(R u94 Z1540 94),(R u98 (R u82 Z2586 82) 98),Z3915⟩,⟨Z804,(R u98 Z1839 98),Z2897,Z3984⟩,⟨(R u18 Z1089 18),Z2064,(R u94 Z3221 94),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4081,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1187,(R u98 Z2154 98),Z3452⟩,⟨⟨(R u65 Z441 65),Z4152,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1395,Z2345,Z3789⟩,⟨Z632,(R u34 (R u1 Z1666 1) 34),Z2673,Z3938⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),Z2966,Z4016⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4100,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1228,(R u111 Z2214 111),Z3543⟩,⟨Z519,Z1426,(R u127 (R u111 Z2427 111) 127),Z3849⟩,⟨(R u94 Z716 94),(R u98 Z1740 98),(R (R Z2747 u119 119) u125 125),Z3955⟩,⟨Z935,Z2014,Z3071,Z4032⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4116,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1285,Z2254,Z3632⟩,⟨Z550,(R (R Z1499 u95 95) u125 125),Z2488,Z3901⟩,⟨Z785,Z1798,Z2793,Z3972⟩,⟨Z1053,Z2047,(R u63 (R u61 Z3136 61) 63),Z4048⟩⟩,⟨⟨⟨Z399,(R Z4132 u109 109),Z399,Z399⟩,(R u82 Z1334 82),Z2283,Z3724⟩,⟨Z609,(R u94 Z1546 94),(R (R Z2615 u55 55) u59 59),Z3919⟩,⟨Z811,Z1852,(R (R Z2906 u119 119) u128 128),Z3988⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2077,Z3317,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4085,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1197,(R u98 Z2161 98),Z3463⟩,⟨⟨(R u65 Z449 65),Z4158,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1401,Z2371,Z3810⟩,⟨Z647,(R u98 (R u65 Z1692 65) 98),Z2690,Z3942⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1948 98),Z2990,Z4020⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4104 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1238,Z2226,Z3575⟩,⟨Z525,Z1433,Z2446,Z3861⟩,⟨(R u111 Z754 111),Z1751,(R (R Z2752 u119 119) u125 125),Z3959⟩,⟨Z961,Z2021,(R (R Z3096 u59 59) u64 64),Z4036⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4120,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u18 Z1302 18),Z2258,Z3661⟩,⟨Z558,(R u94 Z1530 94),Z2538,Z3905⟩,⟨Z790,(R u34 Z1812 34),Z2805,Z3976⟩,⟨Z1064,Z2054,(R u63 (R u61 Z3140 61) 63),Z4052⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4136,(R Z403 u71 71),(R Z403 u71 71)⟩,(R (R Z1364 u31 31) u59 59),(R u61 Z2295 61),Z3756⟩,⟨Z614,Z1606,Z2623,Z3924⟩,⟨Z815,Z1881,(R Z2911 u128 128),Z3996⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2106,Z3327,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4074,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1156,(R u34 Z2134 34),Z3339⟩,⟨⟨(R u1 Z411 1),Z4144,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1375,Z2332,Z3763⟩,⟨Z619,(R u94 Z1643 94),(R (R Z2642 u119 119) u123 123),Z3929⟩,⟨Z821,Z1905,Z2948,Z4008⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4093,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1212,(R (R Z2195 u47 47) u59 59),Z3491⟩,⟨⟨Z497,Z4163,Z497,Z497⟩,Z1411,(R Z2378 u109 109),Z3826⟩,⟨(R Z666 u109 109),(R u98 Z1730 98),(R Z2699 u84 84),Z3947⟩,⟨(R u82 Z903 82),(R u7 Z1971 7),Z2998,Z4025⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4109,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1268,Z2233,Z3614⟩,⟨Z541,(R Z1446 u84 84),(R u111 Z2462 111),Z3875⟩,⟨Z778,Z1780,Z2778,Z3965⟩,⟨(R Z967 u84 84),Z2033,(R (R Z3120 u123 123) u128 128),Z4041⟩⟩,⟨⟨⟨(R u7 Z318 7),(R Z4125 u109 109),(R u7 Z318 7),(R u7 Z318 7)⟩,(R u82 Z1322 82),Z2266,Z3686⟩,⟨Z565,(R u94 Z1536 94),(R u34 (R u18 Z2561 18) 34),Z3911⟩,⟨Z795,(R u98 Z1836 98),(R (R Z2881 u55 55) u64 64),Z3981⟩,⟨Z1074,Z2059,Z3194,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4078,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 Z2148 98),Z3439⟩,⟨⟨(R u1 Z424 1),Z4149,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1392 u95 95) u123 123),Z2342,Z3774⟩,⟨Z628,(R (R Z1657 u95 95) u128 128),Z2652,Z3934⟩,⟨Z827,(R u34 Z1918 34),(R (R Z2961 u123 123) u125 125),Z4013⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4097,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1222,Z2200,Z3521⟩,⟨⟨Z513,Z4167,Z513,Z513⟩,Z1421,(R u127 (R u111 Z2416 111) 127),Z3831⟩,⟨(R Z695 u30 30),(R u98 Z1736 98),Z2733,(R Z3951 u109 109)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),(R (R Z2007 u71 71) u119 119),Z3007,Z4029⟩⟩,⟨⟨⟨Z247,Z4113,Z247,Z247⟩,Z1277,Z2249,Z3618⟩,⟨Z546,(R u94 Z1479 94),(R u111 Z2470 111),Z3897⟩,⟨Z782,Z1794,Z2787,Z3969⟩,⟨Z1048,Z2044,(R u63 (R u61 Z3127 61) 63),Z4045⟩⟩,⟨⟨⟨(R u7 Z363 7),(R Z4129 u109 109),(R u7 Z363 7),(R u7 Z363 7)⟩,(R u82 Z1329 82),Z2270,Z3719⟩,⟨Z597,(R u94 Z1541 94),(R u98 (R u82 Z2587 82) 98),Z3916⟩,⟨Z805,(R u98 Z1840 98),Z2898,Z3985⟩,⟨(R u82 Z1103 82),Z2065,(R u94 Z3222 94),Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4082,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1190,(R u98 Z2157 98),Z3458⟩,⟨⟨(R u65 Z443 65),Z4154,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1398,Z2354,Z3791⟩,⟨Z634,(R u34 (R u1 Z1668 1) 34),Z2678,Z3939⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1938 98),Z2977,Z4017⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4101,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R Z1230 u84 84),(R Z2220 u123 123),Z3560⟩,⟨Z521,Z1427,(R u127 (R u111 Z2428 111) 127),Z3854⟩,⟨Z719,(R u98 Z1742 98),(R (R Z2748 u119 119) u125 125),Z3956⟩,⟨Z937,Z2016,(R (R Z3092 u59 59) u64 64),Z4033⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4117,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1286,Z2255,Z3635⟩,⟨Z554,(R u94 Z1527 94),Z2513,Z3902⟩,⟨Z786,(R u34 Z1800 34),Z2794,Z3973⟩,⟨Z1058,Z2051,(R u63 (R u61 Z3137 61) 63),Z4049⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4133,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1341,(R u61 Z2284 61),Z3729⟩,⟨Z610,(R u94 Z1547 94),(R (R Z2616 u55 55) u59 59),Z3921⟩,⟨Z812,Z1854,(R (R Z2907 u119 119) u128 128),Z3992⟩,⟨(R u82 Z1114 82),Z2089,Z3321,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4086,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1200,(R u98 Z2163 98),Z3464⟩,⟨⟨(R u65 Z450 65),Z4159,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1404,Z2374,Z3813⟩,⟨Z650,(R u98 (R u65 Z1694 65) 98),Z2694,Z3943⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1949 98),Z2992,Z4021⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4105,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1247,Z2228,Z3577⟩,⟨Z529,Z1436,(R (R Z2456 u47 47) u64 64),Z3863⟩,⟨(R u111 Z757 111),Z1752,Z2753,Z3960⟩,⟨Z962,Z2025,Z3112,Z4037⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4121,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u18 Z1303 18),Z2259,Z3670⟩,⟨Z560,(R u94 Z1532 94),Z2539,Z3906⟩,⟨Z791,(R u98 Z1826 98),Z2859,Z3977⟩,⟨Z1065,Z2055,Z3177,Z4053⟩⟩,⟨⟨⟨(R Z404 u71 71),Z4137,(R Z404 u71 71),(R Z404 u71 71)⟩,(R (R Z1366 u31 31) u59 59),(R Z2298 u47 47),Z3758⟩,⟨Z615,(R (R (R Z1628 u30 30) u31 31) u64 64),Z2624,Z3925⟩,⟨Z816,Z1888,Z2912,(R Z3997 u109 109)⟩,⟨(R u82 Z1121 82),(R Z2112 u109 109),Z3328,(R Z4069 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4075,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2135 34),Z3341⟩,⟨⟨(R u1 Z414 1),Z4146,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1381,Z2333,Z3764⟩,⟨Z620,(R u94 Z1644 94),(R (R Z2645 u119 119) u123 123),(R Z3930 u109 109)⟩,⟨Z822,(R u34 Z1911 34),Z2958,Z4010⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4094,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1216,(R (R Z2196 u47 47) u59 59),Z3495⟩,⟨⟨Z498,Z4164,Z498,Z498⟩,Z1412,(R Z2379 u109 109),Z3828⟩,⟨(R Z670 u109 109),(R u98 Z1731 98),Z2700,Z3948⟩,⟨(R u82 Z910 82),(R (R Z1979 u47 47) u55 55),Z3001,Z4026⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4110,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1271,Z2235,Z3615⟩,⟨Z542,Z1447,(R u111 Z2463 111),Z3881⟩,⟨Z779,Z1782,Z2781,Z3966⟩,⟨(R u18 Z981 18),Z2040,(R (R Z3122 u123 123) u128 128),Z4042⟩⟩,⟨⟨⟨(R u7 Z320 7),(R Z4126 u109 109),(R u7 Z320 7),(R u7 Z320 7)⟩,(R u82 Z1323 82),Z2267,Z3691⟩,⟨Z588,(R u94 Z1538 94),(R u98 (R u82 Z2577 82) 98),Z3913⟩,⟨Z796,(R u98 Z1837 98),(R (R Z2883 u55 55) u64 64),Z3982⟩,⟨Z1076,Z2060,(R (R Z3203 u30 30) u64 64),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4079,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1182,(R u98 Z2151 98),Z3445⟩,⟨⟨(R u65 Z434 65),Z4150,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1393 u95 95) u123 123),Z2343,Z3784⟩,⟨Z630,Z1659,Z2653,Z3935⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1932 98),(R (R Z2964 u123 123) u125 125),Z4014⟩⟩,⟨⟨⟨Z172,Z4098,Z172,Z172⟩,Z1223,(R u111 Z2209 111),Z3525⟩,⟨Z517,Z1423,(R u127 (R u111 Z2418 111) 127),Z3832⟩,⟨(R u94 Z700 94),(R u98 Z1737 98),Z2736,Z3952⟩,⟨Z917,Z2011,Z3016,Z4030⟩⟩,⟨⟨⟨Z287,(R Z4114 u109 109),Z287,Z287⟩,Z1280,Z2252,Z3619⟩,⟨Z547,(R u94 Z1481 94),Z2472,Z3899⟩,⟨Z783,Z1795,Z2788,Z3970⟩,⟨Z1051,Z2045,(R u63 (R u61 Z3128 61) 63),Z4046⟩⟩,⟨⟨⟨Z395,(R Z4130 u109 109),Z395,Z395⟩,(R u94 (R u82 Z1331 82) 94),Z2271,Z3721⟩,⟨Z598,(R u94 Z1542 94),Z2594,Z3917⟩,⟨Z808,(R u98 Z1841 98),Z2901,Z3986⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2068,(R u94 Z3223 94),Z4062⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4083 u109 109),Z88,Z88⟩,Z1191,(R u98 Z2158 98),Z3460⟩,⟨⟨(R u65 Z446 65),Z4156,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1399,Z2367,Z3792⟩,⟨Z643,(R u34 (R u1 Z1669 1) 34),Z2679,Z3940⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1942 98),Z2978,Z4018⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4102,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1234 u84 84),Z2223,Z3561⟩,⟨Z522,Z1430,(R u111 (R Z2430 u109 109) 111),Z3858⟩,⟨Z724,(R u98 (R Z1745 u66 66) 98),(R (R Z2750 u119 119) u125 125),Z3957⟩,⟨Z938,Z2019,(R (R Z3093 u59 59) u64 64),Z4034⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4118,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1288,Z2256,Z3639⟩,⟨Z555,(R u94 Z1528 94),Z2525,Z3903⟩,⟨Z787,(R u34 Z1810 34),Z2795,Z3974⟩,⟨Z1059,Z2052,(R u63 (R u61 Z3138 61) 63),Z4050⟩⟩,⟨⟨⟨(R Z401 u71 71),Z4134,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1349,(R u61 Z2286 61),Z3733⟩,⟨Z612,(R u94 Z1548 94),(R (R Z2619 u55 55) u59 59),Z3922⟩,⟨Z813,Z1867,(R (R Z2909 u119 119) u128 128),Z3994⟩,⟨(R u82 Z1115 82),Z2093,Z3323,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4090,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1202,Z2170,Z3465⟩,⟨⟨(R u65 Z452 65),Z4160,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1406,Z2375,Z3816⟩,⟨Z652,(R u98 (R u65 Z1695 65) 98),(R Z2695 u84 84),Z3944⟩,⟨(R u18 Z890 18),(R u98 Z1950 98),Z2994,Z4022⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4106,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1260,Z2229,Z3578⟩,⟨Z530,Z1439,(R (R Z2458 u47 47) u64 64),Z3864⟩,⟨(R u111 Z763 111),Z1754,Z2767,Z3962⟩,⟨Z963,Z2028,Z3117,Z4038⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4122,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u18 Z1308 18),Z2261,Z3680⟩,⟨Z561,(R u94 Z1533 94),(R u34 (R u18 Z2551 18) 34),Z3907⟩,⟨Z792,(R u98 Z1827 98),Z2875,Z3978⟩,⟨Z1069,Z2056,(R u61 Z3182 61),Z4054⟩⟩,⟨⟨⟨Z405,Z4138,Z405,Z405⟩,(R (R Z1367 u31 31) u59 59),Z2329,Z3760⟩,⟨Z616,(R (R (R Z1629 u30 30) u31 31) u64 64),Z2630,Z3926⟩,⟨Z818,Z1894,(R u61 Z2919 61),(R Z3998 u109 109)⟩,⟨Z1129,Z2117,Z3333,Z4070⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
