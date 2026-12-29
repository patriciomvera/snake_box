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
private def s2576215 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 113262180548666) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100617059377319) (lf 123709085556881) (lf 3260675)) (node (node (lf 7674638256168252833928) (lf 15033172058) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607913) (lf 136904298930391) (lf 3490127)) (node (lf 101715094462601) (lf 136901614280857) (lf 860261) (lf 123154966773776)) (node (lf 53328528793617) (lf 118211393167559) (lf 1657386792527724592) (lf 138549069316126))) (node (node (node (lf 11208417415) (lf 12885639232) (lf 11208417415) (lf 11208417415)) (lf 15637815465) (lf 963886882651390098) (lf 3522841)) (node (node (lf 7748434236364146507923) (lf 138553498501216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6863008549520194945170) (lf 6241869899) (lf 3539297)) (node (lf 50029725442067) (lf 12953542813) (lf 15504007335) (lf 113259898847256)) (node (lf 88521357598865) (lf 14027399305) (lf 2007157) (lf 1335386))) (node (node (node (lf 1138699) (lf 15033983072) (lf 1138699) (lf 1138699)) (lf 7315234859) (lf 16443482325) (lf 3162411)) (node (node (lf 47832447000599) (lf 136355146301546) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 139103322218709) (lf 3441009)) (node (lf 837755303000948874) (lf 1581121) (lf 7315742819) (lf 105563585773596)) (node (lf 7084274890716363292816) (lf 6241787981) (lf 1693419988130136120) (lf 105564793733166))) (node (node (node (lf 5301854225) (lf 15369617486) (lf 5301854225) (lf 5301854225)) (lf 62125695688749) (lf 118211594469526) (lf 3408193)) (node (lf 118208171532435) (lf 31339772715033) (lf 1585320401323032608) (lf 3416479)) (node (lf 88521357615255) (lf 1859779) (lf 8855504637150434525356) (lf 95668115193886)) (node (lf 1482915) (lf 14027448519) (lf 942139) (lf 105565330604086)))) (node (node (node (node (lf 1597575) (lf 12483076154) (lf 1597575) (lf 1597575)) (lf 100617059360903) (lf 132505178546321) (lf 3350935)) (node (node (lf 5570224147) (lf 15704342618) (lf 5570224147) (lf 5570224147)) (lf 8855301943827497320616) (lf 136903762043033) (lf 3424599)) (node (lf 6789122479188201341064) (lf 136901614182553) (lf 1908965) (lf 133050571571216)) (node (lf 53328528777241) (lf 127008023044231) (lf 1990771) (lf 12215148598))) (node (node (node (lf 9740205152083120300038) (lf 128655746220096) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1400875) (lf 6241820755) (lf 3440927)) (node (node (lf 99516339658901) (lf 16107044965) (lf 99516339658901) (lf 99516339658901)) (lf 3557187605) (lf 12765561280206010400794) (lf 3342691)) (node (lf 50029859659787) (lf 12550774941) (lf 66527500755017) (lf 15369175064)) (node (lf 123705863954577) (lf 8560262142083443769480) (lf 136905641320629) (lf 15436374118))) (node (node (node (lf 10403029131) (lf 15704342595) (lf 10403029131) (lf 10403029131)) (lf 1450157) (lf 1540279456911474758) (lf 3506479)) (node (node (lf 47832446984199) (lf 138554572243056) (lf 47832446984199) (lf 47832446984199)) (lf 1396146124410372118) (lf 139103322218653) (lf 3539313)) (node (lf 121506840682651) (lf 1441187618644951072) (lf 15772246187) (lf 117658213859356)) (node (lf 352291) (lf 13758980237) (lf 136904835801273) (lf 117659421818926))) (node (node (node (lf 3154370567) (lf 133054732320846) (lf 3154370567) (lf 3154370567)) (lf 62125695688721) (lf 53332287348761) (lf 3522881)) (node (lf 118209782210711) (lf 66524816023577) (lf 123709823844560) (lf 86871082516496)) (node (lf 10738720922) (lf 1679555) (lf 1974479) (lf 10603749406)) (node (lf 1482925) (lf 53331750412361) (lf 2072701) (lf 117659958689846)))) (node (node (node (node (lf 1335443) (lf 131953878499386) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 1728595) (lf 3547567)) (node (node (lf 10403094675) (lf 16912449626) (lf 10403094675) (lf 10403094675)) (lf 92487031319405306755432466) (lf 136904298930377) (lf 3359067)) (node (lf 7969822190145161576584) (lf 1531963) (lf 1612345848116297798) (lf 86871619387416)) (node (lf 35736342700049) (lf 5436416071) (lf 134706483716307) (lf 12886237248))) (node (node (node (lf 92919001325703) (lf 138551351017536) (lf 92919001325703) (lf 92919001325703)) (lf 102815948431499) (lf 7852433429) (lf 3178789)) (node (node (lf 954862087519273109) (lf 16913309820) (lf 954862087519273109) (lf 954862087519273109)) (lf 1482931) (lf 68725987057755) (lf 3506535)) (node (lf 102815008792731) (lf 16980123829) (lf 136904835915945) (lf 133051108442136)) (node (lf 123705863938201) (lf 99740291233316286277107722) (lf 139104933028021) (lf 16107462768))) (node (node (node (lf 909820593553113227) (lf 16241942642) (lf 909820593553113227) (lf 909820593553113227)) (lf 15906218125) (lf 119311441748167) (lf 3326259)) (node (lf 118207768879251) (lf 101167352135846) (lf 1008927826794610844) (lf 3252619)) (node (lf 10805813397) (lf 1597507) (lf 68727060930605) (lf 126454307012636)) (node (lf 1400995) (lf 14832738445) (lf 136904768684216) (lf 15369355310))) (node (node (node (lf 9961593097067841011718) (lf 123159664394326) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 106114751783085) (lf 66526426865689) (lf 3293509)) (node (lf 7896026202252887867526) (lf 106115288719529) (lf 1013430876934635680) (lf 100065222246416)) (node (lf 18144022470681) (lf 1876169) (lf 1925295) (lf 10603937822)) (node (lf 1368103) (lf 62128917192721) (lf 16980549869) (lf 126456051843126)))) (node (node (node (node (lf 188423) (lf 12885450816) (lf 188423) (lf 188423)) (lf 11342766217) (lf 102158438020455122562727954) (lf 3244303)) (node (node (lf 14161207443) (lf 128657893703776) (lf 14161207443) (lf 14161207443)) (lf 102816619585683) (lf 8265118743802991411352) (lf 3440993)) (node (lf 17044376608779) (lf 12550758555) (lf 15638257891) (lf 102264782405656)) (node (lf 88521357631641) (lf 15638012103) (lf 134156727894194) (lf 13825761358))) (node (node (node (lf 110512261177481) (lf 14362894422) (lf 110512261177481) (lf 110512261177481)) (lf 129205167022219) (lf 14295916693) (lf 3162407)) (node (node (lf 30238650343447) (lf 136354877866086) (lf 30238650343447) (lf 30238650343447)) (lf 12416622741) (lf 68725718605853) (lf 3309933)) (node (lf 102815008776331) (lf 16979959965) (lf 136904835670185) (lf 10940022812)) (node (lf 106113677861009) (lf 1053955576127045770) (lf 2039929) (lf 16912449571))) (node (node (node (lf 918828892453707914) (lf 16913031292) (lf 918828892453707914) (lf 918828892453707914)) (lf 11745452199) (lf 118761685926086) (lf 3506487)) (node (lf 100615582834823) (lf 1515577) (lf 1843297) (lf 3473785)) (node (lf 14832345229) (lf 811075) (lf 139104127639757) (lf 136349911810076)) (node (lf 434221) (lf 44535523139655) (lf 1024091) (lf 133052584837166))) (node (node (node (lf 936836693155217544) (lf 131955757547606) (lf 936836693155217544) (lf 936836693155217544)) (lf 106114751766673) (lf 123709622509781) (lf 3342667)) (node (lf 84628054252200188107210772) (lf 136901614297257) (lf 8634112179769926238370) (lf 13087408144)) (node (lf 18144022437905) (lf 1026937276964864194) (lf 1080992568866095278) (lf 128653464518686)) (node (lf 56628540137479) (lf 114912858284177) (lf 3162371) (lf 138550679928886))))) (node (node (node (node (node (lf 1138823) (lf 117660227125306) (lf 1138823) (lf 1138823)) (lf 100616656707719) (lf 132505178579089) (lf 3285391)) (node (node (lf 1812111379) (lf 827482) (lf 1812111379) (lf 1812111379)) (lf 132503030800529) (lf 123709622509721) (lf 3539279)) (node (lf 119307817394325) (lf 106115288604825) (lf 893029) (lf 126453501706256)) (node (lf 53330676293663) (lf 127008023060679) (lf 1657386792259289136) (lf 11677319203))) (node (node (node (lf 13355901063) (lf 123158187999296) (lf 13355901063) (lf 13355901063)) (lf 12416524425) (lf 1089987672217763986) (lf 3391773)) (node (node (lf 15944596496403) (lf 15436914790) (lf 15944596496403) (lf 15944596496403)) (lf 8929043885775664726162) (lf 6241869851) (lf 3162467)) (node (lf 32437539397643) (lf 16980123835) (lf 1044962122311188646) (lf 117657945423896)) (node (lf 106113677910169) (lf 15638143177) (lf 112434676543674628493180980) (lf 15033172003))) (node (node (node (lf 221195) (lf 1876163) (lf 221195) (lf 221195)) (lf 7315267629) (lf 14832803989) (lf 3244331)) (node (node (lf 30238650327059) (lf 138554169589866) (lf 30238650327059) (lf 30238650327059)) (lf 1396146674501828646) (lf 123709890928797) (lf 3457393)) (node (lf 1286173) (lf 175926222979120) (lf 7315742795) (lf 10469531676)) (node (lf 8265006124671624773784) (lf 7315628109) (lf 1693419987324829752) (lf 11677491246))) (node (node (node (lf 5301985297) (lf 126457662455886) (lf 5301985297) (lf 5301985297)) (lf 35737416622121) (lf 1777753) (lf 3440961)) (node (lf 118209782145171) (lf 66524279136281) (lf 1585320401054597152) (lf 3383707)) (node (lf 87971601793174) (lf 696397) (lf 9298226494919463764140) (lf 100066161770526)) (node (lf 1417385) (lf 114363102478534) (lf 876635) (lf 12214362166)))) (node (node (node (node (lf 1204363) (lf 15369453626) (lf 1204363) (lf 1204363)) (lf 127005875364007) (lf 132506252353681) (lf 3449251)) (node (node (lf 3422773267) (lf 16107044954) (lf 3422773267) (lf 3422773267)) (lf 8855234388183685070992) (lf 136904298930389) (lf 3473751)) (node (lf 7969714099905612644488) (lf 7084382990303170461848) (lf 1941733) (lf 136349106503696)) (node (lf 35736342732817) (lf 8486430125394151096454) (lf 7852679267) (lf 12482723875))) (node (node (node (lf 9740205152083657170950) (lf 131954281152576) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 90068884532266470469812234) (lf 7852433491) (lf 3473695)) (node (node (lf 117108525703317) (lf 16108003440) (lf 117108525703317) (lf 117108525703317)) (lf 7852171315) (lf 1810525) (lf 3359079)) (node (lf 50031738740763) (lf 16980074669) (lf 66528037642313) (lf 126454038577176)) (node (lf 123708011454623) (lf 1663051) (lf 139104664576213) (lf 15704342563))) (node (node (node (lf 13624254603) (lf 15705071722) (lf 13624254603) (lf 13624254603)) (lf 11879686285) (lf 1540279456911474710) (lf 3522863)) (node (node (lf 84023517438318590189256710) (lf 136355683172466) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101717107957911) (lf 139103053717661) (lf 3178869)) (node (lf 10537361557) (lf 12953526449) (lf 1062978719843958954) (lf 10469720092)) (node (lf 417827) (lf 14832771277) (lf 136905574121688) (lf 11677679662))) (node (node (node (lf 5301854215) (lf 136353267253326) (lf 5301854215) (lf 5301854215)) (lf 62126769446957) (lf 66526426882121) (lf 3547567)) (node (lf 118209782145159) (lf 106115288719541) (lf 123709823844512) (lf 9663963152)) (node (lf 10738720918) (lf 1745091) (lf 1974447) (lf 13087522846)) (node (lf 1876141) (lf 62128917192783) (lf 8389566573) (lf 12214550582)))) (node (node (node (node (lf 1597587) (lf 133053390143546) (lf 1597587) (lf 1597587)) (lf 3825606697) (lf 50033618231379) (lf 3178761)) (node (node (lf 12013707411) (lf 15033213024) (lf 12013707411) (lf 12013707411)) (lf 102816619602099) (lf 123709622395033) (lf 3539291)) (node (lf 7969822190145161560200) (lf 3959840811) (lf 1612345848116297766) (lf 10939990040)) (node (lf 53328528744465) (lf 7047159881) (lf 134706483585203) (lf 1335363))) (node (node (node (lf 110511187370119) (lf 13825065027) (lf 110511187370119) (lf 110511187370119)) (lf 129205167038635) (lf 14564368595) (lf 3227941)) (node (node (lf 1237015) (lf 128658296356966) (lf 1237015) (lf 1237015)) (lf 12148170901) (lf 53332555816989) (lf 3539303)) (node (lf 102814874558611) (lf 12953428125) (lf 136905372803273) (lf 136349643374616)) (node (lf 106113677893777) (lf 129206375243915) (lf 9150688575524852891828) (lf 16241680498))) (node (node (node (lf 95117487743115) (lf 16643981379) (lf 95117487743115) (lf 95117487743115)) (lf 1433647) (lf 119311441748119) (lf 3359031)) (node (lf 87421443301511) (lf 101167352135830) (lf 1135030266232471708) (lf 3375481)) (node (lf 14832378013) (lf 581699) (lf 110016824868412175078228012) (lf 128653330300956)) (node (lf 1466531) (lf 15906480269) (lf 1121530463204868280) (lf 126455514972206))) (node (node (node (lf 1187857) (lf 15369683030) (lf 1187857) (lf 1187857)) (lf 106114751783081) (lf 66526963769417) (lf 3342661)) (node (lf 1253401) (lf 106115288719513) (lf 1859683) (lf 102264245534736)) (node (lf 18144022470673) (lf 1745101) (lf 1892559) (lf 123155906297886)) (node (lf 30239724216359) (lf 123709085573325) (lf 16980549853) (lf 128655075131446)))) (node (node (node (node (lf 319495) (lf 13087801408) (lf 319495) (lf 319495)) (lf 15637749927) (lf 133605092925651) (lf 3457297)) (node (node (lf 12013756563) (lf 131956428636256) (lf 12013756563) (lf 12013756563)) (lf 133603213631667) (lf 9150562459341049888920) (lf 3473761)) (node (lf 32437673631771) (lf 102816283967642) (lf 128108608643239) (lf 105563317338136)) (node (lf 88521357631633) (lf 13490512009) (lf 134156727763122) (lf 14362001443))) (node (node (node (lf 110512261243017) (lf 737347) (lf 110512261243017) (lf 110512261243017)) (lf 6862972516324592599178) (lf 14832836821) (lf 3211559)) (node (node (lf 47830836387863) (lf 138553901154406) (lf 47830836387863) (lf 47830836387863)) (lf 16443187381) (lf 53332555767837) (lf 3342701)) (node (lf 711654513434574986) (lf 864793395117523100) (lf 8855486620552901755048) (lf 95667980976156)) (node (lf 123705863905425) (lf 1679437) (lf 66528306077753) (lf 16912769148))) (node (node (node (lf 3154255883) (lf 117661569302606) (lf 3154255883) (lf 3154255883)) (lf 96768768688294) (lf 972895731106496662) (lf 3522871)) (node (lf 118207768879239) (lf 31339772813337) (lf 53332555800609) (lf 3539321)) (node (lf 8117288054694580748428) (lf 1630403) (lf 139104127639725) (lf 138548935098396)) (node (lf 10773348927599370633250) (lf 5436465223) (lf 1024059) (lf 136351119769646))) (node (node (node (lf 936845489248239752) (lf 133055269191766) (lf 936845489248239752) (lf 936845489248239752)) (lf 132504104607917) (lf 136903762043093) (lf 3359055)) (node (lf 84628054252200188107210760) (lf 136901614297241) (lf 8929260084949279064226) (lf 113259361976336)) (node (lf 35736342749209) (lf 1630279) (lf 1974385) (lf 131951999451166)) (node (lf 88858040197222780681601030) (lf 132506252353743) (lf 3187075) (lf 105565599039546))))) (node (node (node (node (node (lf 1204359) (lf 12482986042) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 132506252353737) (lf 3293443)) (node (node (lf 3422724115) (lf 1876058) (lf 3422724115) (lf 3422724115)) (lf 132504104607889) (lf 136903762043081) (lf 3342675)) (node (lf 119309428007061) (lf 136902151184553) (lf 958565) (lf 128652524994576)) (node (lf 18143888220177) (lf 118210990497927) (lf 132507057856721) (lf 11678277678))) (node (node (node (lf 13356032135) (lf 15369502784) (lf 13356032135) (lf 13356032135)) (lf 15637881001) (lf 1744981) (lf 3522845)) (node (node (lf 29139004497941) (lf 15704342629) (lf 29139004497941) (lf 29139004497941)) (lf 8929061900174174208146) (lf 6107586635) (lf 3228003)) (node (lf 50029725442059) (lf 12550840477) (lf 1908841) (lf 10201284632)) (node (lf 123705863954585) (lf 14564270217) (lf 139104933028083) (lf 15033720928))) (node (node (node (lf 352267) (lf 15435874371) (lf 352267) (lf 352267)) (lf 7315234829) (lf 1761367) (lf 3309867)) (node (node (lf 47832446984211) (lf 133057014022256) (lf 47832446984211) (lf 47832446984211)) (lf 1396146674501828630) (lf 139103322218701) (lf 3482023)) (node (lf 10478164982626875818004) (lf 175926222979104) (lf 15906726115) (lf 13087506460)) (node (lf 8265006124671490523280) (lf 14027432139) (lf 136905641238713) (lf 13087653934))) (node (node (node (lf 3154370571) (lf 128656685744206) (lf 3154370571) (lf 3154370571)) (lf 35737416622097) (lf 66526426882133) (lf 3473729)) (node (lf 100615985488007) (lf 35737953542169) (lf 123709890961617) (lf 83572547584016)) (node (lf 87971601793174) (lf 11953940565911115726914) (lf 1974507) (lf 102265185058846)) (node (lf 1482921) (lf 1712209) (lf 876603) (lf 13087719478)))) (node (node (node (node (lf 1335435) (lf 126456320278586) (lf 1335435) (lf 1335435)) (lf 127005875298439) (lf 8855446076609906966728) (lf 3482023)) (node (node (lf 5570453523) (lf 16241279066) (lf 5570453523) (lf 5570453523)) (lf 1466419) (lf 123709622493337) (lf 3490135)) (node (lf 7969822190145161576596) (lf 9150449853405433594024) (lf 2007269) (lf 138548129792016)) (node (lf 53328528777233) (lf 8486466154191170060422) (lf 7852679219) (lf 12483584058))) (node (node (node (lf 84122371432583) (lf 133053792796736) (lf 84122371432583) (lf 84122371432583)) (lf 102816082665643) (lf 6241853525) (lf 3490079)) (node (node (lf 954862087250813074) (lf 16242221170) (lf 954862087250813074) (lf 954862087250813074)) (lf 7852204085) (lf 53332555817045) (lf 3424615)) (node (lf 87421711769747) (lf 16980074653) (lf 136905372803303) (lf 128653061865496)) (node (lf 88521223381137) (lf 50033081294923) (lf 139104664576181) (lf 15704809578))) (node (node (node (lf 13624369291) (lf 16107044931) (lf 13624369291) (lf 13624369291)) (lf 1417357) (lf 1540279456911376406) (lf 3277107)) (node (node (lf 87421443301523) (lf 138554706460786) (lf 87421443301523) (lf 87421443301523)) (lf 101717107859607) (lf 139103053652125) (lf 3309941)) (node (lf 10537361549) (lf 12953526433) (lf 1941613) (lf 123155772080156)) (node (lf 811043) (lf 15906513101) (lf 136905574121656) (lf 123156980039726))) (node (node (node (lf 5301985287) (lf 138552290541646) (lf 5301985287) (lf 5301985287)) (lf 62126769446953) (lf 66526426882073) (lf 3178821)) (node (lf 6715326495144419672198) (lf 101717107974297) (lf 123709823778976) (lf 10939924496)) (node (lf 10671571094) (lf 1679561) (lf 1925351) (lf 113260301500446)) (node (lf 1876149) (lf 53331750412305) (lf 8389566557) (lf 123157516910646)))) (node (node (node (node (lf 873787397950750854) (lf 136351925076026) (lf 873787397950750854) (lf 873787397950750854)) (lf 11879653543) (lf 47834460741651) (lf 3260681)) (node (node (lf 10403111059) (lf 15369764960) (lf 10403111059) (lf 10403111059)) (lf 133602945179827) (lf 136904298930329) (lf 3318163)) (node (lf 1269787) (lf 12550824107) (lf 1612345848116068390) (lf 95667712540696)) (node (lf 53330676293657) (lf 14027399367) (lf 133605898215603) (lf 1597603))) (node (node (node (lf 92919001391241) (lf 13826023502) (lf 92919001391241) (lf 92919001391241)) (lf 102816082649227) (lf 14832804051) (lf 3260709)) (node (node (lf 17044108140563) (lf 131956831289446) (lf 17044108140563) (lf 17044108140563)) (lf 16443154611) (lf 51133398294557) (lf 3178861)) (node (lf 102814874558603) (lf 16980123821) (lf 136905372803241) (lf 138548666662936)) (node (lf 123705863938193) (lf 927853687049044106) (lf 9298262528114529304756) (lf 16643981347))) (node (node (node (lf 95118293082253) (lf 16644595832) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 119311441649815) (lf 3424567)) (node (lf 100615985504407) (lf 101167352037526) (lf 1135030266232406172) (lf 3424633)) (node (lf 121506572181645) (lf 614467) (lf 139104396091627) (lf 131951865233436)) (node (lf 1859747) (lf 8707854109071898132620) (lf 1024115) (lf 128654538260526))) (node (node (node (lf 82209907429036952849055752) (lf 126458199326806) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751783057) (lf 66526963769369) (lf 3162443)) (node (lf 48929945346069) (lf 136902151184567) (lf 106994141370980030466244642) (lf 105562780467216)) (node (lf 35736342749213) (lf 1876173) (lf 1892527) (lf 15369224222)) (node (lf 30239724199943) (lf 114912858316945) (lf 16980484317) (lf 131953610063926)))) (node (node (node (node (lf 11208302727) (lf 113262583201856) (lf 11208302727) (lf 11208302727)) (lf 12416589993) (lf 118211795902611) (lf 3162391)) (node (node (lf 14161240211) (lf 133055940280416) (lf 14161240211) (lf 14161240211)) (lf 133602945163411) (lf 9150593986187708924056) (lf 3490145)) (node (lf 50029859676187) (lf 12953542837) (lf 15638257831) (lf 10201096216)) (node (lf 106113677910173) (lf 14564335817) (lf 1099011914909499570) (lf 14362632278))) (node (node (node (lf 900812294115631238) (lf 1597530) (lf 900812294115631238) (lf 900812294115631238)) (lf 8633859947400709554314) (lf 16443449557) (lf 3309863)) (node (node (lf 30238247673863) (lf 131957099724906) (lf 30238247673863) (lf 30238247673863)) (lf 1482901) (lf 53332555702301) (lf 3285391)) (node (lf 837756402579759250) (lf 1135009372759752860) (lf 9150634525732254580904) (lf 100066027552796)) (node (lf 123708011454617) (lf 6241755211) (lf 1693419988130267224) (lf 100067235512366))) (node (node (node (lf 3154255879) (lf 13825163342) (lf 3154255879) (lf 3154255879)) (lf 1450033) (lf 118761685926038) (lf 3350935)) (node (lf 118209782161559) (lf 35737953558553) (lf 1585320401323098192) (lf 3187075)) (node (lf 1302559) (lf 1663171) (lf 139104396091597) (lf 10603487262)) (node (lf 1384611) (lf 5302214727) (lf 942187) (lf 138550143057966))) (node (node (node (lf 936845490254913676) (lf 136353804124246) (lf 936845490254913676) (lf 936845490254913676)) (lf 132503030833297) (lf 119311441764505) (lf 3440975)) (node (lf 101715631349911) (lf 106115288703129) (lf 8929278099347788546210) (lf 117657408552976)) (node (lf 53328528793625) (lf 56630687948871) (lf 1657386792527921232) (lf 133051511095326)) (node (lf 88859811084653856798556166) (lf 123709085573265) (lf 3195139) (lf 12482797626))))) (node (node (node (node (node (lf 1335431) (lf 123157785346106) (lf 1335431) (lf 1335431)) (lf 127004935774343) (lf 123709085524113) (lf 3326211)) (node (node (lf 3422740499) (lf 15435874394) (lf 3422740499) (lf 3422740499)) (lf 7084346957107568115856) (lf 119311441666201) (lf 3359063)) (node (lf 119309428072601) (lf 136902151184537) (lf 1876195) (lf 131951059927056)) (node (lf 35736342732825) (lf 118211393151111) (lf 1085497268139327664) (lf 12214255651))) (node (node (node (lf 891803995751907463) (lf 126456722931776) (lf 891803995751907463) (lf 891803995751907463)) (lf 15637749897) (lf 5973385299) (lf 3359007)) (node (node (lf 86321931657363) (lf 15705350250) (lf 86321931657363) (lf 86321931657363)) (lf 3825639475) (lf 6107586587) (lf 3309923)) (node (lf 50029859659795) (lf 16980074677) (lf 66528037642343) (lf 123155503644696)) (node (lf 106113677910161) (lf 15638012041) (lf 136905641320661) (lf 1876131))) (node (node (node (lf 614411) (lf 15436636262) (lf 614411) (lf 614411)) (lf 1417387) (lf 48934106587207) (lf 3359023)) (node (node (lf 47832447049751) (lf 136355548954736) (lf 47832447049751) (lf 47832447049751)) (lf 1396146674501730326) (lf 123709890863261) (lf 3506545)) (node (lf 10805813403) (lf 175926222913568) (lf 15772442795) (lf 113260167282716)) (node (lf 319523) (lf 14832738507) (lf 136905641107641) (lf 113261375242286))) (node (node (node (lf 5301985291) (lf 131955220676686) (lf 5301985291) (lf 5301985291)) (lf 62126769446959) (lf 66526963769431) (lf 3506497)) (node (lf 118208171532423) (lf 35737953443865) (lf 123709890961569) (lf 85771570872336)) (node (lf 87971601793174) (lf 1646787) (lf 1974503) (lf 105563719991326)) (node (lf 1876137) (lf 62127843434573) (lf 745531) (lf 113261912113206)))) (node (node (node (node (lf 1597579) (lf 128655343566906) (lf 1597579) (lf 1597579)) (lf 8486285992611741450374) (lf 8855378520966094717072) (lf 3514795)) (node (node (lf 10134659219) (lf 16643981402) (lf 10134659219) (lf 10134659219)) (lf 32439284424723) (lf 136903762026649) (lf 3539287)) (node (lf 7969822186296669536392) (lf 9150449853405299277976) (lf 1892455) (lf 85772107743256)) (node (lf 53330676293661) (lf 1646665) (lf 7718330451) (lf 12885426211))) (node (node (node (lf 110510650499207) (lf 136352327729216) (lf 110510650499207) (lf 110510650499207)) (lf 96218878664843) (lf 7852466261) (lf 3522847)) (node (node (lf 954862087519248530) (lf 16644874360) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416622771) (lf 53332555817037) (lf 3457383)) (node (lf 87421711769739) (lf 12953493661) (lf 136904835915977) (lf 131951596797976)) (node (lf 106113677893785) (lf 58829979639883) (lf 139104933028053) (lf 16107044899))) (node (node (node (lf 13624500363) (lf 16107724912) (lf 13624500363) (lf 13624500363)) (lf 1941677) (lf 1540278906820018198) (lf 3309875)) (node (node (lf 100615582834835) (lf 138555109113976) (lf 100615582834835) (lf 100615582834835)) (lf 828762948696850582) (lf 1135030266232471756) (lf 3342709)) (node (lf 14832345243) (lf 106115221553312) (lf 68727060930667) (lf 15369207836)) (node (lf 1368227) (lf 15906611405) (lf 136905573990584) (lf 11677769774))) (node (node (node (lf 5301985311) (lf 14362034262) (lf 5301985311) (lf 5301985311)) (lf 62126769446929) (lf 66526963769429) (lf 3227973)) (node (lf 7895918115861830975622) (lf 136901614297269) (lf 123709555343520) (lf 95667175669776)) (node (lf 1318945) (lf 1745097) (lf 1925327) (lf 117658348077086)) (node (lf 1026919682631073954) (lf 62127843434513) (lf 139104664527069) (lf 15369420854)))) (node (node (node (node (lf 1105927) (lf 138550948364346) (lf 1105927) (lf 1105927)) (lf 12416524455) (lf 63228026216531) (lf 3326217)) (node (node (lf 12013723795) (lf 126458870415456) (lf 12013723795) (lf 12013723795)) (lf 133603213615283) (lf 136903761928345) (lf 3375457)) (node (lf 17044376608787) (lf 12550824091) (lf 1612345298024710182) (lf 100065759117336)) (node (lf 53330676293649) (lf 14564270279) (lf 134156727894226) (lf 13825064995))) (node (node (node (lf 110511187435657) (lf 14362001475) (lf 110511187435657) (lf 110511187435657)) (lf 129205167055019) (lf 16443416787) (lf 3326245)) (node (node (lf 30238247673875) (lf 133056342933606) (lf 30238247673875) (lf 30238247673875)) (lf 1515701) (lf 51133398229021) (lf 3244397)) (node (lf 102815008776339) (lf 16980123805) (lf 132506789159081) (lf 86871887822876)) (node (lf 123708011454621) (lf 1053954476615417994) (lf 9298276040562678857908) (lf 16644333688))) (node (node (node (lf 112710479126669) (lf 16912449603) (lf 112710479126669) (lf 112710479126669)) (lf 1360113478899417126) (lf 118211661586583) (lf 3473719)) (node (lf 118208171548823) (lf 100617260679318) (lf 1135028616360984732) (lf 3449251)) (node (lf 14832345237) (lf 680003) (lf 132507057873101) (lf 133051376877596)) (node (lf 434217) (lf 1695823) (lf 1024107) (lf 131953073193006))) (node (node (node (lf 792721505079361672) (lf 128657222615126) (lf 792721505079361672) (lf 792721505079361672)) (lf 132504104607919) (lf 66526426767385) (lf 3244363)) (node (lf 84626873552489231146975240) (lf 101717107875993) (lf 133606435250403) (lf 9664225296)) (node (lf 53328528793629) (lf 1876181) (lf 1695919) (lf 126454441230366)) (node (lf 56628540203047) (lf 123709085573321) (lf 139104597410012) (lf 136351656640566)))) (node (node (node (node (lf 13355786375) (lf 117660629778496) (lf 13355786375) (lf 13355786375)) (lf 11879653513) (lf 133605092909203) (lf 3424537)) (node (node (lf 14161436819) (lf 136354475212896) (lf 14161436819) (lf 14161436819)) (lf 133603213598867) (lf 6241869907) (lf 3514795)) (node (lf 32437539397651) (lf 12953542829) (lf 15504007367) (lf 13087473688)) (node (lf 123705863954589) (lf 15638077641) (lf 133605831098546) (lf 737315))) (node (node (node (lf 900812294652502150) (lf 15033172035) (lf 900812294652502150) (lf 900812294652502150)) (lf 8633913990596238000266) (lf 14564368533) (lf 3326247)) (node (node (lf 47830433718279) (lf 133056611369066) (lf 47830433718279) (lf 47830433718279)) (lf 2007221) (lf 68725987057693) (lf 3375473)) (node (lf 837756402579759242) (lf 1135012671294636188) (lf 1925227) (lf 102265050841116)) (node (lf 123708011454609) (lf 7315497035) (lf 1693419988130267192) (lf 102266258800686))) (node (node (node (lf 3154370577) (lf 123159127523406) (lf 3154370577) (lf 3154370577)) (lf 35737416622125) (lf 118761685827734) (lf 3375425)) (node (lf 100615985488019) (lf 66524816023607) (lf 1585320401323098144) (lf 3219847)) (node (lf 1288047087694594070) (lf 1728707) (lf 139104396091565) (lf 10940039198)) (node (lf 1417379) (lf 1504246261309063238) (lf 942171) (lf 102266795671606))) (node (node (node (lf 936845490254913672) (lf 138552827412566) (lf 936845490254913672) (lf 936845490254913672)) (lf 106114751733905) (lf 123709622509769) (lf 3457359)) (node (lf 119307817394327) (lf 136902151184565) (lf 827491) (lf 9664413712)) (node (lf 35736342749201) (lf 56630151012359) (lf 1657386792527921200) (lf 136350046027806)) (node (lf 88859811120682653817520134) (lf 132506252353741) (lf 3227907) (lf 13087752250))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f02468c5030aa5 0x1bd2469c26904de 0x234e46986ef04ce 0xde246ac3eb07bd) (w 0x234c2c148d7873a 0x236e37186aa91b3 0x1b8c31348dd8cbe 0x57c470c65f11bf)) (q (w 0x225c293889e91c7 0x239e23a872a91cb 0x1b8c32f48e98a4e 0x57c470834691d7) (w 0x226c23a872e91db 0x4ac0af48ef918e 0x16fc30686d891e3 0x184433448f38d5e))) (q (q (w 0x225a47ac3490cd3 0x1b52473c8b911ce 0x23e633188f78dae 0x1b5c36048fb8b7e) (w 0x23fe2c188fd8daa 0x191a480c48706f1 0x1b5c34c49038dc6 0x138c483c6d5120b)) (q (w 0x242e29385bc9213 0x1b4a486c8df0d2d 0x1b8c34b490f8dc6 0x244e46d86d29223) (w 0x2456293890b0a22 0x245e45a83f10e05 0x191a48cc60d0d5d 0x243c329464791d6)))) (q (q (q (w 0x23ce479851291d7 0x1afa487c3c511ad 0xfe41bc491b8dc6 0x184431743f587ea) (w 0x247636886b687f3 0x247e0ed85530c66 0xd942a9891d0cdd 0x24760fb82568cdf)) (q (w 0xd22490c29b05a5 0x12cc3aa492384ce 0x34c0b549259116 0x24a606d845e924f) (w 0x24ae2f185e51009 0x1c0246cc52711b1 0x1d22496c18302fe 0x21bc39184b30332))) (q (q (w 0x138c270846708ea 0xa7c00a492f82de 0x3a40b6493183a6 0x24d616f82c29267) (w 0x117a49bc2bb0b6d 0x1aaa49cc395073a 0xa8249dc57d1236 0x6ac0b5493d855e)) (q (w 0x250624485d0927f 0x13ba4a1c5a50b35 0x14cc2e549458926 0x252606b816a928f) (w 0x524a5c0d702cd 0x1a724a6c8390f3a 0x2546333894f8d3e 0x174a33fc6c50cfd))))) (q (q (q (q (w 0x14344578307092a 0xa041a745d38a12 0x255620284ee92a7 0x1952340c69f0d01) (w 0x243427046558c16 0x1a46371869092af 0x256640285d9102d 0x1e8641e87a10029)) (q (w 0x256e4028133026a 0x25763dd88590029 0x1e4640d87910029 0x1e963d288410029) (w 0x1e363ff878d0029 0xde24afc12d025e 0x13bc26284c107ee 0xfcc276496189d6))) (q (q (w 0x124c2468379098a 0x13041bc496392c2 0x11f44804965898a 0x22144b1885c9203) (w 0x7b419d4967907a 0x2c09e496983d6 0x15dc3e0413d827e 0xfcc1bc413f903a)) (q (w 0x1e9e3d3801492d7 0x17024b6c6e30ca5 0x25b432f496f91f2 0x19624b9c2c712e3) (w 0x18b4163860f8c1e 0x142c28685f68c5b 0x25de36b868892eb 0x25ee22689798c52)))) (q (q (q (w 0x1b4c4bec6e30d0d 0x260632a862892ff 0x1e263f287890029 0x260e17980d50211) (w 0x21f2308c6110c95 0x192e40f87e905be 0x1fb43f484670fed 0x261e4be8696930b)) (q (w 0x227a4c4c21b03dd 0x262e3f6882305be 0x7ba4c6c13902d1 0x22c43dd87dd04e2) (w 0xa44301864c931f 0x9cc3ee46038c6a 0x1e740f74635931e 0x19b41b2479d90e6))) (q (q (w 0x22c43dd81ee931f 0x76c30486368f77 0x18de343844c8c13 0x264609b80cd02cd) (w 0x26224c9c5a50b9d 0x173c2e8850d0b52 0x14342cc4989839e 0xd1a4cbc507132b)) (q (w 0x74c16b499992a2 0x4dc3d0499b839e 0x4e40b6499d8272 0xd6c1af8460933f) (w 0x268e074816a9343 0x19ea4d2c5a50b31 0x26a634b89a78dc6 0x172a4d5c6ad0a29)))))) (q (q (q (q (q (w 0x182c4d549ad8b4a 0xafc11081ee8c17 0x26ae12485cf0ba2 0x26ac0e781d305a1) (w 0xd3c2dc84950ba6 0x2ba2e9c2f3037a 0x55e15e844302ae 0x22221c6c35b0719)) (q (w 0x24ae495880f0bce 0x444275808f02ad 0x4f402841578226 0x4f636b867c80a3) (w 0xaf4048814b015d 0x260c0ab8167087e 0x24617981bd01aa 0x520abc5270a29))) (q (q (w 0x524c1c7850f8a 0x524cdc9a11336 0x2ba3ccc8350f32 0x14342cb42b38566) (w 0x107422e48358a0e 0x73c10749ab88fa 0x142428685cc935f 0x33c14c82d29363)) (q (w 0x26d630686c29367 0x26de3e484670fb5 0x1d3445084b91101 0x26e647e85c28973) (w 0x59a4ddc2650691 0xc324dec0d70332 0xa1a4dfc1e303d2 0xd7c22d4287843a)))) (q (q (q (w 0x7dc44349c186b6 0x8941d449c38fd6 0x158e2858562938b 0x271e18d82470479) (w 0x24e4c6dd0bf1 0x5a22fcc5fb0bf2 0x23ac2e1419d833a 0xb7c39945fb858e)) (q (w 0xb7c3e048eb85ba 0xb8c2e049cb8f7a 0x273e06f816c939b 0x13ea4e8c1f70a2d) (w 0x195a27dc1d50a0e 0xb7c1a446578c1a 0x275629385c293a7 0x199248dc91b0cf5))) (q (q (w 0x16842fb460d8c1a 0x183630686c293af 0x1d9a361c5550bed 0x25c416249d985be) (w 0x275a4eec34513b7 0x17c38049df8a9a 0x1aba4f1c77313c3 0x9fc03b46578cae)) (q (w 0x27960fb82c28d5f 0x19d24f3c5250a21 0x6ac0b346758dba 0x27ae1fd84e893d3) (w 0x27b63eb82650e0d 0x27b24f7c25304ce 0x25f435f49ed91a6 0x27ce171882e93e3))))) (q (q (q (q (w 0x27d623f838108bd 0x6a44fbc0630de9 0x27ee2a7858093f3 0x11824fec6d70d59) (w 0xde24ffc021004a 0x18c40e4a018876 0x11e423f83789407 0x281e2488378940b)) (q (w 0xde2504c1e3061d 0x11b42e04a0b886a 0x283e4b686be941b 0x195e28a8657058d) (w 0x14ea508c2af0615 0x284e2e585cf044a 0x26ba4b5c3f712d5 0x285e1698a15842e))) (q (q (w 0x1c4c00a4a1985ae 0xf8422c47138e3e 0xadc1a743e189de 0x287636085829437) (w 0x1f413f803f00f1 0x44e4866c943f 0x15c427c49c986ca 0xafc2db4a218aea)) (q (w 0xc8426b4a238be6 0x10d42754a258646 0x77400a4a2788ba 0x1016202837883bb) (w 0xb5a514c4f30b31 0xf2c2754a2b8536 0xdcc24d8a2d89de 0x25449f4a2f86da)))) (q (q (q (w 0x243c2754a3182d2 0xa6c18d4a3389da 0x28de124834e946b 0x28e6276839d09d5) (w 0x1c5251dc43d0bed 0x5a251ec7bd05ba 0x15dc4e34a3f8352 0x141c27c49c78ade)) (q (w 0x79c01c837889f3 0x29064cc84de8073 0x134e269837309a9 0x1b1a26ac3f109c5) (w 0x2cc0b64a438d3e 0x24a64808928948b 0xb7c3ed84951325 0x62c4ee82d9147a))) (q (q (w 0xcb43de87c10e76 0x1bbc146829b0646 0x1f6411c8a3f0636 0x1f742f187d50bbe) (w 0x2642523ca450bb2 0x12142e54a49834a 0x8942e74a4b8a72 0x25c41a44a4d8b96)) (q (w 0x76a527c2c512e3 0x180e155858d0c06 0x222a528c5e71115 0xf4403d4a538bc6) (w 0x25e42254a558796 0x243426f497982be 0x2ec0af4a5782be 0x296e14d859e94b3))))))) (q (q (q (q (q (q (w 0x29760df840109d9 0x13c2a489c70771 0x13dc2cb43b98636 0x271e4b783448a93) (w 0x13a427581b5081d 0x138a52fc37306de 0xde2530c44d130e 0x281a531c493091a)) (q (w 0xffc2024a078916 0x243648684e2880b 0x170a532c11b02bd 0x242629384751212) (w 0x299e37281730e1d 0x1a72534c1a102d5 0xa6c2cc4a439486 0x29b6098816894d7))) (q (q (w 0x1efa537c5d90f95 0x17643ee4a718bce 0x58a53ac5ab14e7 0x26a41ef4a778342) (w 0x183c34649a989c6 0x184377460f858a 0x29ee32f834494f3 0x57c313c6270dc6)) (q (w 0x29e60dd8a7894fb 0x137a4c0c9810589 0x112a482c689120a 0x18bc343815f094e) (w 0x1a8434b866b0dc6 0x18be486815e894f 0x57a486c3eb0af9 0x28d24bdc0c712f6)))) (q (q (q (w 0xfa42714a7f8472 0x2a0614d8a7087d3 0x1f72541c27f069d 0xcb439d4a8594de) (w 0x12c425987dd150f 0x18de37186369513 0x2a2e10182f705a9 0x1f02339c67306c9)) (q (w 0x37438a4a8d85d2 0x2a461f284e8951f 0x149c28889130b85 0x194a549c7d30fae) (w 0x60c16284df1222 0x194e3de87c11396 0x172a488c93b0a21 0x15142cb493b8b0a))) (q (q (w 0x149c1f58910952b 0x1a3634f868c952f 0x24c254aca751529 0x6a42074a998472) (w 0x2a6e2b284eb09d2 0x103a54aca950f95 0x159427484eb0376 0x2a7e0dd84ee953b)) (q (w 0x1bbc550c0610ec1 0x1f1c27581bb034a 0x242c47e857c9547 0x23f63e987d70a4e) (w 0x1a84552c6690689 0x2aa60b78168954f 0x1c5232dc66b0cb5 0x8c22e4aa39546))))) (q (q (q (q (w 0xfac47e4aab88b2 0x290c26e48fd8fae 0xc5c0b64aad8afa 0xf940b784ec955f) (w 0x1afc314857d02be 0x1a1c34486e30dae 0x118c2368aa28d13 0x2ac632d82c89547)) (q (w 0x2ace555838b08b1 0x174255ac46308b1 0xfac2c04ab785f2 0x2aee2ac8a729573) (w 0x1f443e28a9506f2 0x2af62408a12952b 0x26ba55fc48109d1 0xb441698ac18042))) (q (q (w 0xb4c0f28ac09587 0x2a543e54ac185a2 0x2b1621b8a12952b 0x1f4455d83790866) (w 0x1122563ca950f8a 0xfac1be857d13e2 0x2b262b787c693e3 0x106c3e489b713e2)) (q (w 0x1f6c2938abb06f2 0x1f143e887d7158e 0x1f4c54a84110a9a 0x57a4f8c5650f9a) (w 0x27c43e54abb818e 0xf3c1e684e893e3 0x2b2e2ac8a84958f 0x2b2c1bc8a071589)))) (q (q (q (w 0x1f443e28a9513e2 0x10d449d84e8958b 0x155c1bc8a07086e 0x2a543e287d1158a) (w 0x1b74336455793e2 0x1122336c3650d46 0x11b405d811d0d12 0x1d8438a873b06fa)) (q (w 0x2a6c54e8a5f0f8e 0xde43eb85270ade 0x1f2c3e487d10f8a 0xde420d8433086a) (w 0x15343e287d11596 0x1f6c4f88a950822 0x155e2b287d30aae 0x168c33886950d99))) (q (q (w 0x149c288468986ca 0x27c617882d09277 0x166254ac09905a5 0x155a54dc5a9052a) (w 0x169453945578ada 0x28f41a24a9d8b2e 0x1e1415083230f82 0x1a7c3338a810562)) (q (w 0x137439d869d0312 0x17dc2cd84ab099a 0x155c2ec87dd0b4a 0x1f1c1f587d106f2) (w 0x122438a84630fae 0x1a763e2856f1566 0x5f4317812b0f7d 0x38404a87610636)))))) (q (q (q (q (q (w 0xe2c23080b3012e 0x122438a869d000a 0x1f1c55983eb08c6 0x2a743eb856f0a8e) (w 0x16942fb469d8f8a 0x1a7634e87ca8d3f 0x1f34240856f1565 0xb4a34ec7c50d3a)) (q (w 0x12942244a818b8e 0x1b8c33d868711aa 0xdf41f584dd0d2e 0x15bc3e587cd0f8e) (w 0x284c25584c508c6 0x29bc3ee85a50d3e 0x1f243e887c506f2 0x1f4c2ab87d70d3a))) (q (q (w 0x1a1e10d853a8cf7 0x2ec38a469d8ba2 0x261c26e4a9d889a 0x37424e4ac5889a) (w 0xd92565c45908c2 0xad42db43658ce2 0x28b2338c5970b3e 0x128446a4acd8356)) (q (w 0x1b5c34b867d09ba 0xfac35586ad0dc6 0x28761218a1c959f 0x1ad436a85530dae) (w 0x168436e85bd11fa 0x13cc27a85970d46 0x16243e787830f86 0xfac3e985270a7e)))) (q (q (q (w 0x12ac2fb45538fae 0x1684371869709ba 0x149c28889150d56 0x1aae3eb83eb0fa6) (w 0x137448584ab13ad 0x1372371c6970da6 0x1b5454486d70d32 0x194a47ec5a10b7a)) (q (w 0x166c544828d0646 0x1d842f387bf11fa 0x118456580b301ae 0x12742a986ab06f6) (w 0x1f1c55983eb08c6 0xeec2ab87cd0ade 0x149c3e887c506f2 0x1f4c3eb867b0fb6))) (q (q (w 0xd12329ca6f0fba 0x1cec3e082e9030e 0x179c3df832d0646 0x1c5436a86d70cc6) (w 0x2acc23184830b7a 0x25942fb85a10ade 0x1f443e285570ca6 0x1f5c33d87db0a4e)) (q (w 0x194e53787dd0fa6 0x1f1c1be85530d55 0x1f4c2ab89b70ade 0x1f743e487db0776) (w 0xd140b78a328aa7 0x198c18a89cb0a96 0x13cc36b859f14b6 0x1f442de89150daa))))) (q (q (q (q (w 0x1b563e085270f8a 0x234c46c860d068d 0xf94200816f11fb 0x1b5423184e909d6) (w 0x179c3df83230f82 0x1f1c2fb837d0b42 0x154c3e6856f12ca 0x1f743e586530f92)) (q (w 0xde43e9855714de 0x19ec3ed87d10f8a 0x90c33745538fae 0x160c239846f0ca7) (w 0x1f0c35f86e30afa 0x19ee3ee85270f9e 0x2aca36ac9070b79 0x15942a946e38902))) (q (q (w 0x7bc1958a708aa7 0x1a7c21d82b1149a 0x1f443c285d90fba 0x154c2d3859b0aae) (w 0x275e06382c4922b 0x154a48ac9150f95 0x2a1253ac7cb14ea 0x154c2ab843b0bee)) (q (w 0x26dc3554ad194ea 0x1f742fb84c10f9a 0x165c27987db0bb2 0x1f1c3e4837d0aca) (w 0x2acc3e587d30ade 0x154c2ab87c50ade 0x154e5688a75122a 0x137a355c4791565)))) (q (q (q (w 0x3540b54915954e 0x1f4c49d87d694eb 0x272c1748a8e95a3 0x4f43564a8f8f82) (w 0x4f63eb8ad111aa 0x16ac356c4c10bed 0x2b561f2858295a7 0x2b5e276843b09dd)) (q (w 0x17da56cc4c514e5 0x2b765428adb92ca 0x154a56fc37d11a9 0x164456e45538ada) (w 0x1f443e285570aa6 0x2741dc8a7095bb 0x2b6c21b85930842 0x1e142a58a6f0fba))) (q (q (w 0x154c2ab87c50fa2 0x83a1dcc7cb15ba 0x83e16982d7042e 0x2a8c2e1897f0891) (w 0x8ec10783231396 0x149c002800b0132 0x164c12387db0842 0x259456d869f086e)) (q (w 0xdf41dc8a6f0fba 0x1f143e887850f92 0x1f4c2a984110aae 0x15bc3e385650fae) (w 0x8ee17489c6841f 0x1843e081bf0ddd 0xde456c87ca8773 0x1f142a9820f0836)))))))) (q (q (q (q (q (q (q (w 0x2b6c53947858fa2 0x1f443e287cb0b26 0x29be16e83488f8f 0xc8c3ed88fd0f81) (w 0x179c3ee87bf0d3e 0xf94200816f0bb2 0x1f5c3e984e909d6 0x8ea47ec7cb0aca)) (q (w 0xcb43e0873b030e 0x179c3ee87bf0646 0x120c3ed87150bb2 0x168447e84630902) (w 0xde43c287c70b32 0x1f443e5820f0836 0x2b742a985570f8a 0x1e1617a85ce841f))) (q (q (w 0xaca27dc36109f5 0x75427c40938126 0xa960e982a48567 0x16ca210c35f0841) (w 0x14342da44f98a1a 0x13f60ea84fc8b67 0x108a151c1d30545 0x74411f442386be)) (q (w 0x8f60e8823c847f 0xe2a1dac35d0769 0x74c150438b86b6 0x16d628689368543) (w 0xeda2dbc50d0b6d 0x142c2b043b786ba 0x1f1e1ae890e8ac3 0x14f229dc5090a75)))) (q (q (q (w 0x74c49e453d8a12 0x243e1a089ec91fb 0x288a49bc1d51441 0x14142d1493d8882) (w 0xec61aa83b08b47 0xa42115c1c90455 0x71c0fd42918396 0x10661ab841883f7)) (q (w 0x7f20ffc1c703fd 0x73427a41fd838e 0x26ae06889aa89eb 0x28ca4f6c0d91515) (w 0x4e45234a2186ba 0x28ce2618a5e9447 0x2282c5050c05 0x181c00046038c0a))) (q (q (w 0x17f62fe80008c0b 0x22ffc5ff0001 0x18c40ed40018c02 0x76e31981da8c03) (w 0x187a303c6e10c45 0x1b1430d461f8dae 0x188633586208c37 0x1a8a311c66b0c49)) (q (w 0x1b7430e46258dba 0x18c636e86388c3b 0x17f2319c6dd0c81 0x1b4435245fd8dbe) (w 0x17fe36885fe8c73 0x18520edc6d103b5 0x1af400046158d7a 0x180e34a86028003))))) (q (q (q (q (w 0x185a1b2c69506c9 0x197431f46178cba 0x190632e86508c7f 0x52302c65d0c09) (w 0x78400a41cf839e 0x7560ea801483c3 0x520e8c1d10029 0x77c00a41d383a6)) (q (w 0x19463c9801483bf 0x5232ec75f0029 0x1ecc00a466b8f52 0x1a8e3d880148d2b) (w 0x52352c7390029 0x1eb400a46bd8f6e 0x5637680148d8b 0x7ba003c00703dd))) (q (q (w 0x440f7400d801a 0x7be3ca81ee8023 0x13d627f835909e9 0xaca27fc8430f4d) (w 0x141c27e42b386c2 0x1b46283893689fb 0x75236bc50d1279 0xd4432841d586c2)) (q (w 0x7be42181ee86a3 0x19aa328c76b0cb9 0x214434a465d908e 0x1a5642786a28cd7) (w 0x1af2351c7450d49 0x212c36246a590aa 0x5637c80148d7b 0x2362282c1cb0a09)))) (q (q (q (w 0x83a362c3e50802 0x178c3e5420f8ada 0x83e10786dd8faa 0x24fa36fc5e30fa9) (w 0xb2c47e46e18166 0x7600e89ae8ddb 0x1ce6006800703a5 0x28623afc31702d1)) (q (w 0x8f23c9c0050132 0x1e9e18d8795848e 0x16023d4c00b013a 0x193a3d6c3470c1a) (w 0x47455d47b18c06 0x166421b859e8f67 0x158612785608f6f 0x4bc0b446ad8d5a))) (q (q (w 0x39406f81d49087 0x24f604c8420926f 0x13b2523c09f0841 0x297e2638401036a) (w 0x170a538c0e702d5 0x29ce1a488f991f2 0x3400880071305 0x2a8e208859a9517)) (q (w 0x140a04ad9851a 0x28a61468a2895bb 0x2b8614e80df05a5 0x28d2571c21505a1) (w 0x107c23047958f2a 0x1f642ef87ca95cb 0x15f448d83de95cf 0x2ba60af87609237)))))) (q (q (q (q (q (w 0x5aa575c54d0af9 0x2a943474aed8166 0x2bc6072816a95df 0x160a579c1a51291) (w 0xb642dd834f04ba 0xd3c124828a8b77 0x1b4c2dd85c295eb 0x16ee36985bd0d7e)) (q (w 0x17da57bc11502bd 0x18342c145618ac2 0x27c3c94af98692 0x13e615f84f88f27) (w 0xd3c124821f0515 0x17da048c09105e6 0x1f44545428b89f2 0x2a2e0c78a4089f3))) (q (q (w 0x117257dc56d0fa5 0x13341bc4afd81ae 0x84c48f44cb8996 0x170c2c18243055a) (w 0x247e4858527155a 0xd1251dc43b1475 0x2642114aff832a 0x13e2580c45f08b2)) (q (w 0x117a581c30305fa 0xab42d14b0581ae 0x106c2cb4b078b86 0x2c1c2de4b098b56) (w 0x2c2e06e845e960f 0xf7a2d6c5ad0b31 0x18121dec3c1077a 0xf061ef80470032)))) (q (q (q (w 0x113404484190d0a 0x9fc27c4b0d8892 0x1bbc19a834f0662 0x5bc0c7818d0f82) (w 0x2c46142834e961f 0x2c4e1ef80470761 0x2c3c3e08b030e29 0x2ba2581c18f0312)) (q (w 0x194a574c0b301ae 0x149c2be85830786 0x2c3e1c184588ca7 0x19e258ac95109bd) (w 0x8f21e0cb130782 0x277258bc31b0656 0x16d45604b19818e 0x241c5834ac18b6e))) (q (q (w 0x177c24f841309ba 0x2a2426e44138bb2 0x104c22489770d32 0x144427a86250d96) (w 0x1f4c1be8527159e 0x15943eb83eb0ada 0x1f542ef85e70f7e 0x1f52209c7cb0bc6)) (q (w 0x18963e585e30aca 0x1a641ef84a109b9 0x112434589770cfe 0x178c2b687d48d97) (w 0x104c3ed4acf8f96 0x1342209c9b70f92 0xdb41b789b7865a 0xe261c4845e9637))))) (q (q (q (q (w 0x2c1a151c2b10545 0x1aec36788d106c6 0x90c10982ad0c12 0x23dc2c1890b0b86) (w 0x2ab434d8699136a 0x57a109c52709ba 0x150409e42ad92ae 0x1f3c1098aad0a86)) (q (w 0x1f4c29383eb0f06 0x23dc583413d8fae 0x194c1b286c10d9a 0x149c10984af095a) (w 0x13d41d6866c8a87 0xfac2938a971236 0x194e47d83448c13 0x1cec3e089cb02ee))) (q (q (w 0x17dc2d0832d0646 0x1d84304854d0cdb 0x1c541bd8afd01ba 0x11bc23a845908ba) (w 0x149c1f5854308c6 0xe3c2b287d30fae 0x1f0c3e785530ada 0x1f543ee87cb0f06)) (q (w 0x2a2410946bb8fb2 0x178c2ef87830f9e 0xfac2ec85e70f7e 0x37433687609237) (w 0x27f450e495781ae 0x182450ecad111a2 0x13d44ab845f06f6 0xd9438a86a70d72)))) (q (q (q (w 0x118c239846f08ea 0x1f4c1dd85271236 0x1f142b6855706f2 0x106c3e187cf0fa2) (w 0x1aec2b287d707d6 0x178c3ea87db0826 0x177c3ec85d90fba 0x246e3e585e70f7e)) (q (w 0x136e25184db15d1 0x136c2708b03150d 0x1b2436383f9129e 0x1efc2a6855b0afa) (w 0x1f542ec87dd0bce 0x3743b0866d0bc6 0x179c3df845f01ae 0x118c3e585d90fba))) (q (q (w 0xc6a26dc4750e2a 0x16442c9854b009a 0x260c2a685f70472 0x136c1bd83850c12) (w 0x1f4c293854308de 0xfac48d838f0ada 0x1aec20f85650fae 0x1f6c3c187c30f9e)) (q (w 0x1f642f387bf0826 0x1f542ec87dd0bbe 0x2ba226dc7cb0bc6 0x19ec08e817711be) (w 0x117c38a80d70ec2 0x133423184750e76 0x1f4c1bc82130776 0x154c2b685570836))))))) (q (q (q (q (q (q (w 0x1e0c3e787d10f8a 0x1f643ea87dd0fb6 0x1f2c58d87d70956 0x13643ee87d50aca) (w 0x1ae427a8a1c8427 0xeec30483650d4e 0xde4293847308de 0x15b420d87d3027a)) (q (w 0x1f3c3e887c50aa6 0x1f542ec87db0f86 0xfac2ef87d90bc6 0x84c1bd8b1b0fae) (w 0x13642b287d707d6 0x17643ee85e70f7e 0x1f2c2ef85e30faa 0x4f626d84ab0826))) (q (q (w 0x13b2109c09b05a5 0x124c54e4413880a 0xdf422444db88c6 0x156e04f87a88a87) (w 0x7c4304c29b05a1 0xd2428a82d91396 0x1b2435f866911b6 0x1f0446c88d30316)) (q (w 0x24e2336c5270dde 0x19a43e48349151e 0x19b40c586c906fa 0x28943e088d911a6) (w 0x101c2b686ef0fa6 0x1cec1b7836d07ca 0x1f5c1078a390992 0x30405f81fa8cdb)))) (q (q (q (w 0x113428a863f04da 0x25f446d86a90692 0x1b6c36984f50cd2 0x61c17485c31526) (w 0x2fe3eb87d30a4e 0xdf405f8a250f81 0x1f2438a856d0fa6 0x13bc231847f0926)) (q (w 0x178c3df87d50cda 0xdb42c487db0bce 0x1f2c264873b06de 0x1f34573820f1472) (w 0x7ee3128a85027a 0x444089808f015d 0x2fe23680be811f 0x1f02089c32b09f1))) (q (q (w 0x6ac39d8715017e 0xdf4550819f034a 0x1f6c29f856d0fa6 0x1bbc31281fb0b12) (w 0x1f34573820f080e 0x178c3ea84e9027a 0x2fe09e87cd0f96 0x1efc51180e71305)) (q (w 0x116420f8aa10bce 0x101c1ca89390dde 0x2fc3e484e90f96 0x2b9c09e87cd041e) (w 0x17044ef8580817f 0x198c33288f7136a 0x234c1f782e90692 0x6a40d586ef0f82))))) (q (q (q (q (w 0x6fc546463f82de 0x18436986ef0b86 0x149c1be84db12fa 0x1f5c231863f0ec2) (w 0x1f6c54281fb0c4a 0x124c38a847f0f92 0x1f34573820f017e 0x2b3c3e940bf827a)) (q (w 0x236457d40bf817e 0xfbc1a48665136a 0x5bc2b287d7121e 0x1bbc3e585e30faa) (w 0x6ac3e082e90352 0x7ec0d287150fb6 0x29f226dc13d0f9a 0x2342312c2e90172))) (q (q (w 0x160c2be86b90486 0x2b441d683d906ca 0x166420884f30952 0x170c2d0842f0b36) (w 0x1acc36486db0b7e 0x1ef414d8aa50d26 0x1f0c3e782e90c4a 0x12ac0b7838f0bd2)) (q (w 0x1cec08e8a790e2a 0x149c26d87610992 0x1f4c0fd85650fae 0x83c2f187d50ada) (w 0x2fc3e585e70f7e 0x2a14573813d0f9a 0x136c3b083b90fb6 0x2fe09e87cd03f6)))) (q (q (q (w 0x117a09ec0e70711 0x66c0b441fb870a 0xeb62ae85f68713 0xee6242847b06f1) (w 0x10be24b848f06f1 0x235a183c307069d 0x1732247c43b0796 0x13ea26dc5b105de)) (q (w 0x181433c44fb8ada 0x18fe14c82d68c4b 0x1ef2336c2ef0b9d 0x5bc03c46798182) (w 0xfac2b287d68cf7 0x1ae654085988d27 0x138a336c5a90cd9 0x2e40af46bb92a2))) (q (q (w 0x16a414b859a8d8f 0xb644908a3c8ddf 0x1efc19187c1068a 0x137c35086690bce) (w 0x12ac266873b0312 0x1c5434f87cb08a6 0x121424485590aa6 0x1f343e887c50772)) (q (w 0x2b9c54280bf08c6 0x1c5414d86788e77 0x10442a9859b092e 0x1b2c3df849f158a) (w 0x1f4c1be84630bce 0x16943e6856d0d26 0x1f245738a85017e 0x154e36f87cb0e76)))))) (q (q (q (q (q (w 0x25f41628ad90895 0x19e61a2865f12da 0xec22a9c5530f95 0x641b184150c4a) (w 0x23545868449008e 0x2b1434b89a712fa 0x1a7a1d8c3eb09ba 0xadc0894625936e)) (q (w 0x29343e585e70f7e 0x154c089c5a50b9e 0x154e05f8a8515ce 0x1a4e2cb8a470b31) (w 0x14461be851109e6 0x44a365c29b1585 0x2fc573820f0922 0x14ea05fca850aa6))) (q (q (w 0xe7c2e541138442 0xde42ac828a8aa7 0x2fe05f8ac88517 0x134236fc90709bd) (w 0x2fc36e473b86de 0x1b761e38a00817f 0x1d8620f80e308b9 0x1a823c1c41f08b9)) (q (w 0xa7c18d47a991ea 0x1f161e38a0a8f7f 0x15f43e6ca4309c5 0x1f4623384e28f9f) (w 0x138a3e9c4330845 0x290c2c146d58daa 0x13561f884d50fab 0x2c1220bc4170895)))) (q (q (q (w 0x107c22c47d79202 0x37c0b347dd8702 0x236606082c691af 0x2592145c9650515) (w 0x23d627784ed0922 0x241e2e6843d0b65 0x73a48dc98b0b7d 0x5b2490c0210132)) (q (w 0x178c3f9495781ce 0x26de09687889307 0x1fda4e5c4bf1229 0x8dc18d4a0185d2) (w 0x26de09789b69417 0x1f7a50ec2390635 0x1bc3f34a238bb6 0x291e0378762947b))) (q (q (w 0x29e623a82e91229 0x180a540c5d70fe5 0xde2093c1270252 0x1e22094c4c70986) (w 0x1c3f78011001a 0x10f42198596950f 0x2a36066816c9513 0x5a2547c4330841)) (q (w 0x24f2549c131033e 0x1fbc543493d8866 0x2a5e1fe84ec950f 0x2a7613f8303069d) (w 0x2a863f585e70fbd 0x29ce133852714e5 0x244e2e189130a29 0x16a42cc4aad8a4e))))) (q (q (q (q (w 0x69c1a74ac9852e 0xbf41818a86959f 0xa442ed85a295a3 0x1b36155864f0d9a) (w 0xf9c1ef83bf0af9 0x236c35f86b10d02 0x201c14d889c877f 0x1c9a1f3c5db0baa)) (q (w 0x15f616e898b0912 0xf8a56cc18d0e6d 0x248422f4ae7870e 0x25cc1a44ae988b2) (w 0x1f4e3e9845e92e7 0xa8257dc09703a5 0x2c0e2cf8597056a 0x118422e83970715))) (q (q (w 0x2c1e10582d4960b 0x1e824b9c2dd12e5 0x59258dc0e701c2 0x6543924165825e) (w 0x2c7e293888e963b 0x1fb2590c0e102d5 0x3840b3457d8afa 0x1c8c07087129647)) (q (w 0x2c9e18b8598964b 0x22ba594c2690de5 0x18cc3004b2b9362 0x2cb62b988a28c67) (w 0x95a537c26714dd 0xe6422f46478c8e 0x25b41614b2f8746 0x18c3804b318cbe)))) (q (q (q (w 0xc2a59ac1a71667 0x173c52682b7069a 0x39406f894c966f 0xc00580f09673) (w 0x2ce659c816c9677 0xb5416880e515f5 0x2cfe0fb8896967b 0x5b25a0c1f104ad)) (q (w 0x34c3d04b4381aa 0x25b41634b45819a 0xe361cb838c968f 0x28e09080a30289) (w 0xa82090c5a514d5 0xac42a58b49862a 0x2d2e2ac85f7078e 0x2d2c1af83b90d25))) (q (q (w 0x16942cc8597013e 0x120c1854b4d9512 0xa8419186930c4a 0x7b40f3850b1656) (w 0x2d2c2dc8a89169a 0x16942cc8597013e 0x142419587388c4b 0x29342e588fd055e)) (q (w 0xd7c04f86250b9e 0x18962d285990b2e 0x219c5a5c0630e0d 0x18c03786e8969b) (w 0x1db402f86fa969f 0x176442e4b51969e 0xfbc2c14b5390da 0x14ec0f28b4896ab))))))))) (q (q (q (q (q (q (q (q (w 0x16642cb809f0746 0x1f3e1f587ce9693 0x2d5e46485d91115 0x1f3c5acc06f0ee5) (w 0xcfa5adcb5316ae 0x2d6a0adc15b069e 0x155c0ad816f02da 0x56e2a683cf07a6)) (q (w 0x74a2abcb3f0fd9 0x56c2a583b3004e 0x12242298451015a 0x118c31286930902) (w 0x78c34385c90a4a 0x14ec0f28221044e 0x15bc2b88599013e 0xd7c54483a306f2))) (q (q (w 0x2d42056c5090b2e 0xc5c056415b8102 0x166404f81e50542 0x165c1d18b490a76) (w 0x1d9c0c086f4815b 0x1bc3ba43b39046 0x27964f280be8b93 0x1c940be816b0ee1)) (q (w 0x4c40b34b3f82de 0x1cd43ad817d0f02 0x5bc59f84b10966 0x2d5c1f584dd09c6) (w 0x2d262ec8880967f 0x2cfc5a94b5b9142 0x279432c894f16b6 0x17643fc4b3f88c6)))) (q (q (q (w 0x22ea5afc7eb16bb 0x2cfc5b0c8870bb2 0x114c2b7857116be 0x23f434984810912) (w 0x189405685cd05b2 0x16642cb809f051a 0x46c3a340ad9512 0x228259fc8010eda)) (q (w 0x2b25b1c8070bb6 0x2082056c5650ada 0x2fa5b2c8310bb2 0x1ec06b8b6796a2) (w 0x15bc2b8831f0616 0x284c597839f074e 0x1ce447e85650ada 0x27c52685cf055e))) (q (q (w 0x14242cc859706be 0xed25b4c0ad0b96 0x2da4128854b0096 0x284c1b6856f0492) (w 0x23f411985650ada 0x29342e782af0e72 0x16642cb835f013e 0x1a4c05685cb0a12)) (q (w 0x15942b68a1306de 0x12e05685cb0a12 0xdf456f860b0cf9 0x9460378766815b) (w 0x1c33542af903a 0x1a305c8ad001a 0x8fa33ec27304e2 0x1c3c64b69848e))))) (q (q (q (q (w 0x2dae008880b001a 0x1dd4003800d0ca1 0x1e425b6c7750022 0x2094003800d0022) (w 0x16643db85b496df 0x33409b816c8b6b 0x2dce083816a96e3 0x2dd609b81390f21)) (q (w 0x2dde413837d103d 0x42a5bcc4350841 0x26c16b40338066 0x87410b825a96f7) (w 0xfb41f8886696fb 0x12c4259875a96ff 0x4e409b87a49703 0x6940b54b83900e))) (q (q (w 0x2e1e3688598970b 0x2e2644784750e49 0x20025c5c3f11211 0x64c5c54b8d80c6) (w 0x2e3e2ba8b049717 0x2c125c8c12d1645 0x4dc5914b93883e 0x27fc01287d29647)) (q (w 0x27fe10482d68fa7 0x2e5617f8305000d 0x7425cbc0630de1 0x151c1594b9992ae) (w 0x1d2c25f88909737 0x18c42e4b819702 0x18c3824b9d8dfe 0x2e8603186e4973f)))) (q (q (q (w 0x2e8e2b285670565 0x2e962758a2d09ad 0x7ba482c905082d 0xdbc26b4ba784e6) (w 0x2e0425c4ba986da 0x2eae5d48a388973 0x3b25d6c305069d 0xde2555c45d1556)) (q (w 0x1a1a5d7c401080e 0x2ec62e685cf0746 0x16cc21e836f0d39 0xf9427745b39762) (w 0x138234ec58302de 0x17643b84bb387d6 0x1dac4b28bb58f02 0x149c2bf4bb78eea))) (q (q (w 0x2db25ddc2671773 0x1dc213ec27d0506 0x1dc2141c77d0bbe 0x14f25dec7650bce) (w 0x1de229ec5870ace 0x1df25dfc7710bc6 0x8742c34bc18bba 0x1de42d28bc09787)) (q (w 0x1de25e0c565149a 0x13a25e2c5650bba 0x12cc3b84bc7880a 0xd14333894f09be) (w 0x1d9c3888737032a 0xb641828309065a 0x2f2623185350b9a 0x2f242d28bc50ef9)))))) (q (q (q (q (q (w 0xcb40e088f4978b 0x15742c3832304fa 0x1dcc503849507fe 0x14d43ba876b178a) (w 0x2ef41938b6d1782 0xffe204837884fb 0x108c58080050715 0x2c061dc8a8e8813)) (q (w 0x2f063b285db0f01 0x1c625e2c2f505a1 0x1c5a5e4c81508da 0x17425e5c7f708da) (w 0x11b43934bcd85ea 0x11a444f4bcf88ce 0x1c8a5e7cbcf0e66 0x1c425e8c87108ea))) (q (q (w 0xbc41a74bd388ea 0x37c5bd88d697ab 0x27e04f82a496f7 0x2f5e1cf856b0a75) (w 0x2f3e5e78bd110f9 0x216a1d7c3af1185 0xb425e8c72108d2 0x266c4a64bd9856a)) (q (w 0x2f76159859e97b7 0xb5416880970549 0xf61d0803c97bf 0x2f861b68a6312a9) (w 0x24cc09c813717b5 0x5c43634be381d2 0x3400886bc8d8f 0xc1417f88a7172a)))) (q (q (q (w 0x2f961be8a60972b 0x24b437481970ee5 0x1fd41f587e6925b 0x9e413f8a8697cf) (w 0x13b423c896a97d3 0x2fb650284ee97d7 0x1e225f7c3eb09c5 0x12625f8c0cd01a6)) (q (w 0x13f25f9c36d06e6 0xd8436844fd86c2 0x24861af89208da3 0x1a1a49ec4531279) (w 0xbcc56846878a12 0xece49683b295a3 0x1b72496c1b91539 0xd7c3e246dd86ba))) (q (q (w 0x2fc606a8bf08f8b 0x1b3239cc0110e71 0x34c534458d8b1a 0x27fe07589fe8d9b) (w 0x2ce22bec3410af9 0xd7c5804b399266 0x24a600489289603 0x2ec2338c8350ce1)) (q (w 0xc50f4bb19362 0x1ce60f78738943f 0x287a5c7c577171d 0x65453c4a1f834e) (w 0xc8c18e85b694f3 0x2fde02683b697eb 0x2fe645081770eb5 0x16625b5c80b16d5))))) (q (q (q (q (w 0x96a2dbc7b70b6e 0xc56e4b6996d2 0x21b41f6870c95bb 0x2ff6503878497f7) (w 0xed25ffc37d0a29 0x144d74c01878a 0xdf445d4c03854a 0x4b446b4c0590da)) (q (w 0xb541058bb0980f 0x302e0c487409813 0x30363b981bf0dd1 0x233a607c6dd09d9) (w 0x235a608c8bb0a4e 0x59a109c0df0426 0x14842cc4c1381aa 0x2cf410481ce982b))) (q (q (w 0x305e15f85cc967b 0x306638083ef10bd 0x1c00680110d49 0x18dc35f4c1b915e) (w 0x1b7e36f85c28c6f 0xb4a60ec3a7007d 0xa6c2da4c1f81ba 0x16dc10282b29843)) (q (w 0x309614d86091847 0x1822613c4c71409 0x752614c6cb042a 0x141c003800d0022) (w 0xa4e14987389857 0x34616c011039d 0x2f2c3f44c2f83de 0x30c629385be9797)))) (q (q (q (w 0x30ce08c81170c09 0xc7c18e827f16d9 0x13ec2a54c35869e 0x182401082d289f7) (w 0xa4c1694c378536 0x173a010c0210406 0x174261cc5af0876 0x3ba61dc39f073a)) (q (w 0xb4a61ec481092a 0x114c52d4c3f81c6 0x310e1918bb49883 0x144a622c5d70ef1) (w 0x241c5e64c478a4e 0x31261be876c920f 0xd3a586c37d1619 0x3042fd4c4b837a))) (q (q (w 0x30aa626c2e308da 0x29aa627c2ef05f2 0xc2c2e74c51857e 0x11140738b2498a7) (w 0x340088712964b 0x315639480070e52 0x1af22adc55b0b35 0x229c008800d000e)) (q (w 0x4400381d098af 0xbc461585b698b3 0x1c3cc4c5b85ea 0x31764308011001a) (w 0x317e43181f70fcd 0x318640085e510c9 0x315a08dc11b0e95 0x17845b54c638bba))))))) (q (q (q (q (q (q (w 0x1ce44d2860b0646 0x16e459580111856 0x1732632c331066a 0x178445f4c678b4a) (w 0x17744094c698bca 0xc8c634cc69101e 0x319429a8c670aca 0x2e365c686f298cb)) (q (w 0x17da08dc12b0235 0x1012095c5cb09ca 0x161c095850d0b5e 0x17142998ada8257) (w 0xd2c0f7812b0a12 0x319418282ff066a 0x16bc2f78bc68257 0x142c2ae8a070b96))) (q (q (w 0xc14095855f03de 0x13c2202cc6505fe 0x14cc2c28965069a 0x15740f78a07080a) (w 0xbfc095850b0abe 0x318a095cc65060a 0x44003866b0aaa 0x142c39c89a5001a)) (q (w 0xbfc182855f1856 0x15945ca440598ca 0x23f44d2860b0bba 0xc1461582f50646) (w 0x17da272cc6505fe 0xddc1ba833709a2 0x1394008850d0256 0x319417f8305080a)))) (q (q (q (w 0x10162b580be8257 0x1396384806310d1 0x142e06380b90e45 0x4aa2afc1f70cad) (w 0x1c3d2412b866a 0x1b922c2c00d0022 0x1fa22d7c18d0312 0x142e28587170176)) (q (w 0x17160bc817d0e01 0x182a2c2c8950b09 0x7dc45c45ef8022 0x17c3be460b8fee) (w 0x31c16346578e12 0x16fc2c585129173 0x144c2d08a288b17 0x19544fe85bf126a))) (q (q (w 0x1bc42f49fd91ee 0x2e56599885e9453 0xd1a631cb5910bd 0x34c0b64c6584ce) (w 0x31b6060897298d7 0x31be16e817b0689 0x2202147c28f0591 0x69c5ca4c718bce)) (q (w 0x31d6031885e98e7 0x31de45085d51139 0x172a320c6410d9d 0x20aa284c50d0a12) (w 0xa22367c9ef11a6 0x87c14448d3843a 0x19c210fc07d00f2 0x27be1b0835f06d6))))) (q (q (q (q (w 0x29ba63cc29b0b35 0x11724edc2dd13b6 0x151c11e4c7b812e 0x6944a24c7d8da2) (w 0x28260f48a08928b 0x5a263fc5e710dd 0x17c3b74c818356 0x32163e48c838dfa)) (q (w 0x2bfa643c66915fd 0x4bc4a64c8985d2 0x177c4374c8b82d2 0x95c022822a991b) (w 0xfa623983e8991f 0x11ce12b801b03fd 0x19ba1c4c1310711 0x2a542cf43c38786))) (q (q (w 0x12c4270466f853a 0x676098819c952b 0x13ba648c4950b9d 0x130c5d74c9387fa) (w 0x298c64ac4ef09d6 0x1bf43a48c9794be 0x60c0bf817510e2 0x1c8c41c887302de)) (q (w 0x9bc5aa4c9982f6 0x33409681629937 0x167c3db842082c7 0xccc181879c993b) (w 0x6be0d7832f069e 0xcbc13982710f39 0xbfc2e741af835e 0xfc454a4c9f8b52)))) (q (q (q (w 0x32861f98a62952b 0x2eba63fcc7f1005 0x328e27584ed091a 0x2422652c5651255) (w 0xf945754ca787d6 0x118c2d084e90bee 0x32a6037885a95d7 0xb1a655c3d100f9)) (q (w 0x281c27746e18dc2 0x32b626184c712d6 0x13b427784c7140d 0x32c627b8624995f) (w 0x7dc5dd8a0f1269 0x1a40328602941f 0x32d619b87489967 0x32de0d4840b09d9))) (q (q (w 0x2a5a65cc50b0edd 0x25942754cbb837e 0x32fe0b78a74997b 0x2b0a1ffc40307fd) (w 0x12cc4374403852a 0x330e067894c9983 0x264c63383a30225 0x14ec1d185ce8227)) (q (w 0x16b226dc4db0b62 0x331627b85b1852a 0x319a663c2d9154d 0xadc1684cc98a4a) (w 0x8045ef4ccb8562 0x333e50384ea999b 0x328a668c40712c9 0x9dc5614ca38376)))))) (q (q (q (q (q (w 0x21b213bc2f50a5a 0x175c444452d80c6 0xb7c1a24cd38bb2 0x233c2ec888e99ab) (w 0x17642ea888c99af 0x22442ef88cc99b3 0x1ec41484cdb99b2 0x233c258888e8f63)) (q (w 0x2a0654087f899bb 0x274a2f6c5ed138d 0x17c3c049d384ca 0x33864b68a7a99bf) (w 0x338e38685d90dfd 0x339618d8247067d 0x1d1a673c06f10d9 0x104463c4ce980de))) (q (q (w 0x33b62ee88c299d7 0x1d2677c5d71131 0xd5c227402b8056 0x8dc05f407586a6) (w 0x72c04587b086af 0x31c4c08aba8f63 0x127e24f89789303 0x12a4bcc06f017d)) (q (w 0x1c1a025c5930b2a 0x2dfe5bf86fb07d6 0x21a252bc11d14ad 0x1bc4354cf180de) (w 0x33d62eb87f899e7 0x33de16e80c113b9 0x173421d83a30931 0x178c4484cf98b9e)))) (q (q (q (w 0x276a669ccd31186 0x28f43b14cfb8182 0x23ac500871699fb 0x23ac4f9871a9403) (w 0x142c060871091d7 0x176439a49f3888a 0x17543984cff8e4a 0x33c62ea8cf09a03)) (q (w 0x1e02501ca030de9 0x3162681c86d00de 0x223262cc1ef001a 0x1bd2682c8890bba) (w 0x34263b38d0780be 0x342e008800d0275 0x34362ef85e3117d 0x2902687c5df1059))) (q (q (w 0x177c44e4d1184ce 0x34346824d139102 0x3456195800c9a0b 0x345e19583270b09) (w 0x346643785d910fd 0x21da2bfc60d0afd 0xb7c58c4d1b8bc6 0x343e68788209a3b)) (q (w 0x345268fc2ab0f61 0x12cc52b4d15864e 0x34862f1889894af 0x31722f7c8ad0bdd) (w 0x177c4454d2380de 0x177c4344d25918a 0x177c410486990ba 0x21742f188649a4f))))) (q (q (q (q (w 0x34ae2f188289a53 0x12cc5204d2d9042 0x1c2c16f86f09a5f 0x34c61a3834504ca) (w 0x1dfa699c06f0ef5 0x99c55c4d3580de 0x34de0e782d09573 0x1a8433483471405)) (q (w 0x34ee2ee88a69a73 0x290e55c8a431765 0x34f61f587d51765 0x34fe38684b10dfd) (w 0x248a6a0c2671a79 0xc6a4a8cbb312a2 0x19ca6a1cc591a16 0x212225ec4bd0976))) (q (q (w 0x2242339c83b0bc6 0x25646a2c5e70bb6 0x35262ed88069a8f 0x352e44085e7100d) (w 0x1bfa6a6c0630e8d 0x1bc3b24d4f8bce 0x176c4364d519002 0x119c16f89149aa7)) (q (w 0x23604685049aab 0x355e3fd85e71041 0x2e726accd4d0dcd 0x8145ef4d5b8bce) (w 0x357e03087009abb 0x22e26b0c2050c11 0x1f542704d6399c2 0x127e251849e8fab)))) (q (q (q (w 0x137a6b2c05700f1 0x327224fc4a7093e 0x12cc3ab44a783aa 0x3236646887a9acf) (w 0x4ea6b4c2931585 0x350a6b5c003000a 0x175c4324d438e72 0x202c2f388849adb)) (q (w 0x23242ed88109adf 0x1e842f3878c9ae3 0x35d62ec895c9ae7 0x4c004800f1ae5) (w 0x35e605481089aef 0x224269bc1d31a6d 0x179c4474d7b8bce 0x35fe0c1849e9afb))) (q (q (w 0x307a6c0ccf3017d 0x1b9a6c1c2ed052a 0x1e026c2c18f032e 0x33c3284c45988a) (w 0xacc10681d49b0f 0x269c4be8b0c9b13 0x2ffe0fb8bfe961b 0x362e46485d71179)) (q (w 0x363616f84670b85 0x1faa529ca531179 0x346c43749839306 0x145612a85149a37) (w 0x17424e5c18f1395 0x18c38645d193ce 0x21aa6c7c86d13cf 0x306a6c8c7e705be)))))))) (q (q (q (q (q (q (q (w 0x34426c9ca8705be 0x443514d9588c6 0x17326cbc00d000e 0x22126ccc3090a62) (w 0x4bc53b4d9b8bb2 0x1c008869494ef 0x10a42244d9d801a 0x160c35f897d161a)) (q (w 0x119c1f585270762 0x86400e43b186fa 0x367e2ec88a0803b 0xd0a6d0cd211101) (w 0xcb43a04da38cd2 0x17326d3c1771b4b 0x5dc3a04da98b52 0x36b62ec88309b57))) (q (q (w 0x1e4230ec61d131d 0x6e45a84daf826a 0x36ce6918b6c9b63 0x33b26dac06f0eed) (w 0x175c4664ced8baa 0x1dc245fcced117e 0x4464e4ced80de 0x18c3814db78e72)) (q (w 0x36ee676885c9b73 0x36f619a83311855 0x36fe40a85e51181 0x1d963bc85e50ec9) (w 0x37060bb81810dcd 0x223a6e1cd3310cd 0x221a6e2c8c10bc6 0x24aa6e3c8b30bc6)))) (q (q (q (w 0x1ce464e4dc98646 0x373615f85989b97 0x203a6e7c5db119d 0x175c40b480f8bb6) (w 0x2fe43c04dd18bca 0x1f7c2f287f297f3 0x37562eb8c569ba7 0xb526ebc5e5100d)) (q (w 0x2b643744dd981aa 0x2ca44084ad99b82 0x1dbc06e8ca89653 0x35143794ca981ba) (w 0x353e6a786f29b83 0x376e5b585db0f75 0x1dca6eec0610f01 0x18c6714d5f9abe))) (q (q (w 0x37860b9874c9bbf 0x278266fccdf0e19 0x17c6714de38372 0x1cbc0ca882a9bcb) (w 0x177c2f388129bcf 0x60c0be871a9027 0x1c942f387189bd3 0x20142f0888c9bd7)) (q (w 0x6543884ded9026 0x35fc4454def8306 0x177c3984d7f90f2 0x11a424f4df18e4a) (w 0x372a6f9c0bb093f 0x1e826e5c0111856 0x37d6008800d000e 0x37de40685e7110d))))) (q (q (q (q (w 0x1c946fcc5e30e59 0x5f40bb870e9bf7 0x1c440c487369bfb 0x2ec43a4dff9bfa) (w 0x36764558d9c9c03 0x21aa701c37d1169 0x37d2702c72108ea 0x11d440a4df5910a)) (q (w 0x38260d38a829c0f 0x382e39181930df9 0x38366fa85e716d5 0x16bc38781930dcd) (w 0x383e29388268b5f 0x384639a8475119d 0x21fa703ce070e31 0x17ba709c73508d2))) (q (q (w 0x1eec6158c210baa 0x18244834e15863e 0xbc40f282150442 0x385e037885c920f) (w 0x386670b85d919cd 0x138470283eb11dd 0x1c4270dc4d909be 0x1b9270ec1810326)) (q (w 0x387670e86e902fa 0x316a4a9c2f112a5 0xa6c70fc2eb063e 0x1cbc0c487549c43) (w 0x38966658bde9c47 0x3ba713cdf31041 0x2b0c16882d3041a 0x38ae59587389c53)))) (q (q (q (w 0x203a716c32f0bdd 0x6cc51b480f9ba2 0x38c639c89a49c5f 0x264c54485390931) (w 0x2a6c008453998ce 0x1b2c18f8e290a42 0xbd44d8829b0c12 0x296c2a387949c53)) (q (w 0x2c3c980950f7e 0xb4c10280ef0f2b 0x1efe14d8609186e 0xe8c24c8dbd1511) (w 0x2042719cc671326 0x24aa71ac8bd0bca 0x2e8c6104e378ade 0x339a71cc5670d96))) (q (q (w 0x203c4614cf199e2 0x1794459480f9ba2 0x9458248c3901a 0x167a6e8c2d508c2) (w 0x38f65e28e3b8a42 0x2cfa71dce3b05a1 0x2f3259fc15f00de 0xb4c5e2893d0a3a)) (q (w 0x176c42c4e3f85ea 0x179c42e47ff8ffe 0x390e1b9849c9c83 0x308e0f28c2313e1) (w 0x28d262dc2eb18b5 0x1a842a383f915ee 0x118c22984df14b6 0xfe457b44538166)))))) (q (q (q (q (q (w 0x386c0e786a114fe 0x12e42298bcd13de 0x1efc10d80e30642 0x13642b7856d0d96) (w 0x2cc61b86090aca 0xa6c18f8c5b05a6 0x2b0c71f8e3c88a7 0x30aa57bc29b05ea)) (q (w 0x2bdc71ec5b7063e 0xaca57bc29b063a 0x28ac17a8c210a42 0x75271fc29b05a6) (w 0x296a722c0e301d6 0xb4c1598bcd127a 0x27c4102821b184a 0x114c18e8af705e2))) (q (q (w 0x3cc1298d470536 0x176c4ae49f182fa 0x7946ae4af78f1a 0x26c418f8d689abb) (w 0x27c46784d6985ea 0x33c42b788be99e3 0x15b445f49f193e2 0x7bc0038c2c99e3)) (q (w 0x24f42cb4c2d801a 0x147428c82d51c8f 0x14762d28c671326 0xfac42e8a570e8d) (w 0x391c4c94e49924a 0x295c4434e478b4a 0x39044004e4b8ea2 0x294652888109c83)))) (q (q (q (w 0x39366a885e71b75 0x117423083970939 0x39462d28bb09c9f 0x1d5a726ce371c99) (w 0x3932729c88d14ae 0x27c64f88e558646 0x395e561829516d9 0x27c462189f11779)) (q (w 0x39662b6880e93e3 0x117408684390125 0x1aba72dc0dd183e 0x15bc5a846af806a) (w 0x26c42d98bde9cbb 0xfc413485829cbf 0x944d74e618a4e 0x9fc201833c9cc7))) (q (q (w 0x2f7a201c34f146e 0x33ca601cac31806 0x9a426a4e658ade 0x2994478874a9ccf) (w 0x39a62eb872c91e3 0x39ae4f887350ada 0x1efc1598c411311 0x1b2c229831f05a6)) (q (w 0x340417a829b0c12 0x94c39a87331cd6 0x2482620ce4d13e2 0xc7c18e8e3b001a) (w 0x81414d82d31656 0xbcc6788e3b8c12 0x308a735ce4d1882 0xd3c07f8bcd1cca))))) (q (q (q (q (w 0x1b2c61482d30436 0x39ac129829b0c12 0x336c7268c4105e6 0x39961908dfc9883) (w 0xc7418f89071b2d 0xbcc19089b1060e 0xc1c1908758860f 0x31040b781771cca)) (q (w 0x308c62a43079c9a 0x114c14d831d063e 0x16e472682531a02 0x114e18389f10e6a) (w 0x114c6fe83211c99 0xc7429085b688a7 0x22fc4f8c29b0c12 0xc1c2dc845305e6))) (q (q (w 0x38f2620ce4d0ada 0xa6c2b68c23063a 0x38f613c807c9bfb 0x308c1a7856f1b61) (w 0x94c14d86cb1852 0xbcc62083070b72 0x365a183ce4d08a6 0xc1c66d44538e9e)) (q (w 0x310c72643079caa 0x18c4314307860e 0xc0a08b389883 0x111407482d5135e) (w 0xc0a04b3995c2 0x1cbc23488789887 0x2e342ed8d8e9b2f 0x5ac0728d369b63)))) (q (q (q (w 0x9fc0f74e5595c2 0x210c72a834f065e 0x1d2a717c1a71c5e 0xe8401f4e558bce) (w 0x161a732c07700fa 0x12641b68c3b0ac6 0x2f1461485351312 0x35417a8d69063e)) (q (w 0x38fc2db87b701d2 0x159c2b2831d1746 0x18c43545638536 0xf1c5fb4d698e16) (w 0x30761138c1c97ef 0x2c92367c2530d9d 0xb044f94b2581ae 0x2f8e2228be293e7))) (q (q (w 0x210a0b1c19902c5 0xd9c5f04e3f8336 0x9de29a827697c3 0xf0a2adc29f0ab5) (w 0x6b464b43c38a06 0x16ce4d885b2835b 0x2522612c1e51849 0x6ac5184c978346)) (q (w 0x2f861b88be09463 0x295a356c5ab0d59 0x158c66d4a5782ee 0xc1c26c82531a8e) (w 0x13c1f185789cd7 0xe5c61d8d3714fe 0x2ec42d3849906ce 0x30dc2dc89891c76))))))) (q (q (q (q (q (q (w 0xa6c18f831b0c12 0x27c45cd85b6872f 0x58418d831d072e 0xa6c0d182d315c2) (w 0x39ac66d8397869a 0x94c26c83071a8e 0x39406f81d09737 0x4e453f8c229877)) (q (w 0x27bc6fe8d370d96 0x308e5708c370536 0x16e471d8c29069d 0xc1c1298cdb1846) (w 0x336a5cdcb9b1a8e 0x2e6e6a38b9b1c42 0xa6407487d317c5 0x1f4e07482d505a6))) (q (q (w 0x336c14d8e1f05a5 0xc1c6a38b9b01d2 0x222c5dc888e9737 0x1bfc25986e69c77) (w 0x39b61918b9a9cd7 0x1356134852709a9 0x204440688150de6 0x39b67368dec9cdf)) (q (w 0x22ca738ca75179d 0x36fc38288bd09aa 0x69c0b78e6f0bca 0x68c5e78b9b0646) (w 0x219226ac4d9060e 0x2e342f2870500c6 0x69c26a857310cb 0x13561838b9b0646)))) (q (q (q (w 0xc8c0d3856910c9 0x135626a83071736 0x149c1be85150761 0x1bdc37587030df6) (w 0x31021d8c6fd0e0e 0x138c34d89b51cc2 0x145403188668a2b 0x179c46d8d690762)) (q (w 0x39bc5bf84e30d2e 0x15b42b785650763 0x13645e784d50a7e 0x68c0d3816f0b12) (w 0xc1c5cd8e6d0646 0x14562a282b289ab 0x38cc67c85390d3e 0x135417a851d0b4a))) (q (q (w 0x39b418384d90346 0x9fc5ea44d59736 0x16bc10a8dd88dd7 0x219619b834f15ea) (w 0x16ba5eacdc91735 0xec443282f3066e 0x15bc191853f0b12 0x2f542b28e710ada)) (q (w 0xc1c5cd84d51cda 0x38321d8c25309b2 0xc8c1d883350dd6 0xec65cd84d50662) (w 0x4ac1a7851d0225 0x39b426a83b105ea 0x179c5c443b19736 0x21966ad8b8c89ab))))) (q (q (q (q (w 0x1bfc4478e611115 0x1a6c4da85e7110e 0x31065bf8e6f09c6 0x310426ac4d51c0d) (w 0x2f542b7856d0646 0x68c0d3816f1736 0x27c6e84bd5860e 0x329204fc34d05a6)) (q (w 0xd365cd8bd50646 0x1f4c152809b1265 0xcc407482f505a6 0xa9428e8e50854b) (w 0xd3417a812b05aa 0xc1c1d880e91736 0xa9618383b11346 0xd360d583079a26))) (q (q (w 0x94c1a683971a91 0xd3615281ab1142 0xe5e15281ab18ed 0xe5c2b28563101d) (w 0xd360d58253069a 0x31d21cbc5e1100d 0x1c042f288990ade 0x69c1a68323100e)) (q (w 0x31da1a6c2a50356 0x175466f43b1854a 0xd341d881bf0cae 0x316c3df8ac28763) (w 0x2264403831f0ada 0x22842eb85db07ce 0xa941d8834d04a6 0xd3415287731bc6)))) (q (q (q (w 0xf9e62487768763 0x1c1228ece5d19a5 0x14722b1c70d0bae 0xec61a683b1037e) (w 0xd341d883230ec9 0xa943b981bf1cba 0x177c37f45d5869a 0x6fc2ea805f0e12)) (q (w 0xc8c6eb4307860e 0x195e15283b11132 0xa9432b856f1451 0x179438c46578baa) (w 0x18440047658e5a 0x9a458f8b549453 0x179c445888710ba 0x18ac4da8d4f1452))) (q (q (w 0x1c82315c0bb167e 0x18ac3728a2980c2 0x15b42b783231906 0x6fc0de8dc90aca) (w 0x5bc2ea8657036e 0x38a21a6c3b1069a 0x165a2eac2f50f7e 0x1514503862b86be)) (q (w 0x139c2fb892b0ab2 0x17541d889930b4a 0xbd44d88253060e 0x195c0d5834d0ba6) (w 0xd3671f87a4860f 0xec62e183e511fd 0x139e2778ad70935 0xed22eaca2f081e)))))) (q (q (q (q (q (w 0x37d21dac4fb0ade 0x5e437346578bbe 0x1efe53387108f4b 0x23fe3c081710eb5) (w 0x299e3bd81710ea9 0x1e963df81710f49 0x2b5e275848d0825 0x3400881cf1789)) (q (w 0x241c0f78e2b000e 0xbd44d885b9063a 0x9dc2e641ef8492 0x9de17a82b1057e) (w 0x221a1cbc3971139 0x105e226841706fa 0x336c483c3231bd9 0x195e32b85ee963f))) (q (q (w 0x2d5259fc2eb1bb5 0x3044436846d1372 0x21fc46787350e1a 0x38e440749b98bb6) (w 0x27c46144bd58aca 0x2c7c1a5880f13e3 0x1d441b4c4184a6 0xc1c3758db09893)) (q (w 0xd2c4f88c410ade 0x317263ac253163e 0xa5471787390b92 0x31d457a8ac30806) (w 0x27c4620856d0ade 0xc1c129834b0492 0x3884407434b963e 0x2c7c183834b069e)))) (q (q (q (w 0x19c454484ee8807 0x160c20884f307ca 0x236c4da84491276 0x170c36986d912fa) (w 0x2034400852706fa 0x200c40388151792 0x1f423683b08b93 0x176c43f87351822)) (q (w 0x9342e489b91b9e 0xbc416c82a5167e 0xd2c1a78e2105e6 0x100c2b6856f060e) (w 0x95448943b1963e 0x2034400852706fa 0x95640188151792 0x179c36984251619))) (q (q (w 0x1f42e183e5175e 0x22ec436824d08da 0x1eec38687351822 0x22c445087b910fe) (w 0x286c2c485db10ae 0xd3c17982f105b2 0x2bc43bf442593de 0x1c2c126806f1cca)) (q (w 0x9542128c1b10d6 0x286c15283b104d2 0x388417982f105b2 0x15bc183834b069e) (w 0x35c458f84030ada 0xc1c1a5834f1c42 0x254c5ea4255963e 0x94c58f8255060e))))) (q (q (q (q (w 0x21dc236872c84ab 0xd2e6e4825485e7 0x149c1be863716a9 0x222c443885d08da) (w 0x37ac2f3886f111e 0x259a1d8cb8d1a9e 0x353c2f38bbd00c2 0x2cc5ca83b10122)) (q (w 0x97410a8b8d05aa 0xa9417886eb069e 0x15b42b78323060e 0x24612982550696) (w 0xec628683770d25 0x17c436b8a210a95 0x316439c87b70b32 0xcd46de85850762))) (q (q (w 0x2c7c152834b0122 0x24618382550662 0x254c5d183b11b6d 0x9541988091066a) (w 0x201a048cb1f060e 0x22fa12ac80308ce 0xc1e04880bf0ae2 0xd2e43a846d0e55)) (q (w 0x2b643808de10ee5 0x100e18e85b68763 0x109614d80bf0da2 0x2fc2e4c571101d) (w 0xc1e1838091084a 0x109640a86df100d 0x2d4231bca670e5d 0x1b666318671837e)))) (q (q (q (w 0xc1c45f856f0fa6 0x5c43a647b9854a 0x1bac6918c348fa7 0x268c51b8b51063a) (w 0xc1c45f856f0f72 0xbac1788e14860f 0x100a175c0bf060e 0x2d6a183c29b0566)) (q (w 0xd3c54282a50ce2 0xc7c62d89f11846 0xbac14d83070ade 0xd6c1b58aca85d7) (w 0x22fc14d8402860f 0xbae17585710566 0x100e5ef82151805 0x351a3dcc1ab0ce1))) (q (q (w 0x79466642eb85d6 0x203e67882ea9007 0x289a4b3c2f11ab9 0x10044d08baf140a) (w 0x203c6fe8e589373 0x33bc45042eb85d6 0x27c65878378901f 0x200a50dccf30efd)) (q (w 0xc8c175480385e2 0xe5a513cc691443 0xa9404f80e90ce2 0x2fc0488a270ade) (w 0x27e17583311442 0x36ca1cbc403069d 0x27c4d1839705e2 0x289c19a856f0662)))))))))) (q (q (q (q (q (w 0x288405f809105d6 0xe5e510892a813f 0x31ca201cae31585 0xe5c2b786d90356) (w 0x395a36cc0bf054a 0x397413f8c5d00de 0x15bc4d1834f146e 0x1b64198809f072e)) (q (w 0x27e05f809105d6 0x1efc39b81850dd1 0xcd46d947a58f4a 0x27c17889a30f7f) (w 0x1b6419883970ade 0x27e17580bf0122 0x226a1cbc5e11021 0x1786463887908ce))) (q (q (w 0x27c513c5711255 0x184372409f9442 0x28de139834e9443 0x2d42533cb3516b1) (w 0x1b6405f80911346 0x1efa542c09f0ae6 0x15cc4d18a850dd6 0x1b6419880bf0122)) (q (w 0x27c2ba82eb013e 0xd9c1af83068123 0xc1e14e8c3e813f 0x393a36cc5710565) (w 0xa74071859b087a 0x29ca3dfc41f0ec2 0x1a543898a8585d2 0x1d9a544c65d0f22)))) (q (q (q (w 0x1bd2565cde91bde 0x4dc46b4ad98326 0x248c70785c295c7 0x1a8434c866911ee) (w 0x6543894b0f89c6 0x5bc0b4813916ea 0x5bc5658ae31596 0x1fec0ca871895c7)) (q (w 0x2e1c15f85b6963f 0x2cfe4f7829b0da2 0x29fc1598c510b6d 0x285c5154b558536) (w 0x4e45aa4a178536 0x285c3ca8a8901de 0x2f3c0488b3f017e 0x1e566a38cdb09b2))) (q (q (w 0x2dea46bc19b11ad 0x351a109c213142a 0x1e56048879515c6 0x2dee14c80e31431) (w 0x1a841fc815f1769 0x45409a8b8109be 0x2e221fcca8916aa 0x2fc1fc8e110bb2)) (q (w 0x1efc50c80b301d2 0x336c14d8ae3167e 0x351c3ca809109b2 0x26cc50a863e87f3) (w 0x6844c84795819e 0x2b8e06e8bda942b 0x5dc5aa81350e81 0x2d525e4c7670f22))))) (q (q (q (w 0x60c3288737026a 0x34da5e4cbc9031e 0x2f564f781d51842 0x12e45ab8d1116c9) (w 0x2f545aa84d9026a 0xacc2b78ca908ce 0x35405f8bc9193a 0x2cfc50b879501ba)) (q (w 0xfe40488cdb0536 0xacc64e43f99a8e 0x2412601ca7f167f 0x2df430449058966) (w 0xc9c1958d0b0402 0x306e14d82350636 0x207c41689051041 0x300e14d8c029847))) (q (q (w 0x1e4471f87411846 0x2cc5ba80df01d2 0x20b453f8d2c986b 0x295c4104c3f9a4e) (w 0x30fc620c1350e82 0x2cc38d84750f22 0x389c40f4c3f8ece 0x30d43b38c3f01c6)) (w 0x209c2938e670dea 0x30d605f871b08ea 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,126455515504777),(16,68915671629080378624761991),(21,370271081356612996638333846223948859146246),(25,65289410570967669760229511),(28,7822338328240803946633),(30,941344690761965702),(37,9187573052623585460403),(40,61057616845033001817571467),(58,188022327369750),(70,4316911943906366947368),(71,534854176828936409132123234440),(72,16644579511),(73,116560246309013),(79,1117015867320197303),(81,85837127803393394184757267),(86,279805884750272098667825020966),(95,1425454),(137,76473745663680668939780273),(141,85765866643483),(144,9335174031210079281335),(147,122407096840658888262115334),(148,8412728729037172129949),(149,139104932995265),(158,1040450275608092807),(159,105558351282222),(171,13208413754460270542886),(173,515045322516402924517489442863),(177,87421711753363),(178,720663362091008139),(206,106115422740637),(214,8412728714190879137937),(215,7896075754493575372886),(231,873790146729820294),(232,873792345753075846),(233,873796743799586950),(234,124804368777350),(237,14647165183078376472610),(238,873791246241448070),(239,873793445264703622),(240,873797843311214726),(247,9298280515572252205233),(253,972895730502123655),(254,10847144907794660253702),(255,10847144912192706764806),(263,1094498417932353582),(265,69519986919886462005698694),(271,594274090083935937877033230476),(277,10994736881380184383498),(285,4464634531777360429081),(286,1053937981860438154),(287,1053944578930204810),(296,864777995175854127),(298,8265105217604838694970),(315,9187564022332707479729),(318,9335174030106943537182),(321,16241639454),(323,7084382987553988771984),(325,5132063721132041249219137427275970),(327,11437247068317056942099),(328,11289920815357093109778),(329,8412557571359201657000),(336,837769598330101906),(337,133053122240658),(338,106115153797167),(342,29319845686869884500394006),(343,927847086958313519),(345,15705358563),(373,138555109679287),(377,8634040080387332194393),(387,1094492919300546707),(421,8486466127797655748697),(422,67705712670180088998838368),(424,80273610948675),(427,129205167022126),(434,14942313105852063088706),(452,102815008792721),(453,1035941177416278150),(454,1035947225669755014),(459,131953878524016),(470,1139544862318362829),(471,9298212923638247186507),(472,1008893188419747873),(473,1008911880251637793),(474,8929287110393790283914),(475,128656552321162),(476,9187505488733838868674),(478,1504253408134668358),(479,13245271208861257801798),(480,454634856302932895936409607748017654521874),(481,307042076882487431396084695084),(496,8302007728900404797600),(499,8486430102296889712670),(500,12987052816778052313120),(506,8412670175645416308881),(508,623996742056120849467177902177),(511,8892357580805304238225),(513,8486331036855090684078),(514,1974318),(516,599232500218713724553526886600),(521,72846193360509895997669536),(523,103371643597287042329468950),(524,12470512453668838203410),(528,117661972979858),(529,133055135768722),(530,5030592235062102064729209459638304),(535,9187505488733100589209),(553,810742502202245148),(569,747804643539490373091471999016),(583,1026942225639678146),(591,29319808824906934472876054),(595,8966081488009433268358),(604,138553498763357),(606,123314123386407213708361757),(613,9335079443521531822237),(617,138553499295900),(618,1116994972370608217),(621,626472924366146514227314466984),(626,1089984369185931311),(627,74961702814824861019668632),(634,194621209395299),(636,810743601982406702),(637,1090000867967975594),(638,16242262243),(639,125903880405126),(642,4316799350066922192914),(644,16711983320),(645,963870386016215063),(648,7261706826296608980219839304622159),(650,15906685155),(654,138549069479983),(662,1135020364116910097),(668,5132066197314019215469570044534936),(669,1080992019110232232),(670,74962293209714411527602344),(673,12618036865563303231567),(676,1099011915513651410),(681,1121530462131069129),(683,8486511180284925698087),(685,9003105611335123452051),(687,31435871654542306642878486),(688,9335151511563212128460),(689,138554169753616),(702,67707852753721205614714937),(703,1445717610041507888),(706,1008905284121591904),(709,931039112868091513011654033446),(710,1819518576525467666),(721,13724936101522781667380),(726,1139544311555596466),(727,702645114417979425),(728,1139544311555612853),(729,623997044361407791257462669479),(730,9298276039463032791218),(731,9298276039463032750258),(733,1020120928945452853645913292880),(738,1008885483583037465),(740,16912957615),(744,108208048306936699987705926),(745,1121520015226888345),(746,5030631860934444735308793803636880),(752,9150666047630171045977),(758,37783396393906147640672288),(759,1089970077414260850),(764,14351864145614343323654),(765,36573843362457421347078166),(766,14499438098204019736582),(767,14647012050793696149510),(768,14315123789751604543522),(769,14942159955973048975366),(770,15089733908562725388294),(771,3416349),(772,1094477526137757862),(773,9150620988537844391975),(774,3023169),(775,1544765462205054998),(776,3547439),(778,3285257),(779,3350793),(781,3481873),(782,10293733599277256081474),(783,3449113),(784,3547417),(785,3547421),(786,9335174031210683580598),(787,157784281120800),(789,134156727894211),(790,1292563883072208918),(791,29319698112917294823981078),(792,3186983),(793,11031603344631304355874),(794,9298028306845622304814),(795,8855148809893817745441),(796,3252579),(799,842273746773524627),(800,3055923),(803,1445681871819456550),(805,9150548936445525671993),(808,711649014735487006),(809,4464634540573453647904),(810,3449143),(811,133052987965608),(813,3547447),(814,1035908187906162790),(820,3547457),(821,1089951383434608754),(822,1121529912375042229),(823,1094498966614499475),(824,8301962680806214451247),(825,1916995),(826,3187019),(828,4949509608749678336012163389587478),(829,936828446482432033),(830,8412584591307564245127),(831,3481935),(832,3514703),(835,1080992019110232231),(836,2515308503280075497729613917339700),(838,3514711),(840,3383643),(841,1099011914909532372),(842,1080944184179867760),(846,111229477412218702269906977),(847,1139547611231781084),(849,702641815480746012),(850,1116972981198831736),(853,569520428081687583222958457026),(854,76473524289237686672859340),(855,7121204408760111603852),(860,75264598406563314047271062),(861,1445708812606111776),(862,1053922586415644778),(865,1139544862318485724),(866,7464483870335431241857682461565031),(867,10551785325185745502233),(869,73450729886136926427529384),(870,87421443252359),(871,1080969473349263407),(872,1859759),(874,36574286156395326617550880),(875,16645005533),(876,15436898479),(878,1026942225639629000),(879,36573843403009611417452576),(880,93700052924249073353416742),(881,616563661100750440629039333570),(885,869295344739156113),(886,837771247530205330),(887,1121529911972421813),(905,684627416971264024),(924,1026919683100868776),(925,1008927826257715356),(943,102816350994591),(944,1094493471136735379),(946,128655343943704),(961,1094493471136465043),(962,1121530462130938039),(964,819735405792378934),(966,837749804301860922),(968,864771402066083904),(969,1035943925054292115),(970,69520134534379144507187334),(972,927821796849270862),(974,963869287847886934),(976,80273610948698),(978,711654513233231905),(979,8633918497494601515146),(980,1589806406348177440),(982,4169450593402942259232),(984,282270278373146871828672757766),(985,86441553801710807428620317),(987,133605831123122),(988,1013423178809352239),(989,1135006073687965820),(991,74962366942651357987012755),(994,1026942225236975816),(995,1026940026280878283),(998,1661881594719895584),(999,34156139369260888915304480),(1000,12987052816778589241376),(1001,8264843959342521901081),(1002,34155991763780352531103776),(1003,68916704736828746720600217),(1006,8966090515553747280019),(1023,16913031354),(1025,8929093428670369226921),(1031,138554170409056),(1033,16241868891),(1050,16309330130),(1057,87971601817739),(1074,113262181089327),(1076,16242032718),(1116,11437373169657520111647),(1119,16913416426),(1121,128658297012326),(1128,13429788191944845393964),(1129,8855301948225745174700),(1130,12322934001327489499206),(1131,6752224489640446550161),(1132,11437373169657520111641),(1133,3383655),(1134,2941249),(1135,3383583),(1136,2629919),(1137,1445673074652561430),(1138,9150621011627119288416),(1139,9150621011629736509529),(1140,69518842983037269615321177),(1141,1116998270905163831),(1142,2398292919958622126102),(1143,9150666047626010296409),(1144,10552240204141474078742),(1145,36574286156398625823326246),(1146,76473745596118426715701408),(1147,3449209),(1148,1445722007819452472),(1149,1445722008624889912),(1150,837771247731761298),(1151,9297870667660967288857),(1152,8412692696941886718105),(1153,3383599),(1154,284755528844466903997535723542),(1155,16980525249),(1156,299615645461932312132019552281),(1157,13872496542763753201752),(1158,13577312604388730871887),(1159,1080959577744744497),(1160,34156139369264188121284678),(1161,36573843430029008950460454),(1162,3579082729848245256224),(1163,8855473062466563088465),(1164,3481959),(1165,7626800096939443895885715120914528),(1166,11142297321521979711530),(1167,281390219126316311108330459184358956596295704282497058),(1168,116009685147786),(1169,11806425149669892284448),(1170,1080949679992873053),(1171,87971601784967),(1172,8412683683694915035271),(1173,1917114),(1174,106114214731921),(1175,106393368057717874364260432),(1176,8965991420966902775942),(1177,118209782210714),(1178,11437526296992653131814),(1179,1022417731398590602),(1180,118211527385238),(1181,13208413754460270772294),(1182,14564352151),(1183,123708011438230),(1184,1121523864993988761),(1185,1139547611231568050),(1186,1013424278857834649),(1187,1121530463808848073),(1188,118208238706841),(1189,968361891486449817),(1190,963850593868234838),(1191,3514721),(1192,279803768724178326555694850080),(1193,1085473625350676640),(1194,1085491219751575712),(1195,118208171556999),(1196,16912957498),(1197,707150362641645626),(1198,1134987379708313724),(1199,6862904954082770862138),(1200,76472970819351584162988192),(1201,76472970819346635487969433),(1202,9335079445721964413122),(1203,8929264569304701395113),(1204,125906967806108),(1205,8412728724089973891266),(1206,3383607),(1207,1445722008624758840),(1208,1400655221998616608),(1209,19647073926779507122053142),(1210,16980418780),(1211,3449175),(1212,11677589535),(1213,26599578080272879938953242),(1214,3383639),(1215,3088727),(1216,26296202859679909463449626),(1217,15704965174),(1218,9150593984536427307062),(1219,2892119),(1220,9187573042176412975271),(1221,9150593972441799458873),(1222,102815075917963),(1223,14315123807345938333762),(1224,842261101920067731),(1225,1139547611231617208),(1226,133606032556210),(1227,16309330098),(1228,194068164771872),(1229,7932924192900087103622),(1230,842260551895662682),(1231,102815008735371),(1232,14430003350),(1233,118209782218911),(1234,1139547611231699122),(1235,3383631),(1236,29319698112943136233275424),(1237,118211795427475),(1238,1139547611231748312),(1239,1035923583082487942),(1240,16711983288),(1241,842274297670213779),(1242,3481969),(1243,6715331001493094449206),(1244,68917073721255861844885649),(1245,11806208971939372072977),(1246,968361341596418201),(1247,1116998273120780461),(1248,118761685803158),(1249,1035927975893524519),(1250,65289669010057027776749704),(1251,4464634531777360625696),(1252,2028448957264014187361744988487686),(1253,4612122915974116999197),(1254,13872496542762075086873),(1255,100615985512595),(1256,13208332681418425950255),(1257,96718529974000387191210001),(1258,13872496541113814548536),(1259,11437373169657520209951),(1260,7084261359569871495198),(1261,279794095952431733781381193750),(1262,2398328961401299927062),(1263,139102985822317),(1264,1008885487811026975),(1265,1008893187614048303),(1266,11437765008663691845682),(1267,1134986279256711215),(1268,1013416029702013078),(1269,1085491220020134095),(1270,100616656593031),(1271,138555110088899),(1272,571997214891525551191091675330),(1273,711652309847171095),(1274,1013428127551529110),(1275,864770298594459695),(1276,68009161628214152028225583),(1277,13577366650333239574576),(1278,8539496118570289373311757392994342),(1279,968374537145409671),(1280,1116992773347090489),(1281,927847086018789423),(1282,8412728726839155589314),(1283,9187505493132019597506),(1284,1116998273120706712),(1285,1058448728716075162),(1286,13872496542762007986201),(1287,299615645646426766220475121711),(1288,7084382990303103352984),(1289,75264635363109006095352008),(1290,842260551761551505),(1291,73450729886136376067539078),(1292,8486326530506415587462),(1293,1117005967889727535),(1294,1058448728715903115),(1295,515043509754858294182025461899),(1296,684626313499369496),(1297,102266796220470),(1298,995412079573213371),(1299,1523887),(1300,927825088202604561),(1301,1094477526070509718),(1302,123709555318944),(1303,9150598488137598763160),(1304,123708011438227),(1305,8855450584058294812829),(1306,1094477526070542490),(1307,869295894897696928),(1308,123709823721632),(1309,139104060383445),(1310,927841582420713503),(1311,123705729695889),(1312,3579082729848245190688),(1313,279807093454708262015361998880),(1314,10671570967),(1315,819741998902067247),(1316,1013412731167121555),(1317,1121530462063894697),(1318,136905573990569),(1319,19647110851799450076315670),(1320,16107651184),(1321,16108044400),(1322,995408229403074696),(1323,3579078226246335963158),(1324,10551929440923711389721),(1325,1094498968359362743),(1326,1013430876196315281),(1327,123708816728209),(1328,29319698144468883111936022),(1329,8412728726838417309849),(1330,10551803340134145040406),(1331,8265010628267090763823),(1332,87421443293329),(1333,1099011914909311159),(1334,102815075917981),(1335,96718234826095207838384153),(1336,118208238706823),(1337,299615645461891771489036132384),(1338,100616052662425),(1339,5866771764703841624203),(1340,544988887400325145),(1341,226503757856800),(1342,2398328948755641090070),(1343,8966176068551893532811),(1344,138554170064950),(1345,869295894494970001),(1346,299615645461891771488432029721),(1347,819754099772031030),(1348,326709291443578763060133405436107263696928),(1349,3579082729848245190685),(1350,87421510426771),(1351,119311374639250),(1352,123709823844433),(1353,123707608785053),(1354,106390084321065885076029457),(1355,1013430876330262673),(1356,73450914385104509913620614),(1357,1121529913046130869),(1358,869287647553724561),(1359,1013428677374058641),(1360,12483739702),(1361,134156727500883),(1362,238048629948448),(1363,194068164837408),(1364,10671570977),(1365,65289927304997658451706002),(1366,36574175471422335722389542),(1367,102816350986390),(1368,1950088878576943126),(1369,69521204589670402503540930),(1370,118211594469465),(1371,1121523865061089449),(1372,111225344855148633803726895),(1373,10551929453568162258970),(1374,616567892894588977933727752392),(1375,1121520017039089872),(1376,623996742240588306150480822446),(1377,8486331036855090659496),(1378,29319845722928921377816598),(1379,130307229155533),(1380,1121529913046163637),(1381,864778000075071521),(1382,1013428677173059743),(1383,869295894964723857),(1384,869296444452053046),(1385,1139544312227045589),(1386,1657439569421598768),(1387,72846193360509894789431449),(1388,7084198295981418356761),(1389,76473561164708137047490754),(1390,102265051635847),(1391,100949475365906288218857546),(1392,1094475876803010707),(1393,64986515001748312434982998),(1394,1094492920239800467),(1395,968388282987135111),(1396,7969961822627082592394),(1397,911200341774156197037389709401),(1398,10738720791),(1399,188570606698528),(1400,100616052662407),(1401,123709487833241),(1402,72542670448848202592682128),(1403,1135009370477772934),(1404,34155991687204313848217632),(1405,873796744135131270),(1406,972895731106177177),(1407,1441205211435040793),(1408,9187505488733570433170),(1409,8966135548799832473746),(1410,8486470663288824971398),(1411,1040432681274695830),(1412,1139544311555875029),(1413,972895730301067417),(1414,562165413741641321675455296180960576946210),(1415,38219199401075877707236701706165542944),(1416,1085473625417711761),(1417,827043686533867342118183862342),(1418,1445708812874612768),(1419,76473192009122789901680778),(1420,26296534905579585849786399),(1421,968361341193633882),(1422,684600475714592801),(1423,7084387477404552478753),(1424,118208238706835),(1425,968376734960574611),(1426,968361341193633816),(1427,1099011914909311131),(1428,8855274904080005603375),(1429,15369437304),(1430,15369625702),(1431,128107534688406),(1432,1445686270402904102),(1433,1008885487811289135),(1434,67706967066798643294625839),(1435,9187577545775906037912),(1436,40379965858546098256202319312769507484),(1437,963870386017198219),(1438,58639691477383589835980938),(1439,8966171588593846730898),(1440,1360178899908419626),(1441,100615985512601),(1442,716156463526002778),(1443,1860017436120891414),(1444,15033409632),(1445,1080943082922958895),(1446,1080977169931173935),(1447,86871082917935),(1448,113260302041135),(1449,16913121358),(1450,623996742166801316111747072139),(1451,16913399920),(1452,1008893184392683567),(1453,16913268832),(1454,138550679658550),(1455,16912924726),(1456,16913317990),(1457,138553499009120),(1458,16913006656),(1459,113261375897744),(1460,8633913992795529724042),(1461,837768498281513018),(1462,810742502202261534),(1463,864790096045736000),(1464,102815008759955),(1465,977382834636529814),(1466,7084391984856363483200),(1467,8486466149785069477952),(1468,121510397894802),(1469,69521167570066619963170950),(1470,101716571013289),(1471,1080977169931051089),(1472,138548934877277),(1473,8264857502583775559738),(1474,123705729687702),(1475,1099011912761753775),(1476,1116976276981891161),(1477,36574175471427282584936465),(1478,927843787483856943),(1479,968389380350853254),(1480,968361891486474387),(1481,73450730012249808406995078),(1482,1008919575893114927),(1483,819734302320672815),(1484,64986920911189875237208202),(1485,1135013221251162159),(1486,113259362074671),(1487,1053921484756082735),(1488,684626313499500568),(1489,1974499),(1490,9298172441827256565916),(1491,7195099482442733838508),(1492,138553297805468),(1493,1135030814645682332),(1494,1121502421899878560),(1495,8412728724089973784721),(1496,9187577558973266985127),(1497,12987016787981905813536),(1498,16912728094),(1499,1013431425616298014),(1500,13577348635934797389872),(1501,111225640025577860217970735),(1502,12483543070),(1503,15704768542),(1504,138550948642846),(1505,8892393620597372297385),(1506,1121502422369714342),(1507,72846193360509896266252482),(1508,2810231495502809888390414813487902654974402593),(1509,9150548930945954291766),(1510,1121523865061171383),(1511,1117015867252736089),(1512,7896134288640320413774),(1513,5829855740962542395422),(1514,623996742166607659126263726214),(1515,1049465171041706152),(1516,1103483076057931942),(1517,6752183951195412414550),(1518,1094503367748239538),(1519,8929061902373466046630),(1520,1085491218744606873),(1521,968376736504078470),(1522,255044967790932805512935505942),(1523,8855364996965891448886),(1524,7121262966551994310710),(1525,564568668109031520007813087392),(1526,68917073721255315042222240),(1527,12987016787981637378080),(1528,716156463526002742),(1529,1008925627905581208),(1530,1117027411990945979),(1531,128657693171867),(1532,9298167906338033598497),(1533,9298086833846011830353),(1534,616567892451844588970341572791),(1535,108202698242195238399959087),(1536,114912791191690),(1537,601708380223371392072176255115),(1538,9298194954321929101383),(1539,824246703410618515),(1540,75264635363083714307678358),(1541,7084252339176946802713),(1542,7121168378859754864656),(1543,68917073730262514229903520),(1544,9298276032309361516649),(1545,824246703410593945),(1546,1099011915244781735),(1547,136904768422069),(1548,8265069165717538734161),(1549,5132051337498636936644635561001099),(1550,128103306305670),(1551,968375087236792473),(1552,76171477315281164759933111),(1553,4908873020452536791557345403707414),(1554,623996742166819330510323900585),(1555,68917073748281861346967709),(1556,73450729886136926427553966),(1557,124806650757288),(1558,1026919682631073959),(1559,8412526040113757872262),(1560,13872496542763753201720),(1561,123615100178952994481725446),(1562,21011227162732408465780757969674995827805530882080),(1563,1094477526137757831),(1564,1139547609755197624),(1565,7158160953350030549130),(1566,75263934283211826116313222),(1568,3894685680326817595437602956369942),(1569,837755303000948871),(1570,138554169868318),(1571,13208413754460270772262),(1572,188030850195478),(1573,1013416031379914905),(1574,4464580488031405129753),(1575,1121521114201645228),(1576,1094498966815826101),(1577,616567892008974100318041473176),(1578,810742502202212376),(1579,1053941280395296874),(1580,1026919682631098536),(1582,927840490828922958),(1583,8486430115490425069607),(1584,128656686399566),(1585,1008919576832639023),(1586,1441214007527989280),(1587,1139547611231748280),(1589,87421510426759),(1590,26296534901072137126412313),(1591,1441187618577702937),(1592,15033172027),(1596,1099011913835569335),(1597,972895731106341011),(1598,124806113878154),(1599,14362820694),(1600,123708011438234),(1601,963857191340261423),(1602,963865988373282902),(1603,1950111969327906841),(1604,1441218407722131481),(1605,64683435023644910116978774),(1606,16242098262),(1607,747805852612901954708832616486),(1608,1121530462734844057),(1609,1013428677307007121),(1610,68917073725751215135105169),(1611,118210453299353),(1612,963817603619627039),(1613,13577312602188029632529),(1614,1094498968627724434),(1615,1121529912375124149),(1616,68917073730263064254103705),(1617,8412728728487013326993),(1618,1974458),(1619,299615645461932311582263738393),(1621,8154397742013869195409),(1622,616563056637867653262143127709),(1623,75264044999732556069077149),(1624,9335174031210683621558),(1625,14942159963120948469778),(1626,1139528366421622812),(1627,1085491220019667089),(1628,7896026205551489368087),(1629,1013430876330533009),(1630,76472970819351583693226144),(1631,100615985504289),(1632,963823652813062173),(1633,64684283546847403920375894),(1634,9335147005214604058805),(1635,194076217974816),(1636,1139547611231354985),(1637,12282405030),(1639,75264044999739153810210976),(1640,76472970819354333076275345),(1641,2064618),(1642,1441218405574565920),(1643,16913465464),(1644,1982589),(1645,2064626),(1646,1135043453593067613),(1648,170978420654112),(1649,16912613392),(1650,76169411027718040785748122),(1651,1135020364116910111),(1652,927827288299659292),(1653,1099011912292032595),(1654,86867459039279),(1655,128657893859424),(1657,1117005965338992671),(1658,138550679789622),(1659,3210026233041166532633),(1660,75264635291046463315312792),(1661,279800745413397015364444094489),(1662,927841589400092719),(1663,16912678936),(1664,133051108532248),(1665,1135020366399242287),(1666,1982698),(1667,864770297587687455),(1668,864777999537930287),(1669,68915413320611903885770907),(1670,16242262107),(1671,16241918016),(1674,1139536062601035915),(1675,1139533863577780320),(1676,16913186902),(1677,15705227350),(1678,36573216069575573701394463),(1679,289712426013869455805281026054),(1680,128657893621851),(1682,16242311280),(1684,15705161806),(1685,128655746097216),(1686,15705047104),(1687,29319808829428677183012893),(1688,96723215973965195295186976),(1689,1080950779504353327),(1690,1116979577060188207),(1691,7158165463545855164550),(1692,106695304504319689517031456),(1693,15705350259),(1694,34155991763780352463994912),(1695,1134986277444886544),(1696,279805884528888647386187292704),(1697,68915671611059932532818076),(1698,2064443),(1699,2064570),(1700,123157785583712),(1701,15033909344),(1702,927827288299634705),(1703,12483428368),(1704,927843788423381039),(1705,138552290164795),(1706,36573585126071831024295968),(1707,12886425664),(1708,927827294809350172),(1711,1008893187614048335),(1712,8966158054153451397289),(1713,26296534905579585044480031),(1714,7674768860558251925640),(1715,8928926755895965884507),(1716,1117005966950203439),(1717,86871888846983),(1718,128656685899854),(1719,1876154),(1721,102264380407942),(1722,1134987379708313691),(1723,1597626),(1724,55617266144289887205113992),(1725,16912449595),(1726,16643981371),(1727,594275900520839484670094860310),(1728,1117005968963469343),(1729,1094492919233421465),(1730,702640713217089569),(1731,55314186107630342338822174),(1732,8634098644228005576842),(1733,138554573144176),(1734,113643491624268673533354039),(1735,1135020365459718191),(1736,9150512902143969075257),(1737,74960116241692341310070841),(1738,65588395115154036838752288),(1739,8855401009271242760281),(1740,1121530463137374361),(1741,1876093),(1742,1080962878159519856),(1743,138553498271835),(1744,15705309280),(1745,238048629948464),(1746,1139516271390883868),(1747,76471642482576060695453727),(1748,1121529913448792245),(1749,7084252339176946802719),(1750,138551350747200),(1751,58035339130936131205513280),(1754,1035914782559559727),(1756,1035907085978165295),(1757,113260301598767),(1758,139103456207016),(1759,136355146842232),(1760,138550948528144),(1761,1080977170870698031),(1762,16644915320),(1763,15705358438),(1764,16980459713),(1765,8966144558197707735208),(1766,133605830860978),(1769,128655344189494),(1770,1053941280395296893),(1774,1134993975838105617),(1775,138548129423407),(1778,138548129161247),(1779,8855301930079440609313),(1780,864774697848676383),(1781,12483493912),(1782,1982650),(1784,16241590296),(1785,3579078225696647274521),(1786,98967590600794),(1787,15436562534),(1788,128653061742616),(1789,15704719384),(1791,711654513232846881),(1792,8486466100303824625687),(1793,8855473044873370263623),(1794,9150512885652569923662),(1796,869295894494961809),(1797,7895891089862395871265),(1798,102266662387880),(1800,9298275989428407902297),(1801,9298122867041077305433),(1803,113255737843743),(1804,138552289910815),(1805,871584749913088801011032358944),(1806,711652313672720417),(1807,76171292622639005684916402),(1809,8855139800492855271457),(1810,1089973376754573478),(1813,6789212565475876470904),(1814,8929093420972781052018),(1816,626472924476817994559859818664),(1818,131957100331120),(1819,1695930),(1821,111230326070529735120338992),(1822,7674714824509750386828),(1823,87421711687819),(1824,13825949774),(1825,9150593986187239162008),(1826,1022435325195247754),(1827,9335174031210079256727),(1828,39881018436192440570876604477742506006),(1829,569499569941812585572673511446),(1830,12483543087),(1832,76473745663680668939780263),(1833,599210131327383569939281731606),(1834,10469466140),(1837,65289927187904618030137497),(1839,5111783787408652625982233968566452),(1840,111225640025575111036100625),(1841,1035937327380496551),(1843,34155991763778151293124625),(1844,128653062021144),(1845,702640713217318928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576215,get4 s2576215 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576215 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30d461fca171a1d 0x2b2c5ba8168986b 0x2d0a61acc3502de 0x308c6d24c5b96ea) (w 0x33c3c88c411806 0x1d9c61f80b301ba 0x37461f4c2398b6 0x308e6118467103e)) (q (w 0x5bc6098da70ecd 0x1d040998dae987f 0x31065ba876702ee 0x24461a8c23187e) (w 0xba43724c2387f2 0x30d62938a731cce 0x1cac48b82e9161d 0x24143924917986a))) (q (q (w 0x300a61ac7230e62 0x30d43874c038016 0x221a61aca7305d2 0x22dc43a8751120a) (w 0x245c71f8c03186a 0x5b404880b301d2 0x1c3a482cc23017e 0x1c443928a57065a)) (q (w 0x30d60598a7305d2 0x30d43bb832d1c95 0xba46f84c358166 0x15bc4594c3f94e6) (w 0x2c3c1f588630bba 0x30fc39588b705d2 0x2444828c35142e 0x177661183f9017e)))) (q (q (q (w 0x37c2b78e490ed9 0x88c03f49058166 0xb3c0e188d3061e 0xf941f5890502da) (w 0x253c12b84e303e2 0x290432f86671206 0x8a41968917068e 0x2c5c18d83270466)) (q (w 0x2442ee8a890532 0x308c13383f909b2 0x295c39245dd817e 0x1dda482c7110e1e) (w 0x24141748a731c96 0x221c2ef88b6920b 0x37c41748a73122f 0x4d448280b3142e))) (q (q (w 0x1dda587c0bf0272 0x37c41748a731c02 0x4cc09b8a17120a 0x2c3c5448b7b012a) (w 0x308c05f80910bba 0x37c453f8df88bbb 0x23b2482c4751712 0x3a43888905022a)) (q (w 0x2f3c23a82670166 0x11d46f848ed89b2 0x2dec38988ed142e 0x13642ee8475179e) (w 0x1c3a2eecc23017e 0x63c0ca8acb14da 0x308c04885dd02de 0x34142b7885c8bbb))))) (q (q (q (q (w 0xa0c0378e530bbe 0x2d0c06e8c0311db 0xcb405f80b30bba 0x277c5dd490587f2) (w 0x12ac47b89b51216 0xd1c52086630cca 0x2fc48b82671217 0xfe448289df942e)) (q (w 0xcb435149059846 0x33c32887a114ae 0x2d0c48289df0166 0x24162ee8c2307f2) (w 0x57c27183eb0ed9 0x197c33388df129e 0x327415983470ade 0x2cc06e88ed0536))) (q (q (w 0xb4a476c00b04ce 0x245c53982d9062e 0x4e409a88ed142e 0x4542ee8c23017e) (w 0xa6c64e48ed920a 0x2a26196813a93bf 0x245a587c0d5019e 0x99c5878a171216)) (q (w 0xfe448288ed017e 0x3232476c5dd1846 0x21a2482c0dd1806 0x160c485c3eb0ade) (w 0x34143328527136a 0x241450b8347122e 0x177405f8c2304ce 0x22b2482c8ed08ce)))) (q (q (q (w 0x37466149179a76 0xb3c4818b40961f 0x31641a382f70cbe 0xc9c439832b0452) (w 0x2f6c14c8b7b0636 0x99c1fc8905161e 0x119c2ee80bf1846 0x15bc43b42cf91da)) (q (w 0x1bc2f1885b120b 0x3743b7886f1683 0x2d0c18b8a189687 0x32325a1c0bf0272) (w 0x2c3c50b8bdb16f6 0x23b423382cf1686 0xcb439b42cf8bba 0x5bc2ee83f91826))) (q (q (w 0x308c1678183031e 0x4e409a87368bbb 0x2c3e06a8d8691db 0x2d0e09b81310d45) (w 0x2d0c39b81330ca1 0x63c0c185dd11da 0x3492167cc23059e 0xcb43aa45dd9806)) (q (w 0x3a43bd888b14ae 0x34922eec0b30bba 0x23bc2ee8bbb942e 0x177616783f909b2) (w 0x3542f08d7f0ef5 0x20ac26c80b301ba 0xb3c2ee8bbb0122 0x304e4928a788bbb)))))) (q (q (q (q (q (w 0x2eea323c647068d 0xcb4609872f019e 0x20ac1fc85dd0d2a 0x17822eec2cf0122) (w 0x2cc52b88ef01ba 0x1d544458d25142e 0x136409c81350ef6 0x1a5404a8bba91df)) (q (w 0xb3e16785dd11de 0x135453982e91bd5 0x2fc0488d571bee 0x35472644d5859e) (w 0x135616780bf09aa 0x39022eec7cd0b05 0x24ac2ee83eb0ade 0x2fa3e6c52704ce))) (q (q (w 0xb3c26a816d1c9a 0x60c0b48bbc89ab 0x1c6a477c16f1aae 0x23bc26a4a5795b2) (w 0x1c6a26ac2cf0122 0x5ac3a080d50312 0x1d9a477c16f025e 0x6844324ad99b56)) (q (w 0x374726816b1c6e 0x119c23a8c7f1bd6 0x355c05f8df70f9a 0x1c3a3e6c091059e) (w 0x1c4a5ddc12f01aa 0x5aa587c095161e 0x35ca5ddcbbd1776 0x6545dd8bbd0426)))) (q (q (q (w 0x1f340b7818f0306 0xb3c04884d51aae 0x13541678a5089ab 0x1d242598bb2859f) (w 0x15c468244d590de 0x8d418d829b0f9b 0xb5416c83449777 0x19a446d815703e2)) (q (w 0x289a35fc6c90d7e 0x166a364c2cf1776 0x306c3e64bbb8836 0x30d609c81351847) (w 0x22142b88a6b1a19 0x30d661a85070a1a 0xfe416786c9144e 0x2b8e57187128d93))) (q (q (w 0x30fe11b82990635 0x1e842ef89df0cd5 0x15c435e49df83aa 0xc3a3c6c78d0bca) (w 0x34dc0ee81e101e6 0x27e222809f15c6 0x31623c6c78d13be 0x264286863f0402)) (q (w 0x34144efca5b14d6 0xc6c19382b30656 0x289e5138299187e 0x80462c89df122d) (w 0xc6c19382b30656 0x38c14c8c3f0c7e 0x244513878c8c7f 0x1b2416783f909b2))))) (q (q (q (q (w 0x1e3626c878c922f 0x2743e686d114b5 0xb6427988f293bf 0xb4c2cf85a103e2) (w 0x149c6f6859b05ae 0x25404e89df1bee 0x1b2448b878d0136 0x1cda364c2cf0122)) (q (w 0x1e3656c818f0306 0x23ce40e81830ed9 0x289e41381830eed 0x4bc0c781950e1d) (w 0x5aa477ccbf11de 0x60c3284ad9812a 0x2b8e3c68c410266 0x22f262dc1831aad))) (q (q (w 0x31a640885e50ae2 0x31a461a89df0d29 0x1b2416783f9122e 0xae4082830e859f) (w 0x1d8416b80a10402 0x38c14e841f060e 0x205460188ca820b 0xc1e44785e70bbe)) (q (w 0x1d641338bcf1a5d 0x30fc19687db0f2a 0x179c2ec8815119e 0x1a9426c888f1b8a) (w 0xb3c41788c7060e 0x29fc46543078122 0x37142f385df102a 0x41445f43f9911e)))) (q (q (q (w 0x4165bd8c3f0c7e 0x41431fcd7d1029 0xb3c18383f90d4a 0x4e435241058122) (w 0x15bc6c04307826e 0x17644678dc5186a 0x277c3ca47db911e 0x37cc39987db0d4a)) (q (w 0x414183877f10fa 0x2dea45fc2cf111e 0x22fc3ed86a513be 0xb3c08283070efe) (w 0x1a92082c2cf0c7e 0x1c2c3bf8c071c7e 0x63c0cb81830eb2 0xb3c417810502de))) (q (q (w 0x2dec04f41058122 0xc1e2b28d04859f 0x1cd23edc5651051 0x1e5443f8781093e) (w 0x257442c82cf1876 0x176426c809116aa 0x285c059829b0636 0x1cb2167c1050ad6)) (q (w 0x300c25980dd14f2 0x15941968b170ea6 0x15ac50b87db059e 0x178c08280910536) (w 0x127e6528104859f 0xb3e0828307059e 0x8ea3edc56519a5 0x168406e87251712))))))) (q (q (q (q (q (q (w 0x2e8c58b8a6b1806 0x15ac50b87db0aca 0x2084183849f0536 0x8ee0828091059e) (w 0xe2a167c1d3162d 0x2d545ea439b8736 0x22fe5bb881c893f 0xe629b80390751)) (q (w 0x41248bc09f1299 0x15ac50c49df860e 0x161c1438c2896ab 0xf541bc85370072) (w 0xa1e3178bbe8073 0xa1c23a8df91711 0x24f422b803907ca 0x2d5468580b301ba))) (q (q (w 0x16dc60d832b0be2 0x4e409a82bf0dae 0x108404f804d0092 0x1edc1af809d0a1a) (w 0x24414d8a5b14d6 0x8ec08a810509b2 0xe649582b313be 0x27e04d809d0b3d)) (q (w 0xe601c85650209 0x8ee0cb81950dc9 0x2aa414181831a1d 0x2d0a143c0910072) (w 0xf566208139031e 0x1e440ca8b0f02d5 0x23bc0ae816f0a6f 0x24401c816f15b2)))) (q (q (q (w 0x4d457149df850e 0x277c6f68ad98f1a 0xa1e01c8091050e 0x2b2c3ca832d1791) (w 0x316c5de49df8f1a 0x24455489df15c7 0x14da143c2870072 0x2440ae88ef0426)) (q (w 0x2b64571453782de 0xa1c29b80910072 0xe6082856b0072 0x36143a0818d0de9) (w 0x1dd40c18824850f 0xe41fc86a48a6f 0x2052477c9cf07f3 0x37cc39949cf8bce))) (q (q (w 0x273c5bd879510fa 0x23bc3bf8183111e 0xfe40488039105e 0x30da1fcc1050ad6) (w 0x2ebc5a847959842 0x273e012845e91df 0x277e1b6855915b5 0x2c3e469822300f5)) (q (w 0x1aca5aac5ab1775 0x169c55e4b779b46 0xa7420f859e96f7 0xd7c1ad8458853b) (w 0xb5c06a830e86b7 0x7740e781d31a6e 0x391457241d383c2 0x2be227ec4fd03aa))))) (q (q (q (q (w 0x27cc65c4ae584de 0xfcc356896a93e7 0x22bc42a837887e7 0xd6a5c4c48108fe) (w 0xe044b24bbb8902 0x3f44c98ba88703 0x7dc49a4bc98362 0x301e0c586e49807)) (q (w 0x47e08f81230bf1 0x1c82091c0d714d1 0x6443734a6988da 0x300c45a4c29830e) (w 0x3843c14c038fea 0x301e603870e8f07 0x116a61acb3b02d9 0x92c02c445b870a))) (q (q (w 0x293450885988497 0xc2c4d84a118b9e 0x204261fc1ed03ce 0x316e37988011936) (w 0x13aa634c1a509d5 0x4e434a4c738356 0x28144b04c75826e 0x32361ca845898ef)) (q (w 0x22ae455884f06f1 0x2c0a654c0d31709 0x2c0e1b0835f0026 0x2aca65cc139147d) (w 0x8e40e84cc3886a 0x44415c80ae999b 0x30a46034cdf8216 0x1c640c3873e980f)))) (q (q (q (w 0x342e47587e099e3 0x1b9e0bf81750dcd 0x387439385c50ee5 0x23ce479885e8b8b) (w 0x2efa686c1831041 0x65c4104d1180de 0x34343b84d138dfe 0x1c940c3874a9a1b)) (q (w 0x1dc40ba874a9a47 0x1c6c0b887669a4b 0x5ec3874d278e82 0x2c7658e88209a5f) (w 0x206a57dc0e715f5 0x1bc2024d3b82f6 0x31bc05c88e29ab7 0x31be03086f491c7))) (q (q (w 0x35761b6836f099d 0x1c026b8c1991291 0x8ee11d87270322 0x2202140c2811759) (w 0x20d44f84d7d9a1a 0x24cc621838a93e3 0x310e074845f1752 0x3a4499814902d5)) (q (w 0x35fe20384ee8293 0x36060f685070b6d 0x386a6c3c41f0541 0x217c3b6872102fa) (w 0x101c6618bae9b47 0x13bc2b880bf173a 0x2fa661c8850356 0x25c3764da58ae2)))))) (q (q (q (q (q (w 0x369e17d8c1e8ddb 0x32aa509c5091425 0xbfc6c34cab8796 0x1e142e785970b32) (w 0x36ae0da8d7e9b0f 0xa82697c1751a5d 0xc0c51b4daf8122 0x25141ca87d6946f)) (q (w 0x2a7e2038a9e928b 0x20743b6817f0df5 0x24a61c289289b63 0x20843a5818f1101) (w 0x1d340ba87729b67 0x24aa3c6c78d1046 0x18b40af4db78622 0x29c068810a8c5b))) (q (q (w 0x13bc0d48d4e9b9f 0xba457c83e507de 0x2fc392852704ce 0x15c44a288871116) (w 0x2174188856d0aca 0x3514262888512ca 0x2a7c0308d4e9ba3 0x2a7c6f54dd79bd6)) (q (w 0x5142e18d4f01ea 0x181c47b806111e2 0x197c330866311be 0x3d608d8311068a) (w 0x149c07a82e91bad 0x15b44438d5b1116 0x13243a58dd10ee2 0x223c410888112ca)))) (q (q (q (w 0x12ac2f3888510ba 0x3d66db8d450622 0x166208dc36d0e75 0x7b4283850d0542) (w 0x202150c1490996 0x4440aa89bf11a6 0x222c4a88da48e77 0x1db41f5877a91e3)) (q (w 0x356e1338da4937f 0x159444585271a7a 0x21744478821110e 0x3d42b684ab0bce) (w 0x3ac0fd40f59b6e 0x37460c586fe83f7 0x1324277874b175e 0x221441088810982))) (q (q (w 0x351407a816f0bce 0x20840c7874a9baf 0x375c07a85e71bb3 0x14dc3c182a09bb7) (w 0x99c1a142a18996 0x24e439d810a8a6f 0x35c01b85710292 0x179c58e8d131a1a)) (q (w 0x375c6ed85650542 0x5bc6db8d450622 0xb2c508403781ea 0xacc47a8bc90b32) (w 0x2594297839f165e 0x16942e585091326 0x3a415b830a81eb 0x1dc43138a648543))))) (q (q (q (q (w 0xa842f388210e96 0x23d40598bc902de 0x14244b2839f165e 0xb642d28a4d0b96) (w 0x1594509473b9326 0x169439d811b0f07 0x306457c473b8ada 0x208a532c8231136)) (q (w 0xa8252bc23b14ae 0x23c441042a18fae 0xb6463885e710ba 0x189419c8c2a8faf) (w 0x31c4565830105f6 0xe6459782a10fae 0x132426684cb0a66 0x264c2558db70e76))) (q (q (w 0x16942e58a4d0a12 0x2eca01bcd45006e 0x107c6d742a1954e 0x7b428388350b32) (w 0x14341bc473b92ca 0x1cee26084c50e76 0x15b42f38cc3006d 0x6fc6bf47d79b6e)) (q (w 0x1cec3eb8b51106b 0x36dc1888571017e 0x2c6a39dcd45006e 0x69c0b580d7143e) (w 0xf442f38b9d1b76 0x2acc21a84d10796 0x2fc39d811b0ada 0x1cee01b8db70ae2)))) (q (q (q (w 0x1dfc3bd893b0eed 0xdc19b873a8faf 0x2e4316473b9a8a 0x29346de8d868c5b) (w 0xc4401b873b0b4a 0x11fc4b240379a8a 0x23c61888ca48e77 0x1cea50fc5e3114d)) (q (w 0x824364496992d2 0x1fac06e8b0705aa 0x19a41a282d905be 0x137c13386a1017e) (w 0x1d2c445818f1516 0x179c44788211102 0x12ac4b4811b093a 0x10ec2318d450622))) (q (q (w 0x24aa364c8f1006e 0x24244438b078ada 0xfac58e872505d2 0x2084440888b1202) (w 0x179c442885d111e 0x23c436484c9099a 0x1b2601b8d450622 0x247a478ca010691)) (q (w 0x15b426888870776 0x14fc3cf88830bd2 0x1a6447b869b136a 0x12ac42e83eb09ba) (w 0x159444583371102 0x2214447873b1b6e 0x118c6a286c90bce 0x379a364c0370876)))))))) (q (q (q (q (q (q (q (w 0x2ce46dd491f87d6 0x159c29a856b017e 0x1fac16c8c670622 0x1a843348aff05ba) (w 0x118c3a5818909be 0x12046a288810956 0xdc36484890e4a 0x6545204b1b9042)) (q (w 0x9fc5d64b3984ce 0x29046ad888a9987 0x62423188211636 0x220424487250e96) (w 0x12042558db70bce 0x51258dc0370d92 0x2c4c052837f023e 0x1ad435b867503b6))) (q (q (w 0x243469e824311a2 0x188c4d389b50a4a 0x1a8434b869b18ce 0xfac5d98211060a) (w 0xcd4198888b1bea 0x221c0c48b1b0256 0x217444087250e96 0x179c41d88830f3e)) (q (w 0x12ac2b684d10776 0x3514240843b0bd2 0x14fc01b86c90912 0x2ce4412411f9b6e) (w 0x22ac2b88337017e 0x132c2b288950e52 0x12146db811f099a 0x10ec36484810912)))) (q (q (q (w 0x12ac6a2803708c6 0x27bc5dd84ce806f 0xda08fc36906d6 0x2b0201bc3111aee) (w 0x1b921bfca6b0536 0x61c0c587131972 0x23b451f8c288ceb 0x57433a870f0d46)) (q (w 0x1cda33acb2314e2 0x349c6978711030e 0x1aae21a86aa8d93 0x225651589cf142d) (w 0xba4476c3ef15f1 0x6940d4873519c6 0x1bc5db49cf82de 0x20c46088267139e))) (q (q (w 0x17645ab886d119e 0x15b42b8820f0aca 0x273e5d484d319a6 0x134c2b686ab174a) (w 0x1cd24f7ccd31752 0x2e942318483150a 0x2d5c46788311176 0x15c410785650bb2)) (q (w 0x134c669856d0d56 0x36b2560c9cf1752 0x2c6e5d284830cea 0x2ce63ad81751061) (w 0x2c6c364848313dd 0x1aac6a389cf1582 0x134c5d48cd30ada 0x1dc45798724939f))))) (q (q (q (q (w 0x1c924f7c175030e 0x1bfc2df81bb05d2 0x26d45dc8c9b0bd6 0x3194331866511ee) (w 0x2b06133852702de 0xba43f58e5b0e49 0x16fc23182d905be 0x26d45dc85eb0b7a)) (q (w 0x3194331866511ee 0x83c1338ac113de 0x221c44585270ae2 0x2084669856d0aca) (w 0x2174448888f0e96 0x17ae2698ba9139e 0xa342798bf50b31 0x196c46d89e50a26))) (q (q (w 0xb8c2e186db0da6 0x304439a87f903ee 0x17645ab88cf1176 0x6ac5d284630906) (w 0x351c2b8820f05d6 0x15b435585eb0aca 0x273e5d484d319a6 0x1dfc3fb811d0d8d)) (q (w 0x2eda363c7330eb2 0x83c4e785d919ce 0x334c2698ba90ae2 0x1b6c32d86e0939f) (w 0x120c39282e30b86 0x149c0d58ba508c6 0x33b444381f71116 0x223c3f58571041e)))) (q (q (q (w 0x1aac17589cf10ba 0x17ac669856d0aca 0x1bc2175c4d31752 0x191c2f5c70303ee) (w 0x3a444a46e180c6 0x1b8441049cf9886 0x363c36785d910ba 0x83c0b781a9139e)) (q (w 0x3392370cba909a6 0x1b844ac82390276 0x19c209dc229006e 0x15c4107813b159a) (w 0x16a42c985910a96 0x2e941e787db1426 0x1aac20f87c509ae 0x1424669856d0dc6))) (q (q (w 0x2ea426982eb0902 0xbae63d8aaa8277 0x83610680eb1455 0x26f22d4c93d0d71) (w 0x1aae67686718262 0x299235cc13303a9 0x29ba2bec8230afa 0x1f9c3908195162a)) (q (w 0x1b8642f881d10ce 0x138235cc1350d71 0x16a452d46e39a72 0x4c44ab45a98536) (w 0x255e03787ca8f8b 0x340a4acc57119a5 0xb7c4fe49bd8bb2 0x1b0434e8922939f)))))) (q (q (q (q (q (w 0x7dc16f89cf0cc6 0x1fe44678c1104ce 0x17645ab88311176 0x25643ed856d017e) (w 0xc8409d8c2719a6 0x22c234ec13b1a8e 0x127a34ec69d0bb2 0x4a43b081fb0d72)) (q (w 0x15b46c0837f184e 0x4ec261869d0536 0xdfe4ac8d4719a6 0x127e21a843b1565) (w 0xc6c19285470b6d 0x152c3e28a988b6f 0x127455985b70b2a 0x34f234ec1310ce2))) (q (q (w 0x1e041338c110306 0x2d5c43688311142 0xf3c1e3869d0bb2 0x4ec255849f099e) (w 0x334c2b68d5d1a8e 0x256405f837f0fb6 0x6744de80be86ff 0x4ec6a3837f0d3b)) (q (w 0x53c2db437f92b2 0x16de14d8cd30276 0x1f6e21a844118f1 0x67c3798407195d) (w 0x15c405f8d5100c6 0xdc40084810a12 0x1204284812919a6 0x23bc65749bd8276)))) (q (q (q (w 0x120428484c302a6 0x26f44ac8a93017e 0x1fd24dec13b06fe 0x284a4f2c8b503ee) (w 0x1e024f7cab30b22 0x253c3e28bb30306 0x8e412b895d0c92 0x27bc20f854b0452)) (q (w 0x1926133886d1566 0x1f160ca82dd12a1 0x1f1439a84890c91 0x22ec45087f903ee) (w 0x17645ab886d1062 0xdfc09d84ab0aca 0x15c405f83c7079e 0x15b424f84cf1a8e))) (q (q (w 0x192666989bd1aba 0x19242b8869d1a8d 0x314a324ccd30276 0x10d422086ef149a) (w 0x11062208a128d3b 0x15c405f81491aa1 0x1924669813b006e 0x3ac666854a8293)) (q (w 0x1bbe44a89ef0ec2 0x16a42a3814f1469 0xf3c6ae813b0dde 0x133c2b28571078e) (w 0x26f42b686490fb6 0x5260a48cd306fe 0x25643e58dab1739 0x221409d8c270252))))) (q (q (q (q (w 0x1aac392414f8292 0x222a1bfc8210f8a 0x1f2c1bf84cf8aca 0x220440284ab0ae2) (w 0x2174669813b029e 0x53e0a487eb006e 0x6743b8857112ad 0x2174669813b029e)) (q (w 0x53e01b8149100a 0x7ec4ad8a7f0f41 0x221461381290ec2 0x190c647437f900a) (w 0x18240ed861103e2 0xb9c17286a10aa2 0x25445d98a4305b2 0x1c9458e84cf04ce))) (q (q (w 0x12ac41085b71b4e 0x22443cf88830a7e 0x1f2c42e88810536 0x53c09d837f0ae2) (w 0x5246698037100a 0x22042b887cb1736 0x334c0a4814f06fe 0x238a09dc0370276)) (q (w 0x2a7c678414982ea 0x198c360834918b6 0x20442938267139e 0x15b440681f70aca) (w 0x205416f8571017e 0x2cda0a7c7fb0fbe 0x2cbc1cf88f51792 0x53c2d282e58b96)))) (q (q (q (w 0x1324405873b12ca 0x53e01b813b1256 0x15c405f80371719 0x1cec495814f106a) (w 0xdc405813b12ca 0x1a8416e8c86829f 0x118c24484df0e32 0x201c39f818f0956)) (q (w 0x160c4e786c085cf 0x20441f5852704ce 0x15c405f81f70aca 0x20343fd88151002) (w 0x24ac3ef80370ada 0xdfe01b814f100e 0x2dac1a782230101 0x2ca419a81a70662))) (q (q (w 0x325c38c455184ba 0x20442a88d3d0312 0x159440885271aa2 0x134405f83cb07a2) (w 0x2004255849f0ae2 0x1cfc08d8807102a 0xdc09d856d101a 0xcdc1bf814f1256)) (q (w 0x1e0a1bfc13b06fe 0x1fec2d2811b05ce 0x30ac15b899285cf 0x132c19c83b91496) (w 0x1f7c40582e7099a 0xb9e65886250b4a 0x76c09280a50289 0x7e435a86b70bf2))))))) (q (q (q (q (q (q (w 0x1f3c289824311a2 0xc1463385251a7a 0x188c46d80a30422 0x1a8434b8dbd0312) (w 0xee426e87190776 0x1cfc50984630912 0x202c2f484ab0236 0x1ff440488050f16)) (q (w 0xfac40684f30b4a 0xcdc403812b1022 0xdfc3128cb105ce 0x1f7c0a7892b0a7e) (w 0x49609d80371002 0x22ca0a2ca1f1109 0x178c382414f8bc6 0x7e633189d303b7))) (q (q (w 0x24d414686d70b31 0x53c0fb81f90caa 0x37145ce89f70566 0x18b20fcc16f0352) (w 0x1d4c3bc872d023a 0x90e0a781f70bc6 0x2fc1218a9f16a1 0xb7c4aa816f0ad6)) (q (w 0x34d42b580bf19da 0x2fc69481f91a5a 0x51439d896512aa 0x260c09d856b0ace) (w 0x4e451f8b9e83f3 0x28fc5ce42438d7a 0x4f412185e3133a 0x2fc6888575017e)))) (q (q (q (w 0x1cec4f8841f0aea 0x34a426084c5028a 0x1c12121c13b024a 0xf941f784ef0352) (w 0x101c0d484ee85cf 0xb9c0c38ae486ff 0x22f439687050a4e 0x23b2173c7531166)) (q (w 0x149c0c5855184de 0x1d2c443888b0dfe 0x371469682e70bc6 0x13144a288eb06fe) (w 0x4ec0a2873b12ca 0x2a7c2a8870485cf 0x47429381490e5a 0x1de445988bd02ea))) (q (q (w 0x34ac16f85e30ea6 0x15045dc45a99b8a 0xf6c46d89b51276 0x23c457c865f0cca) (w 0x198a1edc52705be 0xd1407b85418c3e 0x184c3008029014a 0x9ac136806b0bf2)) (q (w 0x45c08c806107b6 0x220c39280b90292 0x223c0ba82df0f3e 0x2a7c2a886fe814b) (w 0xb7c0ba8527014a 0x20843b888871116 0x16a43a58889111e 0x34a40fc867305ce))))) (q (q (q (q (w 0x5144b2838f0e76 0x2964c1813b0486 0x178c45e89511131 0x15d405f40f785be) (w 0x3de25580f70293 0x178c3a9818f1131 0x15d43e540f781ee 0x222c440818f12a2)) (q (w 0x371416f80f70e96 0x2946948d2d0956 0xa8445e40f78ace 0x371416f8d210bc6) (w 0xa820fcc78d1a56 0x2084445888105be 0x3dc4c14243911e 0x21c23789c881ef))) (q (q (w 0x14a426f806d00ce 0x273c4a78935058e 0x197c331866712da 0x9ae16f81f70692) (w 0x1c14150c22714a9 0x97413285870a7a 0xf2c1dd84ab04d6 0x22943d580bf079e)) (q (w 0x178c45988291182 0x1d4c0c7882885cf 0xb9c1edc5e3071f 0xa8437f42e79a42) (w 0x97413285870a7a 0x221c440818f04d6 0x1e7c3a5888f1042 0x19cc1dd82e71106)))) (q (q (q (w 0x46c2b580bf1a52 0x2c2426883cb079e 0x294255813b0566 0x1c12150c98301ee) (w 0x2424137872d0246 0x149c16f83eb1a7a 0x230441488b3117a 0x90c0fc8d210bc6)) (q (w 0x178c1c78d2083f3 0xa8469481f91b66 0x260c25580a501ee 0x3de4e78662814b) (w 0x149c3f38c5f1246 0x2b5427741f990c6 0x7e44e7816f0d82 0x1cec293826718be))) (q (q (w 0x36443f3886710c6 0x90e430881d10d6 0x7dc29380f70691 0x228c45782671b26) (w 0x22ac0f681e703d6 0x3de26084c512ca 0x35a40f6c527139d 0x198c5a58db903ee)) (q (w 0xdfc475890f0692 0x11fc1b880bf128a 0xa8669980be84df 0x198c6da81f703d9) (w 0xa8469a82df1246 0x131407b80bf04de 0x15942b880bf0486 0x3de09d80a50ada)))))) (q (q (q (q (q (w 0x1cec4fb837f04a1 0x90c07b882512ca 0x15b42b28571017e 0x1bc207bc13b014a) (w 0x25141bf8a0111da 0x149c1338a470fde 0x1f843fa89650e76 0x3dc3fb87ef0fe2)) (q (w 0x15c405f8243098a 0x4ec052856d0aca 0x1dd44a5872881ef 0x16640ba8187062e) (w 0x5bc283850d0e9e 0x5bc4a2867483db 0x1cdc0c586e884df 0x2ebc373826f0543))) (q (q (w 0x7b44b2873b09de 0x5bc09d84c1098a 0x13bc5d789f683db 0x5bc0f688250e76) (w 0x130405f824301ee 0x2942b8856d0aca 0x219a07bc13b024a 0x7b64358d9103f2)) (q (w 0x29520fcc6630689 0x7e22f838b003e 0x7c23185050b81 0x300c16380b3010e) (w 0x97c0fc88f70caa 0x9ac12e86cf04c6 0x22d444d82df03ee 0x231c45487af109a)))) (q (q (q (w 0x7e0f683bb0956 0x239433181f7139d 0xb7c4a88923112e 0x35a40918a1a83f3) (w 0x7e444f895111d6 0x46c01b84ab003e 0x149c6a0401f83da 0x1fb43f887f503f3)) (q (w 0x15940f6801f0fee 0x127c2b884d1017e 0x46c052856d0956 0x2e0c0b3401f81ee) (w 0x1c9c38080d70d9a 0x5bc3a681870316 0x3614091870e83db 0x1e340f6818f032a))) (q (q (w 0x7e07b8037003e 0x13d446886390d6d 0x236c4da8513121a 0x34f434b869b04c2) (w 0x7dc41585271766 0x134405f83bb0aca 0x1624255849f0ae2 0x46c29f813b0bd2)) (q (w 0x208c4178827103a 0x1b34620816683db 0x63438d86f501ae 0x7b40b7878d0312) (w 0x7c3a087e11046 0x3dc052856d024a 0x2962938d3c803f 0x3de44f81830efd))))) (q (q (q (q (w 0x7b63f681830ec5 0x4ec092832d003d 0x7e09d81250646 0x44a07ac48101e9) (w 0x394412d4243843a 0xdd439c824316fa 0x2b24268832b062a 0x15d41598b871612)) (q (w 0x3d42d281250ad6 0x5b212fc13b003e 0x2c9c5088261927a 0x4942d28ba30b2e) (w 0x1a72135c13b003e 0x2c3c633426f8876 0x982173c5191856 0x2cdc1738597164e))) (q (q (w 0x16941958327038a 0x16bc5bf86e284c3 0x1b84599838f8d9e 0x146417385cb08c6) (w 0xb9e2bc80bf0b4a 0x2c9c508893d02cd 0x15e413082e70b2e 0xc9c12f84ab04d6)) (q (w 0xf441e585a50656 0x3d4092826f09a2 0x319a130c13b003e 0x269439c85351786) (w 0x357a135c5670566 0x1b84173c081071e 0x319c23188d30446 0x2fc2d28531149a)))) (q (q (q (w 0x1f1462a438f8386 0x345c5438d9d18ba 0xf3e195832716de 0x9ac1e7838f0af1) (w 0xcac1e583d104c2 0x9bc26885f5064e 0x3d409284ab187e 0x97c05f813b003e)) (q (w 0x97e6158e3081eb 0x264c52683010656 0x49407a84890a12 0x3d609d801f0b4a) (w 0x169424082e512c9 0x7c07a86250a0e 0x8ec2be42618276 0x34f4415426b9046))) (q (q (w 0x1b3c13585af1482 0x2954135c4630dc2 0x9be2558525044e 0x7142cd893d02d5) (w 0x88c52a81c50ebe 0x1594121826f18ce 0x12242688571017e 0xc9c1958c2b149a)) (q (w 0x9842b6811b093e 0x169407a8625024a 0x9aa137c01f0276 0x56a03ec52500fa) (w 0x90c03e8c670446 0x122413781c30aca 0xf2c1e88c2b149a 0x127c26883270656))))))))) (q (q (q (q (q (q (q (q (w 0x15c405f82610236 0x15b42d281250956 0x4ec00f80f50c4a 0xcb409d81250646) (w 0x29aa00fc13b024a 0x23bc1d4407d8dae 0x28241938c2b0446 0x117c30480bf01ba)) (q (w 0xe0c290851917c6 0x1b444b2873b041a 0x4ec03e85070566 0x3d6495801f0fb6) (w 0x1ea2092cba300f9 0x1c846d1826705d2 0x56e40e886b10ce 0xbdc3c681c305ce))) (q (q (w 0x34304821d0446 0x17cc193832b182a 0x8345f18917017e 0x4ec25584450aea) (w 0xf441e583750536 0x3d409287db09a2 0x1f2092c01f1256 0x7c49581250566)) (q (w 0x13f428f8b04824b 0x1efc20f80cf053a 0x3d409280050016 0x4ec495832d003e) (w 0x33c41bd86be81eb 0xdfc4a2845f18b6 0x2044293880b01d2 0x15b440685651aa2)))) (q (q (q (w 0x4ec262896912ca 0x2fc40a87fb1016 0xdc00f80f50ae2 0x15940fc8810824b) (w 0x201c2b6818f101a 0x12ac2b880bf024a 0x1fec40a880101ea 0x1092092c0370e7e)) (q (w 0x2c7c40882e90a4e 0x24a423185650e32 0x15b401c880d03f6 0x133426484cb100e) (w 0x7c09d84ab024a 0x20543fd880b01ea 0x23846324125806e 0x1db443381f982be))) (q (q (w 0xf642c1420d903a 0x1dc43eb85270952 0x26d4037877f0eee 0x197c332869111b6) (w 0x944699826718ca 0x2fc3648411041a 0x2f8c05980dd18f2 0x7ec44a85f3022a)) (q (w 0x151c4b2873b146a 0x15b42b884f30a0e 0x4ec2b284ab00fa 0x1f600f812501ea) (w 0x22541698b730939 0x2d620fdc29b01d2 0x56c44a80eb020a 0x56e0fd80bf093a))))) (q (q (q (q (w 0x307c17b8007142d 0x1e340ad80dd1b06 0x13441ba857103f6 0x12ac03e811b0ada) (w 0x159419587db0536 0x7c09280f50276 0x1f609d8125065a 0x1f207ac1ab16a1)) (q (w 0x354203ec01f0122 0x25942e58b2f01d2 0x49640585a512d2 0x15944088d951425) (w 0x201c08d856d031e 0x1694255873f024a 0x15c405f80370ff6 0x4ec03e801f1256))) (q (q (w 0x292c3368b6a824b 0x133419c84cb0772 0xdc092880b0b4a 0x49609d807d003e) (w 0x313c4c9893d05a5 0x48414d8c790656 0x1b64723415b8b4a 0xa9405f8c090aea)) (q (w 0x4ac3c2873b100e 0x56c405812505ea 0x4ec00f807d0b4a 0x17cc2cb401f806e) (w 0x7c1b0835f023e 0xde37382a0803f 0x7c559849f0811 0x27fc07181d080fb)))) (q (q (q (w 0xd84315411f85ae 0x16942ae8379024b 0x1d8a09dc9750d3e 0x38aa0adc50b13e6) (w 0x251c09d41fb852a 0x1ac3d842518b4a 0x13045d1869284c3 0x14cc4b2426b8b4a)) (q (w 0x9ac24085090b96 0xd3a135c5a5024a 0x2f642e7426f81ea 0x6a44d1429d85de) (w 0xb96597853a8543 0xb9e001800b01dd 0xc06491854101f1 0xe0e00287931609))) (q (q (w 0x2d407c808302bd 0x59c096866a8107 0x65c3848a770d9a 0x654398818f0eae) (w 0x2d60b781830efa 0x3340698e3f0cd5 0x1cc43ab8709016a 0x6540c781970efa)) (q (w 0x33433540b58306 0x4c46f6438f81a6 0x204a1d4c16f02d2 0xe3c0b4888d0272) (w 0xea43ab81890e62 0xbf42f7438f82de 0x1541a783a98606 0xf3c13f8e2c879f)))))) (q (q (q (q (q (w 0x17ba1e7c75700aa 0xf3c199832f0d5e 0x5dc39887090eae 0xe3c3be817d0302) (w 0xe3e05a882d02de 0xea40548a830bdd 0xd471640a98666 0xea405481098212)) (q (w 0x5dc38487570666 0x5bc0b3877d0302 0x2a61c780b5105a 0xccc0a583a90211) (w 0x6040bb87090eae 0xe3c05a882d02de 0x5ac3be40a98152 0xe3c0b780a9016b))) (q (q (w 0x1cc40be80b48153 0x2a60b7838f0152 0x2d666c89071199 0x1c22084c1391439) (w 0x1d5c249818b153e 0x214445684c912ca 0x2d441680a9113a 0x22b4651414b99b6)) (q (w 0x52c054889d10a2 0x5fc554877c8297 0x2d4416814b0e12 0x4bc493866a871f) (w 0x62c3ab838f025a 0x1c240bf877d02de 0x52e05a882d0296 0xe3e66d832d1bd9)))) (q (q (q (w 0x52c39881870eae 0x1aea05ac0b5105a 0x1bc6d2414b87d6 0xfe1d2803e8753) (w 0xa421e7c2dd0689 0x22da1ecc5a30c82 0x2d41748a730ada 0x12344658731016b)) (q (w 0x159446284630916 0x29041c78d668813 0x2a4446826708c6 0x227420485608153) (w 0x10ec1b9857b0152 0x1b0c68240a9887a 0x10ec21e80a9118a 0x99c2b288c48153))) (q (q (w 0x25f4225438f9a0a 0xc6a212c4110813 0x20ba14cc299012a 0x246449d449d8072) (w 0x133614d8b3e893f 0x112c27ec5a119d5 0xf8c2b78bf68a17 0x14ce17682d28a33)) (q (w 0x14d638d80c10fc1 0x13b229eca011a15 0x13aa2a0c1a9175e 0x32f22a8c4c9036a) (w 0x20e22bdc1a906fe 0x255465e457d86b6 0x16a62b2884a8b47 0x16de5aa801f178d))))) (q (q (q (q (w 0x172e00780130029 0x17be05c817b12e5 0x2be22fac17b11c5 0x364440e460184ce) (w 0x11b405d844a8c27 0x188e2f1884a8177 0x18ae3a48a930edd 0x1b3471f8a151299)) (q (w 0x1b3465c894c8c5b 0x18e6438876f1492 0x31fa320cc990edd 0x32043b74649863a) (w 0x1d240c4887102e2 0xd3c18187230642 0xc7c324879d04fe 0x1da335c16f18fe))) (q (q (w 0x28bc335813900b2 0x6240b888710ede 0xc0c11187490e46 0x9fc5d6834f0642) (w 0x31fc18f86490f3a 0x18e4391405982de 0x31fc0c3818f02ea 0x31fa31cc059103e)) (q (w 0x18e43a486499526 0x19b6016867a8cd7 0x16440f866b0c81 0x1c8c316876e8c83) (w 0x190443881950306 0x31fc40f86390e92 0x58c645405980b2 0x1d240c0876f02de)))) (q (q (q (w 0x21c470586fd031a 0x6043b7892700b2 0x1bf40b788711c16 0x5bc493416380b2) (w 0x207c0d78c848c5b 0x1bf4316876f02fe 0x249c3b741af80b2 0x5bc0d7874902e6)) (q (w 0x1dba0d7c0590dfa 0x6140bc87490c92 0x16437e81af0e46 0x26344a641af82c6) (w 0x1dbc39189910c5b 0xc843a48173030a 0x16437e816f18fe 0x4a456b41af835e))) (q (q (w 0x5fc315463997c2 0x6bc63f881f0316 0x16602c86fd02c6 0x2ba0b1c4b109bd) (w 0xadc60b40af8886 0x110e61a823c835f 0x1e7217fc2ff1b51 0x207a315c31d063e)) (q (w 0xc8c68c46418646 0x19ae2b68d1a8c93 0x18aa33dc2670bdd 0x2544038462b9c12) (w 0x1cc2ff84b30c32 0x714022874910de 0x5b40b582570262 0x2cc05e80b71206))))))) (q (q (q (q (q (q (w 0x29bc16e89730cbe 0x16441b879b0e46 0x99c1a0815d09b2 0x684366862c838b) (w 0x178c482462d96e2 0x1bf4031885b10de 0x1fa40fb81c50c5a 0x32d20e2cc7f0f92)) (q (w 0x2a54270887f0966 0x21f234ec3f100b2 0x160c43d887f1992 0x26d42ef85d91cc2) (w 0x9a41f8869d0d36 0x1a7431586fc8d3b 0x31fc0e2881f10de 0x76414841c58f92))) (q (q (w 0x240c4b68c8f0586 0x18ae13389230cbe 0x1f240e28b410edd 0x6944b141c590de) (w 0x1914327862a8d3b 0x177c2f186030c57 0x1c8c16e8973016e 0x216c68c886f0d3a)) (q (w 0x320c031805b00ba 0x20dc41c879b0dfa 0x99c188887300b2 0x2cc4b9464f903e) (w 0x6a4316816b0e46 0x192c53946ab80b2 0x13bc231849510fa 0x216c39183fd0376)))) (q (q (q (w 0x1aac3b7806f0cf6 0x192440f82670c9e 0x16463f81c510e2 0x7163e487e903ee) (w 0x714324c66b10e9 0x192e1f884e0838b 0x19ac43a81f70c9d 0x31fc3e483410fd2)) (q (w 0xcb466087488c9f 0x1bf432788710c96 0x248c333894f18fe 0x1643e481c505b2) (w 0xcb426a80708c97 0x6404385ff0c32 0x95c16382c3008a 0x20dc3cd864903ee))) (q (q (w 0x25b448182670fd2 0x248c333894f0cbe 0x1643e481c505b2 0x31fc0ae864b00e6) (w 0x21d40fb86aa80e3 0x1fa403888710cd6 0x192c3e4826718fe 0x25942498a9e80e3)) (q (w 0x178c31544d59946 0x30c4378cb30bbe 0x20dc3cd81f7058e 0x25b463f83110fd2) (w 0x71416c89230cbe 0x1dbc32480590f92 0x346463f864100e2 0x1c42b88d1a80e3))))) (q (q (q (q (w 0x71621d849880e3 0x346a24cc1b10c71 0x1c603888790aca 0x37321ffc3ff0b0d) (w 0x1fc22c3c2971746 0x138a30cc7f713aa 0x26dc0b3462b88d2 0xd8c20a83c08c73)) (q (w 0x269c4be8b0d0892 0x138c34b85e70bca 0xbdc6ce436386fa 0x15c452943c185da) (w 0x24841598a5a882b 0x8d411b86090416 0x38c07586948c83 0x192e69288208c93))) (q (q (w 0x193e40a82df0ff5 0xa260ef81dd0511 0x324c24986dd152d 0x15cc016838c8cd7) (w 0x298c1e8807907c6 0xff46498ca30906 0x37a4411466b8cd6 0x1abe15181088d57)) (q (w 0xd3a35ac26704ad 0x14ea0f7c2f503de 0x109c20c46b78746 0x2ae220cc44d089e) (w 0x1032213cc650c1a 0x67c51c440d9466 0x18362b78d04833f 0x5a403c81390495)))) (q (q (q (w 0x6a454983a500fe 0x1bc272877d06fe 0x92e4348ded06da 0x1bc3be854109c9) (w 0x13a41918d0f0152 0x21444568ded12ca 0x2d21bfc86919b6 0x37c424888cb08c6)) (q (w 0x34142b288c50926 0x1aee2b887d8816b 0xdfa05acd05016a 0x2d668280b50ade) (w 0x214466d824b12c9 0x11b4542424b915a 0x1bc306886886ff 0x13a4306824a8d7f))) (q (q (w 0x1df205acd0f016a 0x2ebc03780a90af6 0x2144456886909ca 0x343c05a860d19b6) (w 0x1aec66d8ded0646 0xc8c68740a99a0a 0xb7c4b88934816b 0x2fc1c789988497)) (q (w 0x242c682438f8f9a 0xc1c46280a9113a 0x12cc0c7838f09c2 0x336c6f6832d0eae) (w 0x2a6054889d111a 0xe3e3e686bf017d 0x336c6f680a90169 0xc9c19586568153)))))) (q (q (q (q (q (w 0x1d2a05accdb1bda 0x2c740c388811526 0x183613384ce89cb 0x21ba32bc56d1a09) (w 0x5841bd837d08c2 0x2e74211821f07be 0xdcc1e483c510d2 0x13ec1da83ab0ade)) (q (w 0x4dc19585810a9a 0x19944da865f134e 0x18341a383071116 0x139468287cd017e) (w 0x336c1918d0f1be2 0x195c4438ded0632 0x22020b0c0a90bbe 0x2e742a0821f87d6))) (q (q (w 0x15bc1b983c710d2 0x221468284fb076a 0x2fc05485df107a 0x281c10f43b58f9a) (w 0x34142b78a4d10d2 0x2a42ef883d110a 0x15342ac85f11c76 0x195c4438161076a)) (q (w 0x19944da83071116 0x18346f884e5068e 0x37b41918d0f0632 0x177c3e680bf016a) (w 0x58666d8d050152 0xaa10fc3f1099d 0xf0c25e82450c2e 0x222c2c085830726)))) (q (q (q (w 0x138c270842d0aca 0x26d430d894f043e 0x1bfc1a386650cce 0x5ac44086cd02de) (w 0x5840798b45170a 0x33644ce80170c1a 0x20ec4418d050a7e 0xcb43a587cd017e)) (q (w 0xc8c68780a90bbe 0x2d41088cdb1bda 0x2d65a2816c8057 0x1fac0fb856d110d) (w 0x177c41e816d1876 0x133c13382290c8e 0xc6c05a8df109ca 0x177c68281090056))) (q (q (w 0x343c3e680bf0152 0xae66d8ded0646 0x113c447858f0ba1 0x105c1be846308da) (w 0x3414443856f10d2 0x15b405485df10de 0x25c15182cb1266 0x25f418b816d0166)) (q (w 0x13941a3865f11b6 0x2fc015860d1be2 0x341405485df0f9a 0x336c6f683231a1e) (w 0x5b406a86ae82c3 0xc5c0b080b516e2 0x2a42ef8d050056 0x149c2af402b9bda))))) (q (q (q (q (w 0x2d616e82c68153 0x1384350866918c9 0x87e1958df482c3 0xae015838f0505) (w 0x162a017c02f00f1 0x1ea03cc6b30db6 0x3ba122cc1d17ae 0xaa141c4811922)) (q (w 0x5ec35542a38536 0xb2e56587270ee6 0x333a183cd010e69 0xe3e0948a5f036a) (w 0x226a1dac4c5076d 0x99c41843b79b2e 0xa0c2e743c59192 0x2dfc60c889a8507))) (q (q (w 0xf2609a84b8878f 0xc8c05f8b9b16b5 0x108e1588532882f 0x12f610a824317bd) (w 0x3582267c279069d 0xadc62c44e385f2 0x30422644e5842e 0x7ba299c46909f7)) (q (w 0x11541c641ef8646 0xc7c1008292871b 0x3182149c2d505a6 0x7ea22ac5770ae2) (w 0x1bac1a78e250492 0x7ee5e282f50b72 0x2bd22c1c2491c55 0x160a2c5c34f042a)))) (q (q (q (w 0x16e41a786eb0562 0x3d442f42b185ea 0x2fc71b82a501eb 0x319c6a9458388aa) (w 0x2bd42c58e250442 0x38dc40082f50b06 0x9ba110c09108aa 0x217c048822105ea)) (q (w 0x115405f8e37054a 0x146c54d88688443 0x9242018c5d035e 0xd3c0fd86eb0562) (w 0x38dc42f8221037e 0xbd422a80bf054a 0x6ac61e41fb8122 0x2f141d186868443))) (q (q (w 0x9be14a8c9f05fe 0x317214ac56903f5 0x254c1a7827704f6 0x7ec04887b905ea) (w 0x217a13dc295017e 0x2fc14a827b054a 0xc8c0fdc1fb0ad6 0x22842b78cee84f7)) (q (w 0xa9442f80bf054a 0x30ba13dc27b017e 0xb441008209063a 0x9ec14ac31f0546) (w 0x7ec04882f51362 0xbd44d8829484f7 0xac60fd82958122 0x16ca201c2a31789)))))))) (q (q (q (q (q (w 0x3d42b9831d0646 0xbd415880bf09b2 0x100c13d81ef037e 0x1e9a22ac1fb0122) (w 0x3d417380950ade 0xb4c4c484810442 0x115414d8c37063e 0x174c0df81ab0806)) (q (w 0x2fc04882f503de 0x7ec13d84d90562 0x7ee6b6886c81eb 0x3d409585690aca) (w 0x159469440f58122 0x8c515427b8ad2 0x91c14c42b1804a 0x115623689c685cf))) (q (q (w 0x1db40af812710b9 0x49e05987971066 0x139428dcc2b1329 0x85c14d8a35048e) (w 0xd7c52d4583856e 0x1c6a2c5c1d103aa 0x197c1a2882f141a 0x163e31488df11ee)) (q (w 0x2641738c7d14b5 0xb5a2e8c00b0532 0x160e14d82d30b06 0x27c3688521142d) (w 0x142e882d70b06 0xcac5a945d18536 0x15bc15b8c2b0ba7 0xb4c10b85210566)))) (q (q (q (w 0x32722efc29b05ae 0xcac3ca85c708be 0x143400382b10ba2 0xb4c10b85990576) (w 0x174a306c29b05ae 0x183450b8c2f0ae6 0xaec28682d7042e 0xa6c16985df0b32)) (q (w 0x15dc2e98c2e8c1b 0x143415d860d0412 0xb4c10b85df0b32 0x27822efc29b05ae) (w 0x25ac1e48bb5055a 0x115c1f183e507ea 0x35ac0ef80ef009a 0x30841af82fb0d92))) (q (q (w 0xacc5618a5b0f6e 0x15dc2b78573017e 0x78c05985d10ba6 0xca4672811503d6) (w 0x3d40f4832b0536 0x39407484a6855b 0xca467282ad0272 0xa6c07a81e90656)) (q (w 0x30544d742ad8ba2 0xafc6658125170e 0x42426643c983ca 0x15cc69444cd8536) (w 0x162a306c56d0ba7 0x129a266ca35099a 0x3a430684cd0272 0x177c2e8829b01ca))))) (q (q (q (q (w 0x541fa807e894f 0x34dc02f80fd0202 0x15dc1af80bf0512 0x7543cc8a5b0f6e) (w 0xa6c07a84ff0ca2 0x217a03fc5d101de 0x17c08286fb09aa 0xbdc3b686091ca2)) (q (w 0xacc61580bf0ade 0xcfc64e85070da2 0x3bc03f800f026a 0x177c15685d101ea) (w 0xa6c1e484a704f6 0x2fc2b7820c80ff 0x278a080c6d10566 0x15e41f183f512d6))) (q (q (w 0x41460d854b017e 0x48422b850d0be2 0x2d540808a5b0b32 0x4d4026833f0d92) (w 0xab405980f5001e 0xa6c1e484a704f6 0x1fc06e8319022a 0x7e405f404d8bbe)) (q (w 0x1e64389857702f6 0x1343c886950ca2 0x3d408a807f01ba 0x177c05985d104f6) (w 0x4144f1404d894e 0x191c0f8860905f2 0x25ac36785c51a12 0x3bc22b83e307ea)))) (q (q (q (w 0x1fc06e8c9c80ff 0x16643db850d18b2 0xacc05f857914b6 0x13c0078a7f046a) (w 0x13451a82290b16 0x177c15685d101ea 0xa6c1e484a704f6 0x49c31e8472809b)) (q (w 0x1a408a8a350452 0x5ec46f890302be 0xbdc1a187210cbe 0x844102860905b2) (w 0x207462e876d04ce 0x15d42b980bf10ce 0xb041e4804d0a1e 0xab4059829b01ea))) (q (q (w 0x136253827b0bbe 0x271c03fc4fd0175 0x21ac32f846d12fa 0x99c17c817b0686) (w 0x31743b6872110b6 0xb6407a8867103a 0x15bc2b98b3e8177 0x174414d80bf0176)) (q (w 0x115443540bb986e 0x216c2d082f902f6 0x4fc62e876d0e42 0x2ec1298577170e) (w 0x36407582d9056e 0x129c0268009186e 0x9ec14d80f5055a 0x4d8bbe))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,126455515504777),(15,133605495595214),(16,68915671629080378624761991),(21,242),(23,7674750846158937096327),(25,65289410570967669760229511),(27,711654512695713825),(28,9150620989088540336225),(30,941344690761965702),(31,977373488317800582),(37,9187573052623585460403),(38,133603213631566),(40,61057616845033001817571467),(44,14362001441),(56,14362787926),(58,188022327369750),(60,130568453148416927244681254),(62,69521389061617488005497026),(63,6937185779831998100118334708375577),(65,708186330525489717430808944659),(70,4316911943906366947368),(71,534854176828936409132123234440),(72,16644579511),(73,116560246309013),(79,133605830647955),(81,85837127803393394184757267),(82,299615645461932318730632953888),(84,299615645461810701747874029590),(86,279805884750272098667825020966),(87,995394484165582994),(90,11437274089914821189654),(95,1425454),(122,12953509966),(123,9150593953745940783137),(130,9150666050926625734753),(132,1058448728715944075),(137,76473745663680668939780273),(141,123160135016604),(143,532372856547274895651708911754),(144,9335174031210079281335),(145,118208171548817),(146,16376553667),(148,8412728729037172129949),(149,139104932995265),(157,76473745663681218024734920),(158,1040450275608092807),(162,1917157),(164,1892398),(165,11843318655411645177888),(167,128658296324187),(171,13208413754460270542886),(173,963870386419859479),(176,34155733486838724384120864),(177,12987070831177367224352),(178,720663362091008139),(206,106115422740637),(207,1013430875927601309),(214,8412728714190879137937),(215,16712007861),(226,8265136759850902552728),(231,873790146729820294),(232,873792345753075846),(233,614076899472173896322188918918),(234,124804368777350),(237,128652524871696),(238,873791246241448070),(239,873793445264703622),(240,873797843311214726),(246,8264961087019841667105),(247,1121502422638190752),(253,138554170261582),(254,10847144907794660253702),(255,10847144912192706764806),(263,1094498417932353582),(265,69519986919886462005698694),(271,1139513522142904410),(272,616562149648228911029689663622),(277,10994736881380184383498),(285,1008889889078911009),(286,1053937981860438154),(287,1053944578930204810),(289,76473745663680668939722921),(290,4726370943268103663863955190808710),(293,36572404367797585294180384),(296,76473745663681218024767700),(298,8265105217604838694970),(303,76473745663674068514472104),(304,2312390309291913598582572649242634),(309,9335174031211086225629),(311,75264598469620856327168181),(315,9187564022332707479729),(318,9335174030106943537182),(320,1121528811319795872),(321,616567892340979451651708567686),(323,864776900026572833),(325,5132063721132041249219137427275970),(327,11437247068317056942099),(328,11289920815357093109778),(329,68915893003520612515569814),(330,106115422937263),(332,842273747041968275),(334,1121515066753458342),(336,1013428125940572305),(337,12550856883),(338,106115153797167),(343,927847086958313519),(344,1094484123408851079),(345,15705358563),(357,1008911880251703329),(359,5132029044302060292531397067882630),(370,8855486620552029077654),(371,842273747243294867),(373,65289927304997659861041304),(377,8634040080387332194393),(383,1121529913448865973),(384,2292130182306663800595177550299156),(387,138554706690072),(421,8486466127797655748697),(422,67705712670180088998838368),(424,80273610948675),(427,129205167022126),(429,14497276099),(433,1271282688770091462077457424766480533688680471),(434,14942313105852063088706),(447,299615645461887267888804659225),(448,626466576952150699860255367362),(449,69521167655635012883234963),(452,102815008792721),(453,1035941177416278150),(454,1035947224662728838),(455,75264044999728158022541457),(459,131953878524016),(461,1035941177348661382),(468,15771230239),(470,1139544862318362829),(471,9298212923638247186507),(472,1008893188419747873),(473,1008911880251637793),(474,9335106467319728660618),(475,8855446079355061403737),(476,9187505488733838868674),(478,1504253408134668358),(479,13245271208861257801798),(480,8855270421928506237040),(481,307042076882487431396084695084),(482,9298239982621621100591),(483,1080987069696835665),(487,1441187618577711129),(490,58035339139943329654644769),(492,307044495029234019142147137554),(493,8633941003392942563361),(496,8302007728900404797600),(499,8486430102296889712670),(500,12987052816778052313120),(505,5132051341127148592120926228308162),(508,9150620989089882620001),(511,596758434119226743100211069073),(513,1121502422638190758),(514,1974318),(516,1860035030454779926),(518,594276508710496062912792690845),(521,72846193360509895997669536),(522,16107561072),(523,1008912431953928366),(524,846853145309220564801958363154),(528,117661972979858),(529,100617461899414),(530,1860102650487037974),(531,34156139337725794375295008),(535,9187505488733100589209),(544,75264487744115471537578184),(545,4746613740603850056077746822660248),(553,810742502202245148),(554,36574286079816538618331161),(557,7969961829224621981831),(583,1026942225639678146),(588,8892357587951122882713),(590,74961887183172657987985472),(591,15680277460337350688838),(604,138553498763357),(606,42041886280970012701146392644845707433),(613,9335079443521531822237),(615,869295894763405457),(617,138553499295900),(618,9335079445720152088721),(621,626472924366146514227314466984),(625,9187573050422951600297),(626,1026922431410167975),(627,74961702814824861019668632),(634,194621209395299),(636,810743601982406702),(637,12617969311017995788313),(642,4316799350066922192914),(644,16711983320),(645,846824436014648203379881992214),(648,7261706826296608980219839304622159),(650,15906685155),(652,995409880751325339),(653,8966149043105503215784),(654,138549069479983),(662,1135020364116910097),(665,12618009843414642122777),(666,7084369463005371957271),(667,1441214007528063023),(668,5132066197314019215469570044534936),(669,1080992019110232232),(670,1116998272919207993),(672,68917073743775511530954897),(673,12618036865563303231567),(676,1099011915513651410),(680,1139534415279661201),(681,1121530462131069129),(683,8486511180284925698087),(685,9003105611335123452051),(687,31435871654542306642878486),(688,9335151511563212128460),(689,138554169753616),(701,76472970819351583290286225),(702,14497112150),(703,1445717610041507888),(705,1094477526070411414),(706,1008905284121591904),(707,133606837543093),(709,73449143448125039587704966),(710,1819518576525467666),(711,710652543034858720026270564384),(721,76473450448213247899746464),(724,16174833770),(726,1139544311555596466),(727,702645114417979425),(728,1139544311555612853),(729,623997044361407791257462669479),(730,9298276039463032791218),(731,42041764588987667845774972727900782770),(733,1020120928945452853645913292880),(738,1008893188151312417),(740,16912957615),(741,107212048482320),(744,133603213631635),(745,15705366606),(746,5030631860934444735308793803636880),(750,34155991763778153507848224),(752,9150666047630171045977),(757,8486322008206566809616),(758,37783396393906147640672288),(759,2398324453952576544793),(762,292764214429433881),(764,14351864145614343323654),(765,36573843362457421347078166),(766,14499438098204019736582),(767,14647012050793696149510),(768,34155991687204313848209440),(769,14942159955973048975366),(770,15089733908562725388294),(771,3416349),(772,1094477526137757862),(773,9150620988537844391975),(775,1544765462205054998),(776,3547439),(777,9150512907648506642489),(778,3285257),(780,931005871429744064899861381174),(782,10293733599277256081474),(783,3449113),(784,3547417),(785,15705071707),(786,9335174031210683580598),(787,157784281120800),(789,12986944724889504055321),(790,7896048724099449626710),(791,29319698112917294823981078),(792,3186983),(793,11031603344631304355874),(794,9298028306845622304814),(795,8855148809893817745441),(796,55012028466727876987764790),(799,16644522104),(800,73449143452635238231269527),(803,2398292928205697630240),(804,8855405529915917942896),(805,864778000343449633),(807,9150449853946866901047),(808,711649014735487006),(809,4464634540573453647904),(810,3449143),(813,3547447),(814,1035908187906162790),(820,3547457),(821,68917073685218818488737937),(822,7674534665130150518817),(823,1094498966614499475),(824,968376734893449369),(825,1916995),(826,4564074531561704300151951996756001),(828,4949509608749678336012163389587478),(829,34154552728566677006180377),(830,8412584591307564245127),(831,3481935),(832,3514703),(836,2515308503280075497729613917339700),(838,3514711),(840,3383643),(841,1099011914909532372),(842,1080944184179867760),(846,76472970819346635487961241),(847,1139547611231781084),(849,702641815480746012),(850,1116972981198831736),(854,76473524289237686672859340),(858,11142342363015744405542),(859,1080992019110371496),(860,1022419930287661190),(862,1053922586415644778),(866,7464483870335431241857682461565031),(867,708176662587380121594640662619),(868,864778000343957537),(869,73450729886136926427529384),(870,87421443252359),(871,1080969473349263407),(872,1859759),(874,36574286156395326617550880),(879,36573843403009611417452576),(880,39881383643388025501506792008601681967),(886,102266997989527),(905,684627416971264024),(924,1026919683100868776),(925,76472970819354333613318338),(946,128655343943704),(964,819735405792378934),(966,1008911880251736097),(968,864771402066083904),(976,80273610948698),(978,711654513233231905),(979,8633918497494601515146),(982,4169450593402942259232),(984,282270278373146871828672757766),(985,86441553801710807428620317),(987,133605831123122),(989,1135006073687965820),(994,279803768724178326555627741209),(995,1026940026280878283),(998,1982639),(1000,12987052816778589241376),(1001,8264843959342521901081),(1002,34155991763780352531103776),(1006,8966090515553747280019),(1023,16913031354),(1025,8929093428670369226921),(1031,138554170409056),(1050,1013428676904624273),(1057,87971601817739),(1074,113262181089327),(1116,11437373169657520111647),(1119,8486466157489234174016),(1121,128658297012326),(1130,12322934001327489499206),(1131,6752224489640446550161),(1132,11437373169657520111641),(1133,3383655),(1134,2941249),(1135,3383583),(1138,9150621011627119288416),(1139,9150621011629736509529),(1140,69518842983037269615321177),(1145,8265069192108837552161),(1146,76473745596118426715701408),(1147,3449209),(1148,1445722007819452472),(1149,1445722008624889912),(1150,837771247731761298),(1151,9297870667660967288857),(1152,8412692696941886718105),(1153,3383599),(1156,299615645461932312132019552281),(1158,13577312604388730871887),(1160,34156139369264188121284678),(1161,36573843430029008950460454),(1162,3579082729848245256224),(1165,7626800096939443895885715120914528),(1166,11142297321521979711530),(1167,72542633411202530060918817),(1168,116009685147786),(1169,11806425149669892284448),(1170,1080949679992873053),(1171,87971601784967),(1172,8412683683695116361863),(1173,1917114),(1174,106114214731921),(1175,106393368057717874364260432),(1176,8965991420966902775942),(1177,118209782210714),(1178,11437526296992653131814),(1179,1022417731398590602),(1180,118211527385238),(1181,13208413754460270772294),(1182,14564352151),(1183,123708011438230),(1184,1121523864993988761),(1185,1139547611231568050),(1188,118208238706841),(1191,3514721),(1192,279803768724178326555694850080),(1197,707150362641645626),(1198,1134987379708313724),(1199,6862904954082770862138),(1200,76472970819351584162988192),(1201,76472970819346635487969433),(1202,9335079445721964413122),(1203,8929264569304701395113),(1205,8412728724089973891266),(1206,3383607),(1207,1445722008624758840),(1209,19647073926779507122053142),(1210,16980418780),(1211,3449175),(1212,11677589535),(1213,26599578080272879938953242),(1214,3383639),(1215,3088727),(1216,26296202859679909463449626),(1217,15704965174),(1218,9150593984536427307062),(1219,2892119),(1221,9150593972441799458873),(1222,102815075917963),(1223,14315123807345938333762),(1224,842261101920067731),(1225,1139547611231617208),(1227,16309330098),(1229,7932924192900087103622),(1230,842260551895662682),(1231,102815008735371),(1232,14430003350),(1233,118209782218911),(1234,1139547611231699122),(1235,3383631),(1236,29319698112943136233275424),(1237,118211795427475),(1238,1139547611231748312),(1239,1035923583082487942),(1241,842274297670213779),(1242,3481969),(1244,68917073721255861844885649),(1245,11806208971939372072977),(1247,8855364983771751915550),(1248,118761685803158),(1249,1035927975893524519),(1250,65289669010057027776749704),(1251,4464634531777360625696),(1253,4612122915974116999197),(1254,13872496542762075086873),(1255,1042418959786412277015595376678),(1256,13208332681418425950255),(1259,11437373169657520209951),(1260,7084261359569871495198),(1261,279794095952431733781381193750),(1262,2398328961401299927062),(1263,76473561160204537420161218),(1266,8855473083357954695207),(1267,1134986279256711215),(1268,1013416029702013078),(1269,1085491220020134095),(1270,100616656593031),(1274,1013428127551529110),(1275,864770298594459695),(1276,68009161628214152028225583),(1277,13577366650333239574576),(1281,927847086018789423),(1282,8412728726839155589314),(1283,9187505493132019597506),(1284,1116998273120706712),(1285,1058448728716075162),(1286,13872496542762007986201),(1287,299615645646426766220475121711),(1289,9187577558973267247304),(1290,842260551761551505),(1291,73450729886136376067539078),(1292,8486326530506415587462),(1296,684626313499369496),(1297,102266796220470),(1298,995412079573213371),(1299,8486367051903113371681),(1300,927825088202604561),(1301,1094477526070509718),(1302,123709555318944),(1304,123708011438227),(1306,1094477526070542490),(1307,869290946692645017),(1309,139104060383445),(1310,927841582420713503),(1311,123705729695889),(1312,3579082729848245190688),(1313,279807093454708262015361998880),(1314,10671570967),(1318,136905573990569),(1319,19647110851799450076315670),(1320,16107651184),(1321,16108044400),(1323,1008911879848984609),(1324,10551929440923711389721),(1325,1094498968359362743),(1326,1013430876196315281),(1327,123708816728209),(1328,29319698144468883111936022),(1329,8412728726838417309849),(1331,8265010628267090763823),(1332,7600743172038122463310),(1333,1099011914909311159),(1334,102815075917981),(1335,96718234826095207838384153),(1336,118208238706823),(1337,299615645461891771489036132384),(1338,100616052662425),(1340,544988887400325145),(1341,226503757856800),(1342,2398328948755641090070),(1343,8966176068551893532811),(1344,138554170064950),(1346,299615645461891771488432029721),(1347,819754099772031030),(1348,9334894761299173064842),(1349,3579082729848245190685),(1350,87421510426771),(1351,119311374639250),(1352,123709823844433),(1353,123707608785053),(1355,1013430876330262673),(1358,869287647553724561),(1360,12483739702),(1361,134156727500883),(1362,238048629948448),(1363,194068164837408),(1364,10671570977),(1366,36574175471422335722389542),(1367,102816350986390),(1368,1950088878576943126),(1369,69521204589670402503540930),(1370,118211594469465),(1371,1121523865061089449),(1373,10551929453568162258970),(1374,616567892894588977933727752392),(1375,1121520017039089872),(1377,8486331036855090659496),(1378,29319845722928921377816598),(1379,130307229155533),(1381,864778000075071521),(1383,869295894964723857),(1384,869296444452053046),(1385,1139544312227045589),(1388,58035339135439730027274273),(1389,76473561164708137047490754),(1390,102265051635847),(1391,100949475365906288218857546),(1392,1094475876803010707),(1393,864793393640513569),(1394,34155991687204313848086545),(1395,968388282987135111),(1396,7969961822627082592394),(1397,911200341774156197037389709401),(1398,10738720791),(1399,188570606698528),(1400,100616052662407),(1401,123709487833241),(1403,1135009370477772934),(1404,34155991687204313848217632),(1405,7932973748439779303562),(1406,972895731106177177),(1407,1441205211435040793),(1408,9187505488733570433170),(1409,133603750527158),(1410,8486470663288824971398),(1411,1892538),(1412,1139544311555875029),(1413,972895730301067417),(1414,562165413741641321675455296180960576946210),(1416,1085473625417711761),(1417,827043686533867342118183862342),(1419,76473192009122789901680778),(1420,26296534905579585849786399),(1423,7084387477404552478753),(1424,118208238706835),(1425,968376734960574611),(1426,968361341193633816),(1429,15369437304),(1430,15369625702),(1432,1445686270402904102),(1433,1008885487811289135),(1434,67706967066798643294625839),(1436,9298023790048297885727),(1437,963870386017198219),(1438,58639691477383589835980938),(1441,6899798441129537486876),(1443,1860017436120891414),(1444,15033409632),(1445,1080943082922958895),(1446,1080977169931173935),(1447,86871082917935),(1448,113260302041135),(1449,16913121358),(1450,1139544310817661106),(1451,16913399920),(1452,1008893184392683567),(1453,16913268832),(1454,138550679658550),(1455,16912924726),(1456,16913317990),(1457,138553499009120),(1458,16913006656),(1459,113261375897744),(1460,8633913992795529724042),(1461,837768498281513018),(1462,810742502202261534),(1463,864790096045736000),(1466,7084391984856363483200),(1467,197366699720752),(1468,121510397894802),(1469,5050921702712394336472547949453512),(1470,101716571013289),(1472,138548934877277),(1473,8264857502583775559738),(1474,123705729687702),(1476,8302012232500166361208),(1477,36574175471427282584936465),(1479,968389380350853254),(1480,968361891486474387),(1481,73450730012249808406995078),(1482,1008919575893114927),(1483,819734302320672815),(1484,64986920911189875237208202),(1486,113259362074671),(1488,684626313499500568),(1489,1974499),(1490,9298172441827256565916),(1491,7195099482442733838508),(1493,1135030814645682332),(1494,1121502421899878560),(1495,8412728724089973784721),(1496,9187577558973266985127),(1497,12987016787981905813536),(1498,16912728094),(1499,1013431425616298014),(1500,13577348635934797389872),(1502,12483543070),(1503,15704768542),(1504,138550948642846),(1506,1121502422369714342),(1507,72846193360509896266252482),(1509,9150548930945954291766),(1510,1121523865061171383),(1511,1117015867252736089),(1512,7896134288640320413774),(1513,5829855740962542395422),(1514,623996742166607659126263726214),(1517,6752183951195412414550),(1518,1094503367748239538),(1519,8929061902373466046630),(1520,1085491218744606873),(1521,968376736504078470),(1522,255044967790932805512935505942),(1523,8855364996965891448886),(1524,7121262966551994310710),(1525,564568668109031520007813087392),(1526,68917073721255315042222240),(1527,12987016787981637378080),(1528,716156463526002742),(1529,1008925627905581208),(1532,9298167906338033598497),(1533,9298086833846011830353),(1534,616567892451844588970341572791),(1535,108202698242195238399959087),(1536,114912791191690),(1538,9298194954321929101383),(1539,702645114417717281),(1541,7084252339176946802713),(1542,7121168378859754864656),(1543,68917073730262514229903520),(1544,9298276032309361516649),(1545,72541305106025881935552537),(1546,1099011915244781735),(1549,5132051337498636936644635561001099),(1552,76171477315281164759933111),(1553,626466575550026991478968123531),(1554,623996742166819330510323900585),(1556,702640711069343769),(1557,124806650757288),(1558,1026919682631073959),(1560,13872496542763753201720),(1561,123615100178952994481725446),(1563,1094477526137757831),(1564,1139547609755197624),(1565,7158160953350030549130),(1570,138554169868318),(1571,13208413754460270772262),(1572,188030850195478),(1573,1013416031379914905),(1574,4464580488031405129753),(1575,1121521114201645228),(1576,1094498966815826101),(1579,1053941280395296874),(1580,1026919682631098536),(1583,8486430115490425069607),(1584,128656686399566),(1585,1008919576832639023),(1586,1441214007527989280),(1587,1139547611231748280),(1588,1013430876934234265),(1589,87421510426759),(1590,26296534901072137126412313),(1591,864770298594459679),(1592,15033172027),(1593,1013430876934512799),(1594,8855279415932480438384),(1595,626466576952123673864243265696),(1596,1099011913835569335),(1598,124806113878154),(1599,14362820694),(1600,123708011438234),(1604,1441218407722131481),(1606,972895731106586825),(1609,1013428677307007121),(1610,68917073725751215135105169),(1614,1094498968627724434),(1616,68917073730263064254103705),(1618,1974458),(1619,299615645461932311582263738393),(1620,123705729687687),(1621,995408229403197585),(1622,616563056637867653262143127709),(1623,75264044999732556069077149),(1624,9335174031210683621558),(1625,14942159963120948469778),(1627,1085491220019667089),(1629,1013430876330533009),(1631,100615985504289),(1633,1121502421430042769),(1634,9335147005214604058805),(1635,194076217974816),(1637,12282405030),(1640,76472970819354333076275345),(1641,2064618),(1642,1441218405574565920),(1643,16913465464),(1646,1135043453593067613),(1647,534854175943384603354314457224),(1648,170978420654112),(1649,16912613392),(1650,76169411027718040785748122),(1651,1135020364116910111),(1652,927827288299659292),(1656,6862891440529069260833),(1657,1117005965338992671),(1658,138550679789622),(1659,3210026233041166532633),(1660,75264635291046463315312792),(1661,279800745413397015364444094489),(1662,927841589400092719),(1663,16912678936),(1666,1982698),(1667,864770297587687455),(1674,1139536062601035915),(1678,36573216069575573701394463),(1679,289712426013869455805281026054),(1681,702645110793838625),(1684,15705161806),(1686,15705047104),(1688,96723215973965195295186976),(1691,7158165463545855164550),(1693,878307482668359705),(1695,1134986277444886544),(1697,68915671611059932532818076),(1699,2064570),(1700,123157785583712),(1701,15033909344),(1702,927827288299634705),(1703,12483428368),(1704,927843788423381039),(1706,36573585126071831024295968),(1707,12886425664),(1708,927827294809350172),(1709,129200200097841),(1713,26296534905579585044480031),(1714,7674768860558251925640),(1716,1117005966950203439),(1719,1876154),(1720,118208171581593),(1721,102264380407942),(1722,1134987379708313691),(1724,55617266144289887205113992),(1725,16912449595),(1726,1008911880251195425),(1732,8634098644228005576842),(1733,138554573144176),(1734,113643491624268673533354039),(1735,1135020365459718191),(1740,1121530463137374361),(1741,1876093),(1743,138553498271835),(1744,15705309280),(1746,1925166),(1747,1121514516997619865),(1752,7600923336367873310753),(1754,1035914782559559727),(1759,136355146842232),(1760,138550948528144),(1761,1080977170870698031),(1762,16644915320),(1763,15705358438),(1764,16980459713),(1765,8966144558197707735208),(1767,65289927079803932852248712),(1768,648567828726947869),(1769,128655344189494),(1770,1053941280395296893),(1772,864776896872398881),(1774,1134993975838105617),(1775,138548129423407),(1778,138548129161247),(1781,12483493912),(1786,98967590600794),(1787,15436562534),(1789,15704719384),(1791,711654513232846881),(1793,8855473044873370263623),(1794,9150512885652569923662),(1798,102266662387880),(1800,9298275989428407902297),(1801,9298122867041077305433),(1803,113255737843743),(1804,138552289910815),(1805,871584749913088801011032358944),(1807,76171292622639005684916402),(1809,8855139800492855271457),(1813,6789212565475876470904),(1818,131957100331120),(1819,1695930),(1822,7674714824509750386828),(1823,87421711687819),(1824,13825949774),(1825,9150593986187239162008),(1827,9335174031210079256727),(1832,76473745663680668939780263),(1834,10469466140),(1839,5111783787408652625982233968566452),(1841,1035937327380496551),(1843,34155991763778151293124625),(1844,128653062021144),(1845,702640713217318928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576215 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x248a05dc8fb1245 0x119c26f41019662 0x4fe15182d0824f 0x99445e83ff0e09) (w 0x4fa0fcc84b04ce 0x334a106c20305f2 0xbcc225427b864e 0x4740af428990ee)) (q (w 0xa245f188890ef2 0xd1432f88df12fa 0x334c1968753030e 0x182416c82f70e5a) (w 0x315c27182051182 0xc642c180b3048e 0x104441480031a0a 0x22645e38578823b))) (q (q (w 0x17cc02683f907ae 0x229c669893d0242 0x1e9c00185831096 0x341415987b70b32) (w 0xc643d3827b023a 0x17f425b80a2823b 0x18ec3188607131e 0x7fc330847108ee)) (q (w 0x191c1a489c70036 0x16ac3a981f9030e 0x2224396832d0be2 0xbdc10e822519a6) (w 0x814460860905b2 0x1684159850f09c6 0x20a408e8c7914b6 0x1eac45282c11a0a)))) (q (q (q (w 0x8a405f8849114e 0x84418c87a70082 0x10613d824718ae 0x106020832319a5) (w 0x1de409c80e50d79 0xd1432f88df02be 0x28ac0c380b30532 0xb6417b82170e5a)) (q (w 0x28e6828a35022a 0x1de408ec06f0099 0xb4c14c86bd0272 0x315c3a980a3186e) (w 0xc8c195832d1052 0x2fc0208a3519a6 0x334a020c27b1a0a 0x18241008c570656))) (q (q (w 0x28e020827b1a0a 0x4e409a8c1b19a5 0x1b4404f41f99a0a 0x92462b409f9a0a) (w 0x1af41048b7d04b6 0xc6405181f9013e 0x27e020827b114e 0x25f463c84110511)) (q (w 0xd144e3865f0b42 0x2304396817b05e6 0xbdc3bc811f1052 0xb6427282f105f2) (w 0x8d43208c571876 0x160c51a80b3045a 0x229c6828041013e 0x8f2020c27b1096))))) (q (q (q (q (w 0x754105829905ce 0x34144908a5b0566 0x141c68a8cd2813f 0x3162051c205013e) (w 0x28c2cc8c510a1a 0xb4c1238609040a 0x3272051cd05186e 0x4743b8411f9266)) (q (w 0x28c159811f023b 0x178c18c8235017e 0xb4c04f800b0082 0x28e6828c370c12) (w 0x1ec06e8baf0385 0x1bfc3db8c9d00ee 0x864102805f0566 0x306c00680bf042a))) (q (q (w 0x221419383230656 0x256c0248cd30ee2 0x2c0518a35133a 0x1824169809f001e) (w 0x178c1888d05186e 0x192c53e40498082 0xc8c04fc7711042 0xc444ce895b19a6)) (q (w 0x1fc41740a3822a 0x1c6c40f82f90b1e 0x25dc32f834516de 0xb640af862911be) (w 0x23dc28585c080ff 0x197c331846d12fa 0x1d9c17c83450efe 0x1fc3888b6d0ede)))) (q (q (q (w 0xb64191832b0d92 0xd1470f883080ff 0x5c452c88df0cbe 0x31143ad887f0e6a) (w 0x1042eb8d0500fe 0x334a03fc04905b2 0x39403f811f865a 0x45405180eb01b2)) (q (w 0x178c6828a35056e 0x2cc02482d90082 0x28e3688c9c80ff 0x1e9a0afc31900fd) (w 0x14075815f0146 0x162a0afcd050006 0x2fa0e1c2350ba2 0x341402085e3023a))) (q (q (w 0x34140af807f0386 0x57e28d8c58823b 0x2084447818708a9 0x16843a5886f1bf6) (w 0x197a0e1c32d0646 0x61c1a2846d0812 0x21bc6fd8821111e 0x31e420881f98e96)) (q (w 0xcb408e80e90386 0xb6402085e30646 0x57c17b82f90166 0x341403f82b7048e) (w 0x87a08eccd30092 0x28ac10b8cd3056e 0x178c682811d0092 0x179438240418082)))))) (q (q (q (q (q (w 0x10449540498de6 0x1d9c0b986f48083 0x376208ec0370e82 0x24ac196815f87b6) (w 0x846196892a83ff 0x62c39684d50e09 0x20a41088753030e 0x7fc6d088a71096)) (q (w 0x85626a86fe8423 0x1d2c0c3818b1bf6 0x8664108885107a 0x368410885e3065a) (w 0x24ac191892b03fe 0x18d41398dd483ff 0x7fc669421184a6 0x87e23c8b8883ff))) (q (q (w 0x165a112c1391685 0xdcc356422d8b4a 0x4b609688d6847b 0x277a139c35b15d1) (w 0xc5f1429986ea 0xb9e1b68928855b 0x18b20ddc1bb0cd5 0xd6c55942f18246)) (q (w 0xd0e1b78b7a85e7 0x19d2109c0050425 0xdbc20643c982de 0x1f61ad807c87b7) (w 0x15cc011838d1925 0xff41f181a902d6 0xe36011838c87eb 0xa6201cc5b90071)))) (q (q (q (w 0xdc4173429986d2 0xd0e1bb834285cf 0xe0a1b4c2ef09b5 0xdcc1ed438381c6) (w 0x112c04685c087b7 0xc0c17e8006811b 0x28342d0859a85fb 0x3414144872d0822)) (q (w 0x347a144c8c1088a 0x22e44eb85c10036 0x13c3d3401b8086 0x31f44d2404f8636) (w 0x341422280a287f3 0x2642ba8bdc87ff 0xffe682816d07fe 0x11141ff81370145))) (q (q (w 0x2141ec40a39a0a 0x3e416282ab0862 0x11b406082e3139a 0x1b4c347865b0c42) (w 0x178c35e40f992fa 0x166c5478a4c87b3 0x23dc14483ff8b4a 0x315c32f866312fa)) (q (w 0xcac19382dd068a 0x7fc68283231a5a 0x260c060844519a6 0x4dc2f18dfb0082) (w 0x70c55181f88513 0xb74669832d1a0a 0x1044c18dfb1a5a 0xcac193800707fe))))) (q (q (q (q (w 0xa24442899d0646 0x11146698d05026e 0x37ec02089830182 0xc6c11884428387) (w 0x334c02081c3162e 0x26720e1c0a3088a 0xaca0fcc13707b2 0x2a8c22542318a62)) (q (w 0x197c4e3897d0b42 0x371469882df08ce 0x3fc07e8da11326 0x5a405981a50342) (w 0xc641918d2d02da 0x260c66981ff1a0a 0x70c05180bf0082 0x81c28f80268147))) (q (q (w 0x327400382b30062 0x9ec2228d05132e 0x34c669832b026e 0x28c18d813903f2) (w 0x3132013c92b0386 0x3f60fb80a38a4e 0x20f207fcdc919a5 0xc9c61541c38c46)) (q (w 0x169452682078656 0x24ac6698d05134a 0x81a144c4631b8a 0xd1469643ff8a62) (w 0x56c225868f0cd2 0x319c16c82070612 0x37144d282b307fe 0x10468284110512)))) (q (q (q (w 0x9c2228cd303fe 0x3712144c92b01fe 0x334c68282891286 0x10265a780be8513) (w 0x7f2206c9d90ec5 0x22e4227863d06fa 0x25b44be860303ae 0x197c0e5808b0f62)) (q (w 0x10c035834513ba 0x31c188806f1576 0x75e5538bee8117 0x7f64f583f309d1) (w 0xfce3d982df0c4d 0xfcc218c32d0ea5 0x260c4958cd303fe 0xa2407f8d2d0082))) (q (q (w 0xfce2f18027177e 0x10c6495843119a5 0xb7c0a180c7013d 0x368403082148887) (w 0x23450684670e4a 0x20f444280c70a0a 0xb7c55286db0d1e 0x31c16f89dd0622)) (q (w 0x98c2028a5280c3 0x23607f8d2d04da 0x31c0ec826113b9 0x111c20c41198232) (w 0x25b4342801b0116 0x1ac32f8c3311be 0x1b6c34780c70692 0x45c18882df154a))))))) (q (q (q (q (q (q (w 0x6c04680608037 0x162422181170232 0xc4466981ff1a0a 0x1044c182df1256) (w 0x2efc14480ff1a5a 0xfcc41d879f004e 0x186196874a8037 0xfcc4958cd30036)) (q (w 0x24ac0308cd28037 0x1f446d0406187e6 0xf8a035c3e507fa 0x10641bd806b009e) (w 0x1a437f8c330d0a 0x1e7c063825300be 0x1a84347801b1a52 0xb7c1f9883b154a))) (q (q (w 0x34b402089830512 0x16240ff892b01fe 0x18408b81151a0a 0x2fa027c027177e) (w 0x34a4027806b8aee 0x1840a1809f0036 0xb7c5df80c707e6 0x3fc14489831a5a)) (q (w 0x52200dc041004e 0x9e2b98d2900de 0x2fc03785691a51 0x16fc2938a530ad6) (w 0x7fc1a2866311ee 0xacc2cc85a11b8e 0x260a013c0271a0a 0x1bfa027c04105be)))) (q (q (q (w 0x1504030c7050bc6 0x160421383ef1b42 0x22e13385f70a9a 0x16842c88ab50b81) (w 0x199447b89b50116 0x34a400f89230cc6 0x15d42b9851f017e 0xacc2b38a5306c2)) (q (w 0x2d540ff808d9a0a 0x13c682899719a6 0x27e020801b00e2 0x187208bc5270ca5) (w 0x11bc06583590776 0x21c28b837908ea 0xe4c1bd83851b42 0x16dc16389350a02))) (q (q (w 0x25b446d89cf08be 0x271c32f866308c6 0x15a405f81f7068a 0x39c08b8a530ad6) (w 0x334c5aa81ff002e 0x260c0278d05132e 0x2efc020801b00e2 0x7e418d40179b8e)) (q (w 0x2cc5a340cb83a2 0x2fc0b6865f03ee 0x4e418d8235068a 0x7fc6e380170196) (w 0x2efc0208983009e 0x115c29140179256 0x8a435a816d03e2 0x4f406581390636))))) (q (q (q (q (w 0x240c47b85c108c6 0x248c292865f0cc6 0x15d452980bf0176 0xd7c20f80170ace) (w 0x27c2cc859f0b42 0x7fc013892b177e 0x3414020801b00e2 0x178c3a54027809e)) (q (w 0x149c529409f8ea6 0x16846e3856b0b7e 0x341436885990aea 0x45e1918d2c8197) (w 0x9c08cccd31256 0x34a400f808a804f 0x2e8c2b989b514a6 0xd142fa8665177e))) (q (q (w 0x24ac68283231a5a 0x2fc16c82b306c2 0x319c24485751bf6 0x169415983ff135a) (w 0x24ac4c18dc5134a 0x334c5aa81ff004e 0x10400d8071132e 0x149405d40279a0a)) (q (w 0x167c22b85a10a46 0x7c4046816d0116 0x15e403786b5177e 0x4544cb8b5514a6) (w 0x34a400f8229004e 0x10400d8071017e 0x26d432f89031a0a 0x34b402783450cca)))) (q (q (q (w 0x7fc669892b0646 0x168403780168117 0x22c2b38ba30b32 0x2c00783231a5a) (w 0x24ac68280bf1a52 0x109c6d0401799a6 0x2e8c240854d14a6 0x26942d28a4d0d3e)) (q (w 0x34a400f80171b8a 0x2fc1918d2d03fe 0x6c0388997001a 0xcac1938d050082) (w 0x294a006c92b19a6 0x7dc32382670ad2 0x8a400685731b8e 0x34b4020898303fe))) (q (q (w 0x2fc669892b0646 0x24ac01381150636 0x24ac0138115162e 0x23dc065400d99a6) (w 0x371402783450cc6 0x45418d823507f2 0x34b4195800d004e 0x7fc669892b0646)) (q (w 0x6dc275400d9a0a 0x2fc1528b62802f 0x13e0378c0c804f 0x22e25b84b506c9) (w 0x106020829b1255 0x1dec3bb83e702ad 0x351a065c76f0efe 0x2f0209ec331063a)))))) (q (q (q (q (q (w 0x12f20a1c31f066a 0x7fe0f2809105ea 0xbd42988c6712cd 0x30b416842158122) (w 0xbd42dc8b2b1c56 0x8540ff42618122 0x8fc12d857883ff 0xa0c5fe80030532)) (q (w 0x2f7c04b85a5024a 0x3d41eb8bc505aa 0x6ac17a85b91656 0xcd41988261042a) (w 0x391c16a423f8122 0x85440182010566 0xbd419a857104c2 0x7bc6a342638122))) (q (q (w 0x82c5b3426d8122 0x24417a8d47027e 0xf5c13681ab037e 0xc74130428381ea) (w 0x17441104289863e 0x16cc10d8ab705a6 0xc7414480210546 0x351c09f8283063e)) (q (w 0xbd42dc8b2b04da 0x8045b3421b8122 0x6ac0df823f04c2 0xd3c1988323066a) (w 0xf5c048821b05ea 0xcd4130422181ea 0x2440ff8369047f 0x88610d82210646)))) (q (q (q (w 0xc8c19a821504c1 0x85610d82210662 0xd3c05f82a514cd 0x3d404882f5042a) (w 0x86e198832304c6 0x86c0ff8331047d 0xa946cf41ff8646 0x220410a81ff017e)) (q (w 0x86e10a80bf054a 0x1adc2e642218ae2 0x397c40182b5053a 0x86c2ba81ff05ea) (w 0x8fe0488403178a 0x2cac110867d16d1 0x9bc20182f50b72 0x24410d8575047e))) (q (q (w 0x2442018b688443 0x98c1388ba684c7 0x9bc11085711a6e 0x2f1416a8097047e) (w 0x86c2ba809105ea 0x24417a866e812f 0x9bc130831f15ee 0x82410081ff0122)) (q (w 0x86c2ba82b3012e 0x16cc15f8bb08443 0x25c10d85750442 0x15c404882f503fe) (w 0x7fc6a340978436 0x88620480f48437 0xa4c151857100fd 0x16e45958221046a))))) (q (q (q (q (w 0x24417a821b012e 0x886100828880ff 0xafc2d98a7f0af1 0x2ec403f8139052a) (w 0x3d41eb821b027e 0x25c0ff809105ea 0x2fc152804e80ff 0x7bc0d3807301ea)) (q (w 0x4fc110807f0122 0x142027c09105ea 0x2f3401f807b0f8e 0x169c12c8053048a) (w 0x80415f8e5f04c2 0x7fc2dc8b2b1762 0x2b3c04b804f0006 0x9d41a781b90366))) (q (q (w 0xfe03f809105ea 0x332c12d822f0679 0x9d41a781b3007e 0x25c0ff809105ea) (w 0x13c013804f00fe 0x3522013c1ff042a 0x3d201fc0910806 0xfc450404f9666)) (q (w 0x8540ff80bf054a 0x3d201fc0270aea 0x2fc15281ef166a 0x9c01f82150416) (w 0xa945ac821b0122 0x9c01f820b017e 0x105a013c0f5042a 0x299c07a403f852a)))) (q (q (q (w 0xa9404882f5069e 0x9c142804e80a3 0x1722027c2a500a2 0x9c02780bf0256) (w 0x2c4201fc03f0122 0x9dc130404f837e 0xbd4140834f0492 0x9a028c0270122)) (q (w 0x13c5b340538ad6 0x14c07a83d70356 0x9c01f805105ea 0x2c7c40340278122) (w 0x37fc3e98726807f 0x2b2c1908dfe809f 0x11d40eb811680a3 0x294c694898305c6))) (q (q (w 0x1cd2029cdfb1b8a 0xebc448407f9cd2 0x25e2ec8df48123 0x269434f824f0e71) (w 0x227c472891a81eb 0x3dc417412b9136 0x6ce206877e81ef 0x231a0dcc64f0fbd)) (q (w 0x7be3fa882b05be 0x7fe3bb8c310efd 0x20aa100c2e91211 0x209c417871b194e) (w 0x2e2a105c823103a 0x93c34f421585c6 0x21ac7028a848437 0x88643188670e42)))))))) (q (q (q (q (q (q (q (w 0x21b20ebc2df03ad 0xcdc5da422f8962 0x9161718ca6847f 0x2d840fb8b5d1385) (w 0x8be117885c849f 0x281212cce191769 0x96e4ba8bc7075a 0x149429385231b8d)) (q (w 0x23dc16185c303e2 0xd1453d866312da 0x13b429e8dc502de 0x118c24084510906) (w 0x17dc6968ac7079a 0x3414683230ac2 0x9866698a531306 0x61c2bb8a7309f1))) (q (q (w 0x7ac596882505c6 0x87c6fd832303ce 0xd7c2318483140a 0x27c2628a531306) (w 0x371a0f5ccd30992 0x76a10fc1f70ae6 0x5bc10c818b1926 0x37120edcd2d013e)) (q (w 0x40412582d90b9e 0xa34696826703b6 0x7ac10f8a25001a 0x1314260801f0b26) (w 0x24ac00682970992 0x76e52980411306 0x11142be838108b1 0x334c53d811683d7)))) (q (q (q (w 0x3414d898305c6 0x98210cc92b0056 0xa6c0e1859304b6 0xac495800d19a6) (w 0x165c2d089c684b7 0x6ac696808d04b6 0x25b416280b9177e 0x118c146816f0432)) (q (w 0x120c6fd82e308f2 0xac006829b1306 0x1cec2408dc51256 0x271a046c1c319a6) (w 0x1684696832d1852 0x2ebc1e685f70646 0x1cec502808d09da 0x11e42318cd30386))) (q (q (w 0x260c2418dfb05c6 0x24ac015800d0536 0x76a046c4811b8a 0x15dc0f580bf0ad2) (w 0x234669802b003e 0x2cc4ee41db828a 0x371422e82df03d7 0xc8c34f85931a5a)) (q (w 0xa6c4c1828d0bee 0x340ed84eb02de 0x234669802b1256 0x159c11e4219828a) (w 0x11641ca837905e6 0x96a0fec1fd09d2 0xf340fe841b0b2a 0x2340ed84e90432))))) (q (q (q (q (w 0xac0068cd30386 0x53c4e1408d828a 0x25b4161814f83ee 0x371416f83450cbe) (w 0x57c2b58251017e 0xcb42b085671a5a 0xa3420d85930646 0x3414d898319a6)) (q (w 0x2346d0892b0056 0x57c16f89dc83b7 0x334c191832d1a5a 0x3414d8983051a) (w 0x37140fec92b0056 0x2346d08399135a 0x76c22c845d0166 0xaca10cc02b19a6))) (q (q (w 0x8641bc8b090a3e 0x334c0e181db08b2 0x7f20edc1450056 0x164c6e2845d0166) (w 0x3466985f70d3e 0x8660468da10056 0x15cc05f84271a51 0x9460468da10aea)) (q (w 0x260c2bc821f017d 0x24ac015800d0536 0xc45be810e84b7 0x96c2bb838b00a6) (w 0x197c4b6893504a2 0xb7c059834508be 0x294c5268dc503fa 0x8642a6855d0be2)))) (q (q (q (w 0x34b40af80930e72 0xc8c18a832d0656 0x260c14b8cd3051a 0x24ac015800d0536) (w 0xdb40468da1028a 0x2efa018c1db06e6 0x5bc0af818314da 0x7a029cd2d1256)) (q (w 0x3712049c02b0aee 0x40416f82d91326 0xa3466980ff1a5a 0x24ac006829b1306) (w 0x15a45298093017e 0x24e0158031003e 0x24c087c32300a5 0x334c0468da11256))) (q (q (w 0x24c10f806a8127 0xa6c4c18031003e 0xc6495802b001a 0x371424483cf1bf5) (w 0x3414d898303ae 0x1a84334802b1256 0x34a4018846317de 0x45c049c08d1b42)) (q (w 0x294c4958cd3022f 0x24ac669810f0ad6 0x334a0a2c08d1b42 0x260a087c92b021e) (w 0xac006829b029e 0x45c529414f9256 0x2fc087814f0ace 0x36844958cd3028a)))))) (q (q (q (q (q (w 0x15a412d4117811a 0x45e08b85730aee 0xb746e284891bf5 0x34b4029810105be) (w 0x3414d8983051a 0x2346d0892b0056 0x24a0a2c1170062 0x34b4029814500d6)) (q (w 0x294c191808d1b42 0x3382029c92b19a6 0x4ea049c93505be 0x34b40498dc5090a) (w 0x2c2400f810f01fe 0xa340298ba30ad2 0x3414d898319a6 0x2346d0892b0056))) (q (q (w 0x2bc2018c1170062 0x303c64940538336 0x43e5d583fd07ea 0x23a08bce0310cd) (w 0x288c3fc403b8076 0x6340408d4e811f 0x1ac44a784df02de 0x149411383d10a26)) (q (w 0x123c633813b86f2 0x90c18284630876 0x284c6fb84f303ee 0x189455080bf1856) (w 0x9c2b883311962 0x22044958ca50956 0x35bc265874b12ca 0x51601585a5024a)))) (q (q (q (w 0x6bc29d8cc51961 0x51419d415f83ca 0x16940928d6f0996 0xac652892b02be) (w 0x118c6ad8a8a828b 0xcd42b68d571426 0x222c440874b028a 0x24ac65284ab0bce)) (q (w 0x4946b789650996 0x137a0a2c02b0b4a 0x63c2318c67198e 0x15b46ab8a130a76) (w 0xac2d281e3066a 0x7dc09d41d79256 0x118c2478df709e6 0x2fc63381131872))) (q (q (w 0x293465886251542 0x2dac0138571060a 0x1cfc40381d70676 0x3294255815f028a) (w 0x35bc4b284cb1256 0x44e01585a5024a 0x4ee26f891f09b9 0x112c3f880c10e55)) (q (w 0x8ec33c41458a86 0x2a846ab80810182 0xcec0a981591bd6 0x97c17c8305043a) (w 0xadc16c802b0b4a 0x54c19c84d082a7 0x124424283a518fe 0xdb42318497073a))))) (q (q (q (q (w 0x54e089837106de 0x1d34411818b0e01 0x144463f4159850e 0x15bc015801f1c82) (w 0x5bc1a2865f11b6 0x46c6ab8df711ea 0x97c19c83351256 0x2934292852f073e)) (q (w 0xb6415b8153135a 0xdbc01585a5024a 0x264a0a9c11306e2 0x54c63381d78746) (w 0x2072089c02b0226 0x11020a9c82b07d6 0x44c6a341db8876 0x1cfc2ed875a8227))) (q (q (w 0x654638803e83fb 0x250a01fcd571bd6 0xd14146865f084a 0x355c060803f19ee) (w 0xc1417c8deb1542 0x281c217846305b2 0x156452683b918fe 0x1694092869f1256)) (q (w 0x351c08989750056 0x8642a285388433 0x293421783b9140e 0x15642d2812512ea) (w 0xac6a3869f1256 0x75c0af41258226 0x49412f82b7035e 0x1a7c4ba892b0aaa)))) (q (q (q (w 0xac0898d470436 0x49624f868a8227 0xfac4318bb910d5 0x261c2a1415f8b02) (w 0x44c31f41af97de 0x1c44174877e83af 0x87e61b8a168433 0x8ee191832d0d91)) (q (w 0xe3a128c571177d 0xf6a12dccaf080e 0x28141fe8baf0816 0x324a130ca5f17da) (w 0xec4b24263892a 0x7940f3830314c6 0xee26284c10992 0xaa0f3cbcb0c31))) (q (q (w 0xae4085426d803e 0x166c015426f8222 0x9de297896484eb 0x32140c5a51499) (w 0xa3467b4283851a 0x162401542879bf6 0x1f840bf86f08513 0xac140825e8527)) (q (w 0x1c41468d1c852b 0x1dfc2368710852f 0x1c2c26a889e853b 0x61c0c5818f0e66) (w 0x2e4a152c8af10aa 0x31414742b5800a 0x142415b825e851f 0x117215cc9930502))))))) (q (q (q (q (q (q (w 0x1c6a161c41b08fa 0xbd63878727031e 0xae2182c1870e99 0xa4c3b142b98436) (w 0xce6026802a8527 0x10cc085433b87ae 0x106020802a867b 0x1c9a1b2c2b7061d)) (q (w 0x30dc0154369950a 0xe06535802a86e3 0x2be21c5c33b0225 0x10e419e438f85b2) (w 0xe5613385dc867b 0xba423688f91245 0xe762b780408733 0x327404e80990b05))) (q (q (w 0x117a04ec29b14b6 0x26e4277439f9cc6 0x5d43a743a38a12 0x1a8a1d2c8250eea) (w 0x2ce21d7c79102ea 0x1e343a284d50bb2 0xd0401b86c9074a 0xde1a0864b0e6e)) (q (w 0x13aa0a5c14b1245 0xf1a1a0c4ed1942 0x521ddc3e5157e 0x3840738b250326) (w 0x11ec20d82f28327 0x323417943cf86de 0x5960cd816485e7 0x4619783330021)))) (q (q (q (w 0x1fb43938c4d113d 0x9860da8260865f 0xcce2758a5d140d 0xf6e1be84670899) (w 0x13ea1f1c2e3058d 0x6f41a043f388da 0xbee17d82d287eb 0xfe60138b751265)) (q (w 0xffe01385750f81 0x100e018856f0e41 0x5bc36086c509d9 0x14f40fb8a73139e) (w 0x1c6c39985270e2e 0x33fc2d08298880f 0x1b92204c6db0b7a 0x268c5d7871102fe))) (q (q (w 0x19a41a3816f09da 0x2fc13384070812 0x1c7c50284630ae2 0x1ccc29384790e52) (w 0x100c1eb801f0902 0x2e8410743478e36 0x7c1a3857114ba 0x1ca438f8a0508fe)) (q (w 0x83e395840307ae 0x1c7c394828b060d 0x120423c847f041e 0x83c2b2872e841f) (w 0x259467f420f8ada 0x83e10780308517 0x13a45e3841b05e5 0x15a400f434793d6))))) (q (q (q (q (w 0x1c7c3948567068e 0xc2203c02b041e 0x18c39044098ae2 0x1c54107845f070e) (w 0x2c9409b87130812 0x1c4a1c3cb2502da 0x1b940d48a711646 0x18c2014387870e)) (q (w 0xe1c09c8a3f0dca 0xe1e6f584090e2a 0x9de15c82771359 0x2882201c4c909d5) (w 0x15bc1da440d975e 0x134076800315ce 0xf5c1fb87dd13ea 0x33fc4b2802b003e))) (q (q (w 0xe1c107871f0e52 0x106c17543b59bd6 0xf5c4b5804d16aa 0x37ac1c3871f0e52) (w 0x13610783b509d2 0x1ca41758b550819 0x13a41c387110e3e 0x83c1da804d0e42)) (q (w 0x2ebc19681c0809b 0x1ca4026841b05d7 0x13ac1c38deb0e3e 0x13610783b509d2) (w 0x13414d8b5505d5 0x37ac1c3871f0e52 0xed410784eb09d2 0xbcc21b8560809b)))) (q (q (q (w 0x1bc05f85750ae2 0xff45d784010e42 0x1c44203871f0e52 0xe1c10783b509d2) (w 0x17c3e680be8537 0x1c44026829b0dca 0x28a2026ccff070e 0x17e02f80bf0aee)) (q (w 0x6fc41a828b09d5 0x134107871f0e52 0x2e9421a83e08517 0x13ac183819d003e) (w 0x1b9402f87110356 0xc8c026820f0516 0x33fa02fcdeb009a 0x83e17a803f065a))) (q (q (w 0x38fc5388b910e25 0xa6e312802a8517 0x1c4c0b481391bd5 0x5bc6ff8b2114e2) (w 0x226c293832e85d7 0xbd644f8557112e 0xc1e1be83ed14c1 0x2b7449f809501e1)) (q (w 0x27a2078c0271902 0x9c37688fd0136 0xcbe2cf802a8137 0x6fc47a8cd10665) (w 0x28c40a08c80837f 0xed64a1802a8283 0x1a7a203c28d1561 0x15c4108401f803e)))))) (q (q (q (q (q (w 0xaa108c271063a 0x366c45842718b6a 0x1f9c5f48b96881b 0x17642964417804e) (w 0x9fc20ccce3173a 0x103405f802b1b96 0x846108831d063e 0x32ec1ba837709ad)) (q (w 0x15b40064375821e 0x10962b88dc4881b 0x1400689311a09 0xad4015400b8016) (w 0x2ce42ec864a856b 0x1b241d2881b09aa 0xda21dc78d023a 0x2ed201bc43b02ea))) (q (q (w 0x1b241d2876b09aa 0xde01b878d023a 0xdf460285d71165 0x5ec372417583f6) (w 0x5fc38843a58dd2 0x1c21d2c3a50322 0x317a21dcc7f013a 0x44a220c5eb00c6)) (q (w 0x2f4c3bf4443863a 0x11462ce802a888f 0xaa22ac4f70055 0x164401544579262) (w 0x11be2d2802a88b3 0xaa20dc41b0055 0xa7c015441f883e 0x11c652d802a853f)))) (q (q (q (w 0xaa239ca7f0055 0x28ac01544778d3e 0x11ee569802a88f3 0xaa11ec23d0055) (w 0x1a4c015447d95c2 0x123e365802a890b 0xaa090c1210055 0x30840154497934a)) (q (w 0x129e612802a893f 0xaa25ac5ad0055 0x156c01544b798ce 0x13062d8802a897b) (w 0xaa265cc9d0055 0x152401544cd9962 0x137629c802a89b7 0xaa271ce510055))) (q (q (w 0x285c01544e5982a 0xd0e1a1802a89ef 0xaa27ccb550055 0x273c01544fb97aa) (w 0x13fe581802a89fb 0xaa025c04b0055 0x28d401542438486 0x14266e5802a8a0b)) (q (w 0xaa116c22d0055 0x9ac015450b935a 0xbfe17f802a84d7 0xaa288c5870055) (w 0x160c015451b8b16 0x148e2e8802a8a3f 0xaa158c2b10055 0x97c015421b8436))))) (q (q (q (q (w 0x3d607a802a84bf 0xaa140c2810055 0xae4015421f843e 0xb0e161802a8573) (w 0xaa1e7c3cf0055 0xd1c015409d813a 0x9de13b802a868f 0xaa00fc01f0055)) (q (w 0x90448e402b8876 0x14b613684ea8877 0x10fc0a882bd0161 0x107c22e80a10206) (w 0x2860708b23053e 0xe1a058c16f02d5 0x29c41a6410395e6 0xaf61f589a882a3))) (q (q (w 0x38fc3668bf10c71 0x14642b9838c869b 0xe361b68e42870f 0x2a8221fc4d50de1) (w 0x62428cc73d065a 0x1f841918aa08a5f 0x1fb4264873d030e 0x2fa2297c7170a5e)) (q (w 0xcd45688acf0662 0xcc419a8a868a73 0x1bc40c687ed0076 0x14bc0b787e50a72) (w 0x10fe21f87ec8077 0x1f943f7818f0316 0x5dc0b9843e8a93 0x1d8a0b9c7e50fde)))) (q (q (q (w 0x15243f081730076 0x1f8201dc5190a5e 0x13540f6843f866e 0x5bc1a687e50fde) (w 0x1f8429c876283db 0x7b439e854902e6 0x26c279845082e7 0xdf4293834f1222)) (q (w 0x136c19887f117d2 0x8f403883230a9a 0x281421e843308f6 0x1f9c3fa87f707ca) (w 0x13b42bd8a5d0a82 0x1fb465d8cb7037e 0x5c40c487e10ec6 0x1f943f7873d030e))) (q (q (w 0x5cc38b803b02de 0x6fe5368aa08137 0x10fa0f6c09b02de 0x26c0f6876302f6) (w 0xa4a04dc1730e2e 0x5bc0df809b066e 0x28dc20b87bc82e7 0xcd45688a871896)) (q (w 0x1fb43f083f50662 0x6140c6818b0e2e 0x26c37881730e7a 0x5bc3f287ef0076) (w 0x6d464a403b96be 0x6dc5f580168137 0x131c1fb8bec802f 0x5e0db80170252))))))))) (q (q (q (q (q (q (q (q (w 0x5ce41782a50eb1 0x355c6a581971a9d 0x6de0c38dfa832f 0x6fe41e85e30b51) (w 0x1fec39f818f100d 0x1d140c3871e83db 0x194c40e42939036 0x24aa152c61310d6)) (q (w 0x86a1a6c5650656 0x15bc136434f84d6 0x38fc538879087ef 0x65418244179722) (w 0xc146058822860b 0x6143924305841e 0x1dca219c6ff0e96 0x99c2bf443d9bfe))) (q (q (w 0x10ac2a1443f98ca 0x11464be83eb161a 0x1c345fd818d09c1 0x2f4442f418d9142) (w 0x131e20480be88f7 0x121226dc2410455 0xdde1bb850d0a0e 0xc445883f712e9)) (q (w 0xdde1bb88850bb2 0x2ab21e4ca930791 0x2eca242c1f706fa 0x153c52145078956) (w 0x25fc2e144b18962 0x146627782ca8a1b 0x334a297c1831055 0xdce1b9856f0ac2)))) (q (q (q (w 0x14e63808d3f09c1 0xfd4277843512d5 0x6f61bb835f037a 0x10841b784371425) (w 0xb421b7c099127a 0x7dc4b943f585b2 0x108421b8372886b 0xc8c6ba437396f2)) (q (w 0xc42b483728843 0x98204cc0990ade 0xddc1bc426186ee 0xde61bb896286e7) (w 0x259221bc37712c1 0xddc480454386ee 0x153e1bb896a8a93 0x2af22aac3771409))) (q (q (w 0xddc503455b86ee 0x1e1bb80068abb 0xee22b5c37715b5 0xddc20943b986ee) (w 0x15fe1bb88f48827 0x2eba217c377085d 0xddc580458386ee 0x861bb80208b0f)) (q (w 0x6b22c4c3771959 0xddc6a141ad86ee 0x163e1bb89b88b17 0x31da2c8c3770e75) (w 0xddc094459386ee 0x14261bb85088253 0x15022bdc3770af5 0xddc2d1454186ee))))) (q (q (q (q (w 0x12661bb84988b2b 0x6ea2cbc37717d9 0xddc34e41bb86ee 0x13561bb84d48b33) (w 0xbf22cdc3771859 0xddc12f42fd86ee 0xa561bb829484bf 0x43a07ac37701e9)) (q (w 0xddc12d410f86ee 0x461bb801084b7 0xcca1a0c3770681 0xddc13b433386ee) (w 0xd1e1bb834684ef 0x26a2cec3771845 0xddc00b409b86ee 0xdde06083e2802f))) (q (q (w 0x7a41778021027d 0xf8e037876883d3 0x1f0a2cfc5e71075 0x176441d45a380de) (w 0x215a2d3c8570b4b 0x167c3fe45a98bb2 0x6845768c488b3f 0x159433945ab8246)) (q (w 0xd641a989d08b5b 0x14de33485368b63 0x1c743a1818714dd 0x20fc37b85ab1526) (w 0x1bc46a80630ed2 0x1ac433486810d1a 0x211441985b10d66 0xd541a9856d0ade)))) (q (q (q (w 0x16b442687c31032 0xc8c42b45ab8ce6 0x15c42cf85ab0b4a 0xa8c006459f8ce6) (w 0x16ae368849e8b4b 0x1022d8c5e70ff9 0xeb41dc45b38aca 0x16a22dac46f0572)) (q (w 0x167c3f182f9040e 0x138c35c833e8b53 0xb441b881e503c6 0x151c28285a91586) (w 0x15b4151883b013a 0x1f8c01386730ae2 0xf8a168c5ad0b3e 0xa8c16983e381d2))) (q (q (w 0x19cc2b887c30672 0x151e168859f0fc6 0x118c24089cb107d 0xca422f88570e86) (w 0x942cd82cd0656 0x15c42b68819135e 0xb6416880270ce6 0x1f8c2a382ef05f2)) (q (w 0xf8c16b40258b3e 0x15c43e182d1004a 0x1f8c15183390ce6 0xe7441940258b3e) (w 0xcb42ce85a285a3 0x38c07483510ed2 0x169c2cf87e301d6 0x167c19c87e281c7)))))) (q (q (q (q (q (w 0x2114092807481d7 0x20dc429835906a6 0x1d422a804080eb 0x2cc07580e3013a) (w 0x16b4426859f0fc6 0x148423c4075804a 0x1304195859a81c7 0xb4c10b85a701c6)) (q (w 0x1f8c03a84790546 0x2a4441f40e38b3e 0x1a0423188d507be 0x24ec29386b11226) (w 0xd4c13680e3108a 0x94429835906aa 0xb4c16c847903e2 0x167c3f182a300ea))) (q (q (w 0x962d6884d07ae 0x169c01282070139 0x11e415182d3042e 0xb442cf87e300ea) (w 0x20ec2d8859f0fc6 0x1d62b681c2804b 0x16d2071c583157d 0x8bc37040eb84da)) (q (w 0x8361068006824b 0x2fc03b833b16a1 0x1c2d5821d0446 0x29f2117c371041a) (w 0x2f6c0bd83f50166 0xd7c2228713039e 0x13ec19784cb1b4e 0x45435c86510f22)))) (q (q (q (w 0x9c09881350266 0xc94194822f0546 0x4c41968147029a 0x8cc01081d08267) (w 0xe7467340218472 0x51e1ce8d8e826b 0x2fa0a6cdb518bd 0x8de11b822f9b86)) (q (w 0xc6411b80a11731 0x2862b7884f0472 0xb2c36482610749 0x1bd40bc8766846f) (w 0x1c7a168c3a50e36 0x12da16bc76b1a76 0x1fe2118c4dd0462 0x176467f824f11b2))) (q (q (w 0x6bc25282bc8633 0x12bc2568688835f 0x2e040c642bd804a 0x15520c6c75b09b2) (w 0x338c639833b94ba 0x61c0c288a11062 0x21643ad88ff0312 0x351c0b78a6c86a3)) (q (w 0x22841308ce286a7 0x1e040bec17d02f2 0x2164136835106a6 0x196c18c8da486ab) (w 0x21fc60283f30d1e 0xb044488cd306aa 0xc6646782e301e6 0x21643c0817d11fd))))) (q (q (q (q (w 0x20c41ba8ce282fb 0xd440c3818509a6 0xd540be83530eb6 0x8445d6435182de) (w 0xc7c18c831d0f76 0x1d6c0c28ce3021e 0x351c1a8816f033a 0x338a108ccd30ada)) (q (w 0x61c0c8875b0712 0x8466a382111062 0x6543ad819d1061 0x351c10888a10312) (w 0x5ec1908830833b 0x351c0ce878111fe 0x14c71f895c833b 0xa342064053825a))) (q (q (w 0x17e2096c655058a 0x846012806d00ce 0x11d41228e670f79 0x7a410643198a4e) (w 0x836193800683d3 0x29f427182e9118d 0x5ec239811516ae 0xb3452880271056)) (q (w 0x3a43bd86490166 0x29f2166c0dd0e5e 0x4fc23982d9022a 0x5ec32480b314a2) (w 0x9c41580e90ef6 0xb3206ec0dd0e5e 0x38d206ec0dd0ada 0x832166c00d0546)))) (q (q (q (w 0x28641018b570656 0x15b4151841508f2 0x37652882cd01ba 0x15c405f856f1b85) (w 0x107c34a82cd8212 0x254505822e86a7 0x1a542b782b501c2 0xd4c1978455059a)) (q (w 0x386050831a812b 0x25400280031511 0x304c44d422f96ae 0x213c2c38555118e) (w 0x17042d0856a859b 0x156423b88c7071a 0x198c47b82cd06da 0x1cbc16e8187068a))) (q (q (w 0xb362318755109e 0x118416686cd1695 0x4c4073845f017e 0x3743fa822f0812) (w 0x3844338095000a 0x2d5c191882b04da 0xeac04584a8845f 0xcbc2a586a70822)) (q (w 0x145c29484f309ea 0x198c34888db09fa 0x1d540b78cd50cbe 0x1fd4454813102d6) (w 0x279408a88b50a7e 0x15b406e8571017e 0x11dc4638a89004a 0xe1401183730ab2))))))) (q (q (q (q (q (q (w 0xc8c415822f06f6 0x2d5c445826d09f2 0x2540028003109e 0x294a011c0a101c2) (w 0x61c4ee408b8ade 0x2cc06b872f05ba 0x231a04ac0dd0fea 0x5ac025816f0126)) (q (w 0x1d544158095160a 0x27946e1832d0646 0x2d5c2b68571017e 0x8c14680dd0fea) (w 0x24e1448a530116 0x8c4278afb155d 0xc1448a530116 0x15c405f8dc30126))) (q (q (w 0x432011ca530116 0x120c0d88dcf0446 0xedc09d408b814e 0x124c09440939136) (w 0x28663a8a50812b 0x137a053c005151a 0x226c1db89251c46 0x125c25a830e81c3)) (q (w 0x8be0fb83768277 0x153a04ac0950681 0xb3627784eb0986 0x13b204ac1b1012a) (w 0x29420d8c597098a 0xaf2187cb570646 0x170426f81630556 0x237c1c888f70d2e)))) (q (q (q (w 0x25ec31789810c52 0x7bc0c180c71576 0x231c3fa88a91056 0x8e0118a5082c7) (w 0x20f7c0250bfd 0x943024001804a 0xaf6012898e8557 0x32ca1a0c0250bf1)) (q (w 0x941e14353804a 0xd6601287b086ab 0xd8a1b6c0251619 0x942284363804a) (w 0xdd64bc8338804b 0x13a099c1330a09 0x2b62027c43d02ba 0x9b45bc437b87aa))) (q (q (w 0x74e01381d2871b 0x37045e0818116c5 0xd061a082bc8723 0x9e43dd82fd1af1) (w 0xb402b807704fe 0x6040c1870d1062 0x1e040b788a117f2 0x9e42418a2c84f3)) (q (w 0x21644ae82e706e6 0x5f439a82c302de 0x20c454e801084f3 0x2fe40c081830e1a) (w 0x107c22e84831142 0x1cd43c0816f04f2 0xe2c673401182fa 0x9e617c87ba82fb))))) (q (q (q (q (w 0xc943dd825b094d 0x4fc4d980210652 0x1eea010c13310b2 0x8417682f7048e) (w 0x1cd445081330e1a 0x5ec0c1803702fe 0x9c418815d02de 0x91e2b883748043)) (q (w 0x1b340a3427f902e 0x82405f80271412 0x42428f813712ba 0x145a0a3c4790546) (w 0x1a4446d84a907ba 0x10441ce869710da 0xaec708827509be 0x12e40a387bb05da))) (q (q (w 0x9fc3c081311122 0x13cc15184551176 0x11e410b81f1093e 0x136440b851f022a) (w 0x9d62d28816828f 0x4d613a81351b49 0x2fc0b581a913cd 0x22844ae82090672)) (q (w 0x11e428f8147026e 0x4d43c08109126e 0x205c151849f04ea 0x228425c84e0826b) (w 0x1ec03b83e50352 0x11e405f801d13ce 0xe2c072886d0ae2 0xa8c084813712ba)))) (q (q (q (w 0x1e0200ec1330a0a 0x199c4a7801d048e 0x8cc12483450ada 0x7612680271062) (w 0xc44247817d0269 0xa8c0f1840d017e 0x1eec15f84e480ef 0x51e151813f040a)) (q (w 0x5f609a82b704f1 0xf14037856910d9 0xcfc09982290c8e 0x51c0f889af03ca) (w 0x1dc0be813f06e2 0xc4405f80271062 0xa8c2b8800c80ef 0x171c22f407780ee))) (q (q (w 0x36241588381013a 0x147c09c813712ba 0x7403b878108f2 0x4d417c82ef0f76) (w 0x339200ec2d90622 0x3944ae83290272 0x74151802701be 0x4d417782f90f76)) (q (w 0x7603b87810622 0x1c34029851119c9 0x2fc3238063078a 0x4e418d8229046a) (w 0x4fc1b881f112ba 0x1e0419c801d08fa 0x9c41882a300ee 0xdc44c6895c803b)))))) (q (q (q (q (q (w 0x843c0816f08fa 0x6544504053803a 0x35467287351526 0x20c4151851f056e) (w 0x740108781004e 0x2e14450405380a6 0x61c0c780e50e6a 0x4e409b875b12ba)) (q (w 0x843c080530262 0x760138831003a 0x30443f8e13060d 0x2572010c87f0e6a) (w 0x26440b489270272 0x205a029c8bb0042 0x14e28780531af6 0x18c05f85710121))) (q (q (w 0x21fc1f6837d07be 0x269c34b818c80ef 0x66403983d700ee 0x866ee802100a6) (w 0x351c010801d0ff1 0x7600e8d468043 0x14e285828105c9 0x20c203bc52f0ef5)) (q (w 0x3b2048c7810306 0x37e4d0835b0906 0xcba09ac5710385 0x7441af81d5062a) (w 0xd2209fc0131ae6 0xb4137414792de 0xc843a5417d81b6 0x6241a88d470bb2)))) (q (q (q (w 0x179c191873e831b 0xcdc0c681890e96 0x210c0c94189831a 0x37aa0c6c16f02d6) (w 0x632028c18900a2 0x62402882eb0516 0x17c393405182de 0x5465c881508313)) (q (w 0x29c41888b8302d1 0x6340288d4a831b 0xcea0c9c05102de 0x35ca0f1c57b0b22) (w 0x29c40c981411722 0x10843d041e582de 0x5bc0f28a711646 0x78c09c8d4683cb))) (q (q (w 0x64c0f2800f147e 0x1bcc0c2873e83c7 0x62409784330bce 0x5bc0b481e300a2) (w 0x4bc0a08192825f 0x50613684ec825f 0x4bc0c9c3371a8d 0x7960b7898c825f)) (q (w 0x39c00a81850449 0x5bc591816902d6 0x78c028818903ca 0x106c179412f825e) (w 0x50420085830aaa 0x5060b785750aee 0xd7c00980ed171d 0x4bc01381410012))))) (q (q (q (q (w 0x1dac0bc86f881db 0xc8419b8dc08283 0x1e94028818902f2 0x1e9411f812f01da) (w 0x3682076c12f01da 0x3b602880ed0ae2 0x1446388321100d 0x2400980de82f3)) (q (w 0x4bc013817904c2 0x13ac41a807c81bf 0x1b4c2e184630ade 0x7dc29382c712da) (w 0x2e43ac856d0ea2 0x9c01d816f02e2 0x37c02780510312 0x1f607680bf025e))) (q (q (w 0x11fc2aa8bb714b9 0x20d45db40b98ed6 0x1f405cc0b909d6 0x4bc06f804f02de) (w 0xcec275407d8062 0x12046498ce882f3 0x1d64171807c83c7 0xec07680bf03c6)) (q (w 0x5bc05c8171004e 0x1440c480df009e 0x32ac2cb407d825e 0x1f431b82850816) (w 0x2e40b8874502f2 0x6240b780df009e 0x2d42027c12f00a2 0x1440c48141002e)))) (q (q (q (w 0x2fc02785c50f4a 0xf8200bc12f01da 0x120c275826d037a 0x64a027c16f002e) (w 0x5dc2c240518642 0x50c03ec45316da 0x14402780170606 0x2e40b784ce8173)) (q (w 0x2e44968b6c8173 0xcd45b140b9802e 0x24b403e40df809e 0x13c00b80df00fb) (w 0xcd40fe40df80a2 0x5c06f807d02ee 0x2e605c804f00a2 0x5c05c831f00f9))) (q (q (w 0x2f0203ec04f00a2 0xcc40fe8b6302ee 0xc7403e804f00a2 0x36c019407d80fa) (w 0x6043c04033890e 0xe4205cc8a10e1a 0x1f41d883210bd2 0xcdc1d840df809e)) (q (w 0x13c03e80df0172 0x5e0b780171292 0x2c2027c56d0061 0x6143a0407d81ce) (w 0x355a058cc070dea 0x271205ccd4f0322 0x1541b98007070a 0xeca02ac00900ae)))))))) (q (q (q (q (q (q (w 0x5c0b7866d09de 0xbc094405780fa 0x15c16582d109e2 0x1f4004801702de) (w 0x5c0b78518805f 0x554019405780fa 0xce00484f10252 0x44408580ab00a9)) (q (w 0xcc1d9802d02fa 0x5bc017805701b6 0x1e32017c07d002e 0x5c0b7802f09de) (w 0x289c44b402f80fa 0xecc0168d648067 0x5bc24185490f1a 0xbc03e8009002e))) (q (q (w 0x1b2413082d0805f 0x5c01782cb00ab 0x13aa017c07d0012 0xecc08e84830252) (w 0x2400b816f05a2 0x15e01783a100fa 0xb416582610d91 0x1f4004801700ae)) (q (w 0x2400b8054805b 0xe3422d405780fa 0x2ac2a784eb0252 0x42c0178009000a) (w 0x5bc02b848301b6 0x2bc275402f805a 0x120c137810b005e 0x140b7805701b6)))) (q (q (q (w 0x2b8c6a5402d805a 0x5c03e802d005f 0x442ec8d7c80af 0x1e340018057065a) (w 0x1f401682cb01b6 0x2444504011802e 0x540c88102805b 0x78418640578f22)) (q (w 0x107408680351346 0x160c57e8439067a 0x5bc1d18011002e 0x13bc06b84831382) (w 0x98201ac16f0906 0x22c01e407d801e 0x440b780d11b9e 0x5fc3c8403d8906))) (q (q (w 0xae200ac651002a 0xb5c02a408b8912 0x2ae00b82cb0123 0x13fa057c0d10569) (w 0x10042c7855501d2 0x164a068c4ed09d6 0x131413684c90526 0x17c6a380b901a2)) (q (w 0xfc055801702de 0x39540f6403f802e 0x15bc0578d7302ca 0x355c6a5818f032e) (w 0x4400b804f0062 0x31a202fc03f01ae 0x351c4e0837904da 0x5bc06b805f0906))))) (q (q (q (q (w 0x100c6a3405f807e 0x17c00b816f006e 0x17c017803f0906 0x1764016402f802e) (w 0x5c3c68d7d065a 0x160c277402d805e 0x11142be816f1356 0x26c1d7403f8906)) (q (w 0x11142be803f0ca2 0xb42418011002e 0x5401e84ee807f 0x5bc241803f023a) (w 0x2440168011002e 0x15200ac02d002e 0x54007802d01e6 0x1f400a403d802e))) (q (q (w 0xfe00b8037005a 0xfc3b38c6f1b61 0xfc08e82cd002e 0x5bc01e804d0906) (w 0x54007802d002e 0x120c649811c807b 0x5c0b78237012a 0xf400a800f005a)) (q (w 0x8dc241852c807f 0x3c0b78017007a 0x5601f802d002a 0x15a016c02f03ca) (w 0x5bc01780151646 0x5201ec011002e 0x2c8c3c883c9006a 0xbc008801702de)))) (q (q (q (w 0xb6016803d002a 0x35c0c6837b02cd 0x4400b816f060a 0x46016802f002a) (w 0x295c0a88195082d 0xb40088671041e 0x5bc00b802f002a 0x2e4471f8d728023)) (q (w 0x561c4819b14e2 0x24aa00bc55908ed 0x63c218402d823e 0x2982017c0ff1052) (w 0x17b453c403586c6 0x4b434c403d85d2 0xa343078532807f 0x2ecc093886a80ab))) (q (q (w 0x21ac29382a480af 0xaac354405f90c6 0x39ac380407d89ea 0x26e1f9871a8123) (w 0x15e0938057118d 0x2ae28085031219 0x2be0e386b50f5d 0x5bc04a8a9705a1)) (q (w 0x86010870c8173 0x26d46188aeb0b85 0xd14331866511ee 0x1a5c09340d18a4e) (w 0x37e33f8ade81b7 0x198a073c3f115c9 0x3ce49180ed89fa 0x38dc49583a91c81)))))) (q (q (q (q (q (w 0x22e136808a8207 0x42e00b83b90571 0x2262086ca6910d5 0x15c407f402f805e) (w 0x1f60e6807c8223 0x2fc2f3856f1c2d 0xd6208fc0ff0222 0x1a416482c7054e)) (q (w 0x3542021c04303ee 0x44405f815d0ade 0x170a034c0ff023e 0x311c445411185c6) (w 0x17aa08fc887111e 0x1a45de412780c6 0x1a3c32d822e80d3 0x6bc3cf80248253))) (q (q (w 0x119c1be85bb0daa 0x9146f5894918fe 0x29446fb83eb0a4e 0x38dc14480691c82) (w 0x15942b68d4b03ae 0x9c55040259256 0x2032012c025025b 0x1c643798815042a)) (q (w 0x5061be8034825f 0x37dc6f583191a9d 0x179c2b88e41111e 0x69c0d18027025e) (w 0xc3c2b7802500d2 0x3fc6a5856d0226 0x75c0888dea804b 0x3fc2b280248223)))) (q (q (q (w 0x5e443280be804b 0xfdc2b7857109fe 0x4be03481ab004e 0x2fc19a8a371c19) (w 0x13547208d4f00c6 0x1a4198856f0356 0x9401384ff0287 0x25f4369811082a3)) (q (w 0xdf423683f30a4e 0xc3c7208deb03ae 0x15bc0a88df718fe 0x351c4958025025e) (w 0xf4471e85088223 0x14ec2c184d705fe 0x330c5d5826d03b6 0x442097c25b0666))) (q (q (w 0x94c2bc4111994a 0x55636880be82a3 0x12f20aecb3d017d 0x94c27b416584a6) (w 0x5c6129821282cf 0x1e9a0bbc253059d 0x94c1c1417d84a6 0x61612880be8303)) (q (w 0xe7a0c4c253043d 0x109405f418d84a6 0x2fe09a80be831f 0x4d6004800f027d) (w 0x5aa02cc01100b1 0x24b4706413f819a 0x37aa0c9c3350662 0x75c051ca510146))))) (q (q (q (w 0x64c432419783ee 0x37dc0128059032e 0x15946a3856f1b4a 0x2a84495856d1256) (w 0x3c40a18025804e 0x4440088069066e 0x962b68d47004a 0x24ac012802709fd)) (q (w 0x40c5de4025825a 0x6e407987fa80d3 0x205429380250582 0x946ab40f183ee) (w 0xf1c572870081e7 0x4b623381408223 0x3c448e83130201 0x197c481826703ee))) (q (q (w 0x29446d28df71246 0x19da078c0f305be 0x1a04589828f03de 0x1acc35883bf0cb6) (w 0x55c2f3804700da 0x22fc29381f7015a 0x208c4158153103a 0x943fd878f104e)) (w 0x8f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(5,128655881101459),(6,1917106),(8,1761313),(10,118208171581585),(11,1139547610694779085),(13,15704932439),(14,16912932988),(15,1139547610761846990),(16,623986462644401837423509233696),(17,16107888752),(18,1581242),(19,1581239),(21,15168356438),(22,1917085),(23,128657893703713),(24,1917143),(25,8486511185786645037089),(26,155185875094005305429377127048888541528096),(27,105563720744993),(28,1035928528602734689),(29,12214255649),(30,37783396411920546149957657),(31,1589897665813340182),(32,1917111),(33,6287829258592954823239396564885526),(35,2676402520823966868091014096912211753424052271),(36,128655343878160),(37,1121525513992978611),(38,1013428126544494616),(39,1892567),(40,1581213),(41,76473745650164371560259734),(42,443211853725340544760767782934),(43,871584749913088770774127009824),(44,704545),(47,5030607096390449619661990321045536),(48,15704653840),(52,1523870),(53,1695790),(56,14362787926),(58,1892547),(59,8855301933377975492641),(60,130568453148416927244681254),(62,4206335084793312657414),(63,138554169819160),(65,708186330525489717430808944659),(69,1139547609352487065),(70,15705317591),(71,138550948839478),(72,1008892088102395920),(73,7140002459411986941418864359735375),(74,1013423728632242329),(75,98967590600829),(76,14161666199),(77,846809020918896792027456340023),(78,124259176767671),(79,15704752156),(80,1080951332146298992),(81,594267439515949802801506738214),(82,299615645461932318730632953888),(83,1080951332012187760),(84,299615645461810701747874029590),(85,1657386792058101839),(87,11142914320168420458531),(88,7084252369418885275673),(90,11437274089914821189654),(92,557139516236325778716399738913),(93,299616552525263421529146122272),(95,1597486),(101,7261716728910819203424703360581662),(104,5132006769236935738216188605825056),(109,15200662105624071036960),(110,131955825238128),(111,128452537762139101943423050),(112,106394327572166722704310384),(113,75263934296753965173850257),(115,34155991763765507513384977),(117,9335174030109829611714),(118,97020761604570819439550502),(120,614090803705731138920934465568),(121,1523776),(122,9335174021863827734696),(123,9150593972440189042721),(124,6957173539756478022558477596229657),(126,36574175471421784959868953),(127,1917121),(129,1523743),(130,9150666050926625734753),(132,1058448728715944075),(133,9335174026811630346434),(134,9150512885652033036366),(135,76170628602887901772218513),(136,39881383643373515845804563701952872480),(137,2039994),(139,8855473096552094556231),(140,1916992),(141,123160135016604),(142,864778000343892001),(143,108208011521560232057323558),(144,1139547610090528951),(145,118208171548817),(146,343044507239949359196583111085979737899055),(147,8486322008208714358823),(148,103669853607938883508887577),(149,7626800101776549316084055187292256),(150,20106885885986636622106203390413652000),(151,41875732781496899655978539751644070033),(153,102816619511965),(154,1597611),(157,76472896883739457244954776),(158,1581237),(159,87971601784979),(160,18943588268311194510422012578471624736),(162,846820506821127387566534443087),(163,36574286084320138245832736),(164,1892398),(165,279803768576604373966018437152),(166,69520835506141546326384679),(167,128658295873575),(168,1080992568866095151),(169,8855365002463449587776),(170,1859630),(172,1008911880117420065),(173,963870386419859479),(174,58639691477374792870477870),(175,911198830801286066893874798640),(176,34155733486838724384120864),(177,2765619107595204950145381918234197714673066010),(178,1099006964489412655),(179,8486344547652093394991),(184,8486326520609804279855),(185,9335169499568207233057),(186,9298212981920081043527),(187,5132029044302060202455005937057839),(188,68010194889095908745805969),(190,8633918497493259206703),(192,8486470661088258187311),(194,10603577374),(196,8486344548204063932463),(198,69521204589647310141702191),(199,16643981358),(206,1134975279509544985),(207,1013430875927601309),(214,1013416579323601041),(216,9335065929424651698336),(217,9150449851754554531870),(219,1053925880050753565),(221,1013423728632209553),(223,1974467),(225,1917123),(226,8265136759850902552728),(231,873790146729820294),(232,873792345753075846),(233,74960558977053760920043654),(234,124804368777350),(235,1523832),(238,873791246241448070),(239,873793445264703622),(240,873797843311214726),(243,7626800098753644282063944331755574),(244,1121499123834781831),(245,5571209475026080645152),(247,1787947744971800582),(252,8633918487047965851782),(253,138554170261582),(255,931005871429635980159749652510),(256,299615645461932312132623532057),(259,139103456157864),(261,41210936217157393979016444960349552672),(262,1139513521606033543),(263,1008911879848075288),(264,1751943688910815250),(268,9150296712868308394014),(269,139104932823213),(272,41210936217151951820151936521968410656),(277,10994736881380184383498),(278,139104932872402),(280,626472924144758580237777051800),(285,1139513520666378273),(286,1139542662825386197),(289,9335174029561080193193),(293,36572404367797585294180384),(295,1135033562148757543),(298,8265105217604838694970),(300,138552290820143),(301,9187491965286881665169),(303,1139547607003398312),(305,9187491972433707212945),(309,1139547611097473245),(310,14832820430),(312,1135043460707328178),(313,972895730300936330),(315,9335174024612942643394),(317,15705006261),(318,9335174030106943537182),(320,139104932790441),(321,1916979),(323,70728765066429171218440224),(324,115),(328,11289920815357093109778),(329,878307490923741217),(330,1139547609419382956),(331,529893349543414572965024759839),(332,1139544861915750605),(333,1139547610694828214),(334,9150296712869919252510),(335,12550824083),(336,1013428125940572305),(337,12550856883),(342,968376736504078475),(343,927847086958313519),(344,109413957820551),(345,15705358563),(348,139104932823256),(350,1747451636638908488),(357,1008911880251703329),(376,842260551761535062),(377,8486475169637500330190),(378,5030631862445970836595770831593519),(381,1121496924475826326),(384,2292130182306663800595177550299156),(386,1008911880117485601),(391,16107708528),(407,15168323762),(412,12550856782),(416,247613398103517339262421909510),(417,9187559539076864073941),(419,72846267147486191104483522),(421,8486466127797655748697),(422,16980517037),(423,1139547611097473197),(425,1823983689890258962),(426,37480722275694266527842348),(427,129205167022126),(434,1116998273120665752),(436,37221467107853044957138850601087918112),(438,68623707732133950399835851584589914146),(439,9187559539076125843607),(440,102816686727303),(443,11437526309087280939033),(445,7084391982655930638369),(447,299615645461887267888804659225),(448,134155586724023),(451,8154438276061863305367),(455,55916988589755603762937888),(458,279805884528870633537433624608),(459,131953878524016),(460,299615645498780756036223762457),(461,1035941177348661382),(470,1139544862318362829),(474,139104932741298),(477,75264487699076176057335889),(478,1504253408134668358),(479,13245271208861257801798),(480,8855270421928506237040),(483,1080987069696835665),(487,1121522765482598606),(492,1053922586415644763),(493,103367622153040725921095702),(499,8486430102296889712670),(500,12987052816778052313120),(505,12618117929805699014681),(507,15772393687),(508,7932942225441410826304),(511,127005874454574),(514,1974318),(515,1950157048633409558),(518,1892530),(521,8892344074404669964448),(524,138552290705455),(525,14430150867),(529,100617461899414),(531,34156139337725794375295008),(535,1121515617918664857),(538,255035295166715121084143968278),(539,9335065929974340403360),(541,91277921235013572783104045),(543,4169450606597081784352),(544,8486430115494854254631),(545,16711688373),(547,9150296712870456139806),(554,15772475619),(555,873801144060690566),(556,16443531475),(567,16980582645),(568,124258908332215),(571,139104932954332),(572,102816619479190),(573,8265105228602035347534),(578,2454451367623817491130020786528303),(587,139104932872370),(588,1085491218274820249),(590,74961887183172657987985472),(600,2535581007247682051848164851703840),(603,139104932921528),(604,138553498763357),(611,1761326),(613,124259176693906),(614,1139547610694869174),(618,1139534413803233425),(621,10994750418568285085706),(627,74961702814824861019668632),(636,139102651064498),(638,127243907094936548807204902),(639,13087752374),(643,12987503185538090393632),(644,117659825176744),(646,1544801199621603384),(648,16174768309),(650,15906685155),(653,6899906536317224304774),(654,138549069479983),(655,102816619380886),(657,12550856851),(665,12618009843414642122777),(666,7084369463005371957271),(667,1950120765420929071),(668,106394770293986003725320208),(669,1080992019110232232),(670,1116998272919207993),(672,8302025741648572702865),(673,1139534415615557826),(680,1139534415279661201),(681,1121530462131069129),(682,1013429227600052418),(683,8486511180284925698087),(685,75264635363109005894017224),(686,1121520016837673154),(687,31435871654542306642878486),(688,9335151511563212128460),(689,138554169753616),(693,9335151509363584729282),(701,9335065929973467701393),(703,9335174021313266729120),(705,1013426478418247825),(708,75263934301253165546471581),(709,6899893026069574566044),(710,1819518576525467666),(714,9335137992516784636064),(716,9335065925025665376409),(717,98967590600871),(727,702645114417979425),(729,1974455),(741,107212048482320),(745,15705366606),(746,5030631860934444735308793803636880),(750,34155991763778153507848224),(752,9150666047630171045977),(758,37783396393906147640672288),(759,2398324453952576544793),(765,36573843362457421347078166),(768,34155991687204313848209440),(773,9150620988537844391975),(776,3547439),(778,3285257),(780,931005871429744064899861381174),(783,3449113),(789,12986944724889504055321),(793,11031603344631304355874),(813,3547447),(814,1035908187906162790),(820,3547457),(829,34154552728566677006180377),(838,3514711),(842,1080944184179867760),(850,1116972981198831736),(858,11142342363015744405542),(867,708176662587380121594640662619),(868,864778000343957537),(870,87421443252359),(871,1080969473349263407),(879,36573843403009611417452576),(880,39881383643388025501506792008601681967),(946,128655343943704),(964,819735405792378934),(966,1008911880251736097),(982,4169450593402942259232),(994,279803768724178326555627741209),(1000,12987052816778589241376),(1002,34155991763780352531103776),(1023,16913031354),(1031,138554170409056),(1074,113262181089327),(1119,8486466157489234174016),(1121,128658297012326),(1133,3383655),(1134,2941249),(1135,3383583),(1138,9150621011627119288416),(1139,9150621011629736509529),(1140,69518842983037269615321177),(1145,8265069192108837552161),(1147,3449209),(1153,3383599),(1161,36573843430029008950460454),(1162,3579082729848245256224),(1166,11142297321521979711530),(1169,11806425149669892284448),(1171,87971601784967),(1173,1917114),(1174,106114214731921),(1175,106393368057717874364260432),(1179,1022417731398590602),(1180,118211527385238),(1184,1121523864993988761),(1191,3514721),(1192,279803768724178326555694850080),(1198,1134987379708313724),(1199,6862904954082770862138),(1206,3383607),(1209,19647073926779507122053142),(1214,3383639),(1216,26296202859679909463449626),(1217,15704965174),(1218,9150593984536427307062),(1221,9150593972441799458873),(1222,102815075917963),(1229,7932924192900087103622),(1230,842260551895662682),(1231,102815008735371),(1233,118209782218911),(1242,3481969),(1245,11806208971939372072977),(1247,8855364983771751915550),(1261,279794095952431733781381193750),(1266,8855473083357954695207),(1270,100616656593031),(1275,864770298594459695),(1276,68009161628214152028225583),(1277,13577366650333239574576),(1281,927847086018789423),(1287,299615645646426766220475121711),(1290,842260551761551505),(1309,139104060383445),(1310,927841582420713503),(1311,123705729695889),(1312,3579082729848245190688),(1314,10671570967),(1319,19647110851799450076315670),(1320,16107651184),(1321,16108044400),(1328,29319698144468883111936022),(1334,102815075917981),(1335,96718234826095207838384153),(1336,118208238706823),(1337,299615645461891771489036132384),(1338,100616052662425),(1344,138554170064950),(1346,299615645461891771488432029721),(1351,119311374639250),(1353,123707608785053),(1355,1013430876330262673),(1360,12483739702),(1364,10671570977),(1373,10551929453568162258970),(1375,1121520017039089872),(1378,29319845722928921377816598),(1383,869295894964723857),(1399,188570606698528),(1400,100616052662407),(1404,34155991687204313848217632),(1407,1441205211435040793),(1411,1892538),(1413,972895730301067417),(1420,26296534905579585849786399),(1437,963870386017198219),(1444,15033409632),(1446,1080977169931173935),(1447,86871082917935),(1449,16913121358),(1451,16913399920),(1453,16913268832),(1455,16912924726),(1456,16913317990),(1458,16913006656),(1466,7084391984856363483200),(1467,197366699720752),(1468,121510397894802),(1472,138548934877277),(1473,8264857502583775559738),(1474,123705729687702),(1482,1008919575893114927),(1486,113259362074671),(1489,1974499),(1493,1135030814645682332),(1497,12987016787981905813536),(1498,16912728094),(1503,15704768542),(1509,9150548930945954291766),(1511,1117015867252736089),(1520,1085491218744606873),(1522,255044967790932805512935505942),(1523,8855364996965891448886),(1529,1008925627905581208),(1535,108202698242195238399959087),(1536,114912791191690),(1539,702645114417717281),(1544,9298276032309361516649),(1570,138554169868318),(1571,13208413754460270772262),(1574,4464580488031405129753),(1575,1121521114201645228),(1583,8486430115490425069607),(1584,128656686399566),(1585,1008919576832639023),(1586,1441214007527989280),(1589,87421510426759),(1590,26296534901072137126412313),(1599,14362820694),(1604,1441218407722131481),(1619,299615645461932311582263738393),(1620,123705729687687),(1631,100615985504289),(1633,1121502421430042769),(1641,2064618),(1643,16913465464),(1646,1135043453593067613),(1647,534854175943384603354314457224),(1648,170978420654112),(1649,16912613392),(1656,6862891440529069260833),(1657,1117005965338992671),(1658,138550679789622),(1660,75264635291046463315312792),(1661,279800745413397015364444094489),(1662,927841589400092719),(1663,16912678936),(1667,864770297587687455),(1681,702645110793838625),(1684,15705161806),(1699,2064570),(1701,15033909344),(1702,927827288299634705),(1703,12483428368),(1706,36573585126071831024295968),(1708,927827294809350172),(1713,26296534905579585044480031),(1716,1117005966950203439),(1720,118208171581593),(1726,1008911880251195425),(1732,8634098644228005576842),(1733,138554573144176),(1734,113643491624268673533354039),(1740,1121530463137374361),(1744,15705309280),(1746,1925166),(1747,1121514516997619865),(1752,7600923336367873310753),(1759,136355146842232),(1761,1080977170870698031),(1762,16644915320),(1763,15705358438),(1768,648567828726947869),(1769,128655344189494),(1775,138548129423407),(1778,138548129161247),(1781,12483493912),(1787,15436562534),(1789,15704719384),(1804,138552289910815),(1805,871584749913088801011032358944),(1818,131957100331120),(1819,1695930),(1823,87421711687819),(1824,13825949774),(1845,702640713217318928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576215 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x149c6c685370db5 0x11c6fb8a5105be 0x3694078801100b2 0xd02036c53f0ade) (w 0x19c1df846508d6 0x2ffc48980c50192 0x217c472837d0abe 0x224c44b889b0aae)) (q (w 0x11c16f806d0f46 0xb04078801100b2 0x75c6d2856f0a7e 0x84421482bc808f) (w 0x11e2b2804680db 0x26a056c0cd1709 0x11b4286409b917e 0x1f462340c587e6))) (q (q (w 0x6402280871022 0x247412582c70626 0x236c4b6890303ee 0x6616f83490cbe) (w 0x149c491866900f1 0x99c5284079872e 0x14fc0fb80790032 0x36946fb80f305be)) (q (w 0xdf406240198aca 0x7dc2cc80a280f3 0x353c231857a8147 0x149c1be80631226) (w 0xb7c0fb80a31c82 0x1646fb8a5101e6 0x11c03480191b4a 0x351c2b282c109fe)))) (q (q (q (w 0x9b4085401983ae 0x660898018808f 0x2e2051c1b504b5 0x43a05cc16f0b12) (w 0x15b400c40c58352 0x3260598b848033 0x3c63ad818b0e19 0x2cea080cdd10e95)) (q (w 0x43e0b6810b8342 0x152a0a1c2170b35 0x4d61b0835d026a 0x15ec0d884010aa9) (w 0x6449541578352 0x253c28384768033 0x319421386670a9a 0x65e0d081688327))) (q (q (w 0x66e382818b0ea5 0x301c2ea84c9033d 0x1d520cfc01102de 0x4020d7c72f030e) (w 0x26402941b18bc6 0x26600c8aa080a7 0x226c44b8bcf06d1 0x6e64af8cf0836b)) (q (w 0x6f65478b790571 0x29d2047c019011d 0x322439741c78342 0x20ba0e6c82b0d9a) (w 0x22fc01a84670226 0xffc41384c718fe 0x1e3c40e87e102a6 0x38dc00c80250ff6))))) (q (q (q (q (w 0x36946e940358512 0x71c02441db8032 0x804293876501ce 0x31844618dbf07d6) (w 0x57416c8da51c6e 0x41400180050012 0x5240ed803500d2 0x52c11040038226)) (q (w 0xb640c682d4800b 0xe5430089ed08c6 0xfac10085271bd6 0x38dc7208df703ae) (w 0x264074810501e6 0xd6089800300d2 0x50404781931309 0x1e1c3f38be70fe2))) (q (q (w 0x6401287e10fbe 0x31fc00182891c6e 0x4b44174049806a 0x1e3c40e8153104e) (w 0x23e71b80250ff6 0x149c36683c70729 0x21ac110886308ce 0x2034293839481cf)) (q (w 0x35a2096c81504aa 0x5762338bcf0d9a 0x5041ca85270f69 0x4b46fb83eb02ba) (w 0x41404780e707d6 0x31fc71b80030512 0x44c0348049006a 0x369471a4003960e)))) (q (q (q (w 0x7345a640358006 0x12671b80250cd2 0x11241de808900d9 0x178408b83db00ae) (w 0x1a841f480dd18fe 0x41402486830d1e 0x22a43d78069116a 0xd400c87f510ce)) (q (w 0xd600188c71c6e 0xc01a856d1c69 0x38a001cd4b0226 0x24aa01ac34304da) (w 0xdfc6f540499b4a 0x294463f8df703ae 0x3cc0d489a314ea 0xc024809900d2))) (q (q (w 0x12471b88648007 0x264020856d0006 0x2bc40828d4a8007 0xc01d806902de) (w 0x179c69140578032 0x28fc71f8a750372 0x5bc578817103a6 0x3cc00c80030076)) (q (w 0x12603480570092 0x3cc71b8a75033d 0x64001803b02de 0x1a402b80491a8e) (w 0x32fc03440498ada 0x15e00c80030076 0x12608980491255 0x160a034c1af1055)))))) (q (q (q (q (q (w 0x1b62bd857f0916 0x22660380b10e35 0x23e02481030ed5 0x21040ca8a75041d) (w 0x1ffa058c81b02de 0x4402b849b0aa2 0x23c058836b06ce 0xc00c803b0092)) (q (w 0x29d41494057804a 0x124047816f00ae 0x9400180190076 0x64453a871e80af) (w 0x2c6004816f0b96 0x23c058811300ad 0x9440d80190076 0x9f2001c0490006))) (q (q (w 0x16cc0014019869e 0x9b427440038132 0x8601088ba804b 0xa024c1bd0459) (w 0xc8c00140578622 0x2661938002811f 0xa058c2330005 0xd5c00140dd8472)) (q (w 0x39e22b800281c7 0xa079c1390005 0x4c40014103862e 0x4b609b80028227) (w 0xa098c32d0005 0x15c11541378636 0x50602b82908273 0xa0aec2a30005)))) (q (q (q (w 0xc540014171853e 0x6be1958002831b 0xa0dcc99d0005 0x11e400141c788e2) (w 0x75e5498002839b 0x2e0a090c1210005 0x2dd400141db80ae 0x7961c0800283c7)) (q (w 0xa0b2c1650005 0x59c00141ed863e 0x5de0bb800282cf 0xa0f8ca150005) (w 0x29b400141fd933e 0x5f60be80028403 0xa102c58b0005 0xbc400141098212))) (q (q (w 0x84628880028413 0xa109c3390005 0x146c0014207840e 0x87e28f8002842b) (w 0xa07cc05701f1 0x148c00141f983f2 0x8ae1588002844b 0xa117c27b0005)) (q (w 0x62400142338476 0x27604e80028313 0xa005c00b0005 0xfe40014235855a) (w 0x8e61bd8002846f 0x136a11dc3710005 0x2634001423f80ae 0x7a60f48002848b))))) (q (q (q (q (w 0xa099c1330005 0x15c0214003841a 0x15e0d780028087 0x86450802110d9) (w 0x2f92106c0e301fd 0xfac0158467018e 0x371469480311b8e 0x1ac5298983177e)) (q (w 0x35f2123c0e30566 0x834123802f0bc6 0xbe0718da101c6 0xc416f8b190055) (w 0xacc4c18119177e 0x4dc146818f1b4a 0x4c4047878d0057 0x3694669402f805e))) (q (q (w 0x32017c02f031f 0x40e017856f0206 0xa3416f898100e1 0x4644c18bbf0062) (w 0x4546d28dc5001a 0x37a017c02f022b 0xf6c562868b0942 0xfac1be8185018e)) (q (w 0x35f403b88f308ce 0xce02c80f70066 0xec0198da501fd 0x3682017c103005e) (w 0x122017c02f1b4a 0xacc005c0310016 0x10140c7802f1b4a 0xce6d28040805f)))) (q (q (q (w 0x3e41f9402f805e 0x39c0f581fc80ef 0x46206fc28d18d6 0x1a5c49740f79aaa) (w 0x12ec1f6879f06da 0x249c07b8e6b0966 0x3cc0fc809f0d9a 0x1dc6fd80df0226)) (q (w 0x371416f837d08ce 0x4644c18d291b8e 0xa242638071001a 0xbc2f48da500d6) (w 0x36946698da51b42 0x61611c81da8207 0x8041828169124e 0x40c0c7816f011e))) (q (q (w 0x334a017c033005e 0x40e159800b8016 0x32017c02f1b4a 0x45401580e3031a) (w 0x38e09880368057 0xac07f802d006d 0x89c29d402b9b4a 0x4562a9855a805b)) (q (w 0xac6d281550015 0x1fd20aac1690057 0x1e46fd418d83ce 0x260c16f852701be) (w 0x4646e38d2914a6 0x131c0388dc5001a 0x10140358da50056 0x249c1ec81b881bf))))))) (q (q (q (q (q (q (w 0x4b4079802f034a 0x32a46fd418f8056 0x260c16f852700f2 0x371c69481f914a6) (w 0x1c40178dc50232 0x3cc6d2806b098e 0x20ba017c02b01be 0x1014017406b8136)) (q (w 0xbc0b78154805f 0x26c6d2818e8137 0x27e0db809e81bf 0x44c6d280df0232) (w 0x2c015802f0136 0x5240198da50566 0xae363888e8017 0x99c35a891d0299))) (q (q (w 0xce157800a805f 0x26e1208633047d 0x2be0e480af0f1d 0x4e206fc1530fa1) (w 0x1bc00541498c8a 0x5560da889e829b 0x63e013849d1045 0x2e436482630239)) (q (w 0x43c0bb40b982de 0x2982087c00b02d2 0x1c6c29a815308d2 0x4762228823117e) (w 0x42e0b6810b02d1 0x2d662f80b50e41 0x5aa0bbc1a3124d 0x6d654b83fd070e)))) (q (q (q (w 0x11dc14a811b0389 0x2642a281af0262 0x59a08dc29b008e 0x89402381e901de) (w 0x3be005856d035e 0xa6c0b3c281040d 0x46e077811a836f 0x46c0dcc2990ab9)) (q (w 0x3be23780ef036e 0x99c21f815f11c9 0x2ec47481468237 0x15342fb85a10256) (w 0x9b4098802b0236 0x23dc32f88df04ce 0x248c33289b50cc6 0x14f4011856d0416))) (q (q (w 0xae00582cb01de 0xbd4110814b1b85 0x15b4165853d0416 0x2c0158071179e) (w 0x3e4299402b81de 0x1dcc3b183e70efe 0xaa05dc5e90e22 0x317c33d402b8aca)) (q (w 0xa642d081ff00de 0x15b423185550c32 0x44491866311ee 0x4c40e040f98016) (w 0xbcc20d811b8b06 0x9b407c84e909d6 0xac2b6804d055e 0xae00580ef0a7a))))) (q (q (q (q (w 0xae01585650045 0x3e614e806f0219 0x25b467e806f0169 0x4366e189230cbe) (w 0x1dec3bb8a730efd 0x14f415780f9021a 0x1c40ad82330aca 0x3bc005856d0056)) (q (w 0x82c16c823a8057 0x111c0a540f9831e 0x2c109806f0ee6 0x4ae0378218821b) (w 0x370c109800b021a 0x3e600582cb01f2 0x118c275811b09d1 0x534109410d8b86))) (q (q (w 0x1dfc293810c8237 0x198c47b811b0eee 0x4ac119800b1246 0x13e401183f70066) (w 0x3e4005821302ba 0x3bc01585650ada 0x1dfc10c8a7281f3 0x1dec3bb876f053a)) (q (w 0x8cc07c82af0236 0x3bc01585650ada 0xb743f3402b8016 0x5345a940ef8e42) (w 0xae0158bb50056 0x1c6c413812900d5 0x3e608d8bb480d7 0x3d2086c28313b5)))) (q (q (q (w 0x11bc1188cf9040e 0x4342b3886681eb 0x56c0a687210fce 0xb2c005802b0062) (w 0xac01841298066 0x3bc67080b48257 0x4ac0ad814d0fce 0xcc165800b0252)) (q (w 0x9f42b380ba8253 0x434622877b069a 0x1d8c095807102b6 0xb2c01981290e22) (w 0x2ee005802b0512 0x4a6015814d1a51 0x1dfc2b383e700ed 0x56c086877b0032))) (q (q (w 0xa242f4808d00e2 0x31143b187110016 0x641198c448033 0xac05d81290ece) (w 0x2d9200cc02b0082 0x82a015c031008e 0x23600885650ada 0xae015853d0062)) (q (w 0xac038856d0239 0x80418240bb8aca 0x6405d811d82de 0xb1416c80f48177) (w 0x175c32d828d1062 0x18ac350801b045e 0x4a6414871b1046 0x1a3a095c1131551)))))) (q (q (q (q (q (w 0x7dc299801b080e 0x54c2b38827117e 0x6405d811d0252 0x1c429a87e10016) (w 0x2ee38d88230056 0x20bc411803f01bd 0x20bc035811d0ace 0x1c429a80bb0a7a)) (q (w 0x1f8400580190056 0x6a40368b648057 0xac00c800b1406 0xeb42ae82b8807f) (w 0x5a205dc46f04d6 0x6a453880df83c6 0x1aa094c00b13ee 0x2c09480710ada))) (q (q (w 0xac3f0881d0032 0xae08c803f105e 0x7a4136821b16c9 0xfe0158019046e) (w 0x15b462789370311 0x42400581af0242 0x645b2806b82ba 0x5940de41218056)) (q (w 0x574005846f076a 0x4a42eb801c8253 0xfc01581211052 0xb4c16c808c807f) (w 0xac0ae801901d2 0x80c1b2408d807e 0x24dc0c781cd05a6 0x424046809d08aa)))) (q (q (q (w 0xfc015815d0032 0x27da01fc02b0082 0x23640e800b0542 0x27449b89f902d5) (w 0x20740058109011a 0xac01f804102ba 0x25cc5af402b8032 0x2cc01fc24f19fe)) (q (w 0x2d7a046c2670022 0x12e467f8b5b0f8a 0x5b400c41218226 0xac005808d0242) (w 0x642b680470046 0x1342046c04716a6 0x2fcc51d84770262 0x133414d81b70a2a))) (q (q (w 0x54e0ca820e8253 0x54c0058267007d 0x645228b5b0056 0x11ec092403f96ae) (w 0x4845ab412590be 0x4a42b68125007e 0x2c0158019011a 0xd5421d87f6807f)) (q (w 0x239c216839311d2 0xfac0a5815f15f2 0x197c48182671c36 0x199c4a78665136a) (w 0x239427e408d9246 0x1fb42ab8897113e 0x23411041218016 0x14fc2f4856d0242))))) (q (q (q (q (w 0x8c00889230cc6 0x329c66e41258016 0x2d8467f8e1b0442 0x253c092856d0242) (w 0x8c49186630cce 0x14f4005802b0022 0x1dc4634125807e 0x1fd43978117822e)) (q (w 0xbd41448221011a 0xf4463408d8016 0x54c04680050e5e 0x1c45e7856d05ea) (w 0x14fc01f853d024a 0x1ea002c00b0056 0xeec25b8223043a 0xf4c1e687ad0a62))) (q (q (w 0x153410d856104be 0x11bc04c801f04da 0x2c01182670022 0x540318538803f) (w 0x25443338b81129e 0x561f580111246 0x1c9201ec2dd16bd 0xf439a872d0962)) (q (w 0x8c008800b002a 0x1400f880f003e 0x7c0fd80190056 0x2c0a8802b000a) (w 0x3040864015800a 0xfe39387ed007b 0x1b844a780931766 0x15841a284ab0cce)))) (q (q (q (w 0xc2c140846317e6 0x11bc04c80f505b2 0x474038802b0016 0x1ee00c8005002a) (w 0x26d43f989fb0ff1 0x18ac0a5869b05ba 0x1fc1f5826708d2 0x1ec6c5880f03f6)) (q (w 0x6400a8071023a 0x56002800b0056 0x14005804f02a1 0x1c8401e87e6809f) (w 0x2f3c529803f0296 0x14f40278071023a 0x640058005002a 0x159401840058056))) (q (q (w 0x118c5778144802b 0xb6418584110502 0xf603880f5045a 0x30400d817500a9) (w 0xf4540807f05ba 0x47403882111746 0x159c01580150aca 0x2bfa01ec019000a)) (q (w 0x30405a896d0cbe 0xf439087e701de 0xac00a80710016 0x8b201ec0050ace) (w 0x1a34227880f0822 0xb741be82c70cb2 0x1fb42ab88970182 0x1c401e872710be)))))))) (q (q (q (q (q (q (q (w 0x15942b38ba3002a 0xf6002802b0016 0x1200ac0150009 0xdf403b403f8aca) (w 0x371c6e28d291bf6 0xa242f48567009f 0xfc08e898319a6 0x1401e801500e2)) (q (w 0x110435a40058032 0x1534600854b0452 0x12c22c85810212 0x4541798903136a) (w 0x2afc1dd865f0cca 0xd41368a6f04ce 0xac02684810046 0x2c00285650ada))) (q (q (w 0x6e40db40158032 0x99c636403588de 0xf65ab824f19fe 0xac00a8071006a) (w 0x2c00285650ada 0x338c051874a802b 0x6740c381910bb2 0xac00a803519fe)) (q (w 0xd45af4015800a 0x1c0a00ac005002a 0x2c6b4806301a2 0x218c068886a807f) (w 0xfe0118157007e 0x47c28985d91821 0x2dc05e804500fa 0x93c5b0897304ae)))) (q (q (q (w 0x197c48188db007e 0x14fc01182671246 0xa24136800b0ada 0xac00c804d0aca) (w 0xfe00a853d000a 0x3ec32686150051 0xc0415480850282 0xa24039857b08c6)) (q (w 0x2c49186630c3e 0x7cc1cc852b024e 0x25cc62f81f50c16 0x30408b826713b6) (w 0xa62f4800b0512 0x149c49188dd17fd 0x1c84399872f0e56 0x1594005803d0052))) (q (q (w 0xac2b6803f00e2 0x5400c853d000a 0x1d1c1be80a88053 0x1640c380c10ea2) (w 0x1c84242872a807b 0x1a40b98463007a 0x640cf82010af6 0x2c02c816f0056)) (q (w 0x223c2938078807b 0x2d5c5b085d910ba 0x33fc01fc059033a 0x159429e8005007a) (w 0xa600a80290ada 0x118c5e583e50049 0x2c2938a850c02 0x963fb87170076))))) (q (q (q (q (w 0x1fc401285650fe9 0x5429e80290ada 0x33ea00ac0050056 0xa1c1da4025851a) (w 0x7c0b28071037a 0x334c005815108de 0x22200fc0150056 0x334c0b7806d0402)) (q (w 0x5400f8019000a 0x1bc41f787ac803f 0x150c2b585410a9a 0x11bc11e82770922) (w 0x2c3fa82670076 0x7c3f387f319ea 0x2c00a802b02a2 0x334a00fc019000a))) (q (q (w 0x54002801f0176 0x294c0128dfa800b 0x1c44c1801b8036 0x54015800b0062) (w 0x64100809e803f 0x960b780150056 0x54018401f803e 0x1c402789828053)) (q (w 0x159c00a85e90052 0x334c002801f0512 0xa002c025002a 0x266c001c1cd0406) (w 0x42400580e90302 0x562b681af02ba 0x55449b80030209 0x1ac2b68015013a)))) (q (q (q (w 0x640058109035e 0xe002815d0056 0x4b46c482170275 0x3a40be81cd05a6) (w 0x57400c800b046a 0xc0204015800a 0x25445a44003800a 0xb4c08982d90972)) (q (w 0x2c0748023043e 0x7e00e821302ba 0x253c0708bb31691 0xb6425c83450cce) (w 0x57410f82d30226 0xc00f801d0426 0x9600c802b000a 0x9449b81090081))) (q (q (w 0x64001801f013a 0x474002815d0056 0xacc04e40038032 0x142b28567002a) (w 0x9c42e38272802b 0x73c6c4822b03ca 0x5f40e682d3025a 0x574005823501d2)) (q (w 0x7c5d1809c803f 0xc00a80190aca 0x80c02b4003800a 0x1ac0e980e5039a) (w 0x104112815d0212 0x2e7200ac0050032 0x2c150801f8bb2 0x5ac0d4801e804b)))))) (q (q (q (q (q (w 0x424012809d126e 0x10400e800b02ba 0xc0028019002a 0x20ba002c56f0007) (w 0x1f84415882701fa 0xd4c2c640158e36 0x1cac225842b0106 0x7dc1a581470eee)) (q (w 0x63416282c70c16 0x25f447b861f015e 0x198c46f890312da 0x56c13389230cbe) (w 0x66038853d002a 0xa00fc0050061 0x5c40de40258ae6 0x141598497045a))) (q (q (w 0x358a014c01f004a 0x643bd87f513ca 0x94014853d002a 0x84c00f80710016) (w 0xa00ac00307ae 0x8cc00a80198ad2 0x542b68cd2802b 0x9600a8b64803f)) (q (w 0x33fc133824f0bdd 0x84c014cb5f0016 0x8c001801507ae 0x545da801f004a) (w 0x1d8c21a87768057 0x2d5c13380290e22 0x94015800b02b6 0x5400183d70426)))) (q (q (q (w 0x7e0018569003e 0x7c00a817b19fd 0x5600a8bb5004a 0x1c200fc0050231) (w 0x84c00580310036 0x1400f800307ae 0x84c4c140198032 0xc002801907ae)) (q (w 0x301c0da8a3e800b 0x7c0b78201086e 0xc00a8005023a 0x8040628c068033) (w 0x1408e801f02de 0xe00c8003002a 0x2c70c8005811e 0x3fa00ac005176a))) (q (q (w 0x5600180150ade 0x66001856d01fd 0x9741348acf19c5 0x2474033809a8037) (w 0xb8416d801b0b02 0xb1c05581cb05b2 0x184432d89b50592 0xfac5d986a10d36)) (q (w 0x338c0d3816a8037 0x2d6c00d80b300c6 0x2d4c67f824f0972 0x2c023802316c2) (w 0x6400a8051004e 0xc2b2856f0a7e 0x2d6c060801a803f 0x33fc12784b9061e))))) (q (q (q (q (w 0x23c0388b6116a6 0x14fc2b78565003e 0x5402880270016 0xc07f80190006) (w 0xb8c23a86de8033 0x33fc25c8b5b0a4e 0xc3c0028b6119ae 0x15b400180510aca)) (q (w 0x6600180ff0032 0x1594047812f0831 0x15b40d5800b0ade 0x5e46ef401b8006) (w 0x142b7826d16a6 0x7e00181ab0016 0x11341fd837d16a5 0x1964293868d16ae))) (q (q (w 0xddc62684e708da 0x93c5d58cd70182 0x23c0388b6119fe 0x2c2b6801b003e) (w 0xc0d58051004e 0x5400c80ff0037 0x330c28440198006 0x640028b5e803f)) (q (w 0x2a002c003004e 0x7b400f401984b2 0x16bc5ca401f8886 0x5bc005856f003e) (w 0xc00280510022 0x335c171803e803f 0x23c2b7803b19fe 0x15b40018027000a)))) (q (q (q (w 0xec00d8565003e 0x540018027000a 0xb2001c00301fe 0x370c0054005874e) (w 0x119c2f68914802b 0x25b40218aba8037 0x31c144800b11be 0x9625f8160803f)) (q (w 0xcc1338a4118c5 0x5c255800b002a 0x59c231842f0ade 0x15bc00c80030536) (w 0x9e2b780328033 0x1bc4b68c5f058d 0x33cc16f89230cbe 0xae005856f0053))) (q (q (w 0x90403283530291 0x26d4057802f02be 0x198c33289030242 0x33cc16f89230cbe) (w 0x30c2b7800b04ce 0x15b400c853f0056 0x15bc51e402b804e 0x3b2015c00b0056)) (q (w 0x1dfc49181f70a4e 0x1d9c3b181b30eee 0x2c2b680190056 0x128c00f80da8057) (w 0x226c45a807102c6 0x1fd446385e11116 0xac144877b0046 0xed200cc0190ada))))))) (q (q (q (q (q (q (w 0xbec6d3856d06de 0xe200fc15d0006 0x231c44d83c10476 0xe3c11d402b8006) (w 0x26fc13381050a4e 0x1d9c3b987770efe 0x7c2b6802b0236 0x6410983d7035e)) (q (w 0x159400c80f90016 0x2d4c0dd8de48033 0x12540db800b029a 0x5200fc0190006) (w 0x56063800b0052 0xc00584d51a0d 0x17a015c01916ca 0x103c14c85a100de))) (q (q (w 0x8c01480b31272 0x120c136834709d2 0xc26a856d0016 0x1c42b280148053) (w 0x7c00c856d0052 0x33f40058e190056 0x4e200ac56f0016 0x1934321814103b2)) (q (w 0x16c043800103de 0x25b448e82c700ba 0x26ec125865f1206 0x99401a81b30efe) (w 0x14fc00184d50dd2 0x7dc3b3875d0032 0x1d8c144856d0eee 0x545da800b002a)))) (q (q (q (w 0xc26a8b4e8003 0x2c00082130032 0x38c000c00101f2 0x9c0c18b5b002b) (w 0x5600a8bb50002 0xc06780d90429 0xb4c21181428033 0x3740588019039a)) (q (w 0x66001815d0266 0x2e412d8b4f1b61 0xdc00a816f0016 0x6b46d8401f8002) (w 0x54001800b00de 0x338a013c001006e 0x9c00181310376 0x540988b6502fe))) (q (q (w 0x32a013c001006e 0x7dc1338b77012a 0x15b43bb81b30ef6 0x126400f80270ece) (w 0xdc00c803b002a 0xc00580010022 0x36640d7825e8003 0x334c001809908de)) (q (w 0x14c04540158002 0x8b40b880490912 0x40a00cc003092e 0x6200ac001002a) (w 0x408c40198566 0xc414b800c803f 0x54000801f1b8a 0x45df80011306))))) (q (q (q (q (w 0xc24a8276802b 0x4c40008cd2803f 0x40208015006e 0x294c0c98d288003) (w 0x5600585731b42 0x334a013c0630ac5 0x15b42b38119002a 0x119c0a585d2802b)) (q (w 0x3714529807105be 0x2c6d080311306 0x159c00a856d0232 0x2840858694802b) (w 0x802014c0a70d9a 0x614087402b8332 0x4410081590d9a 0xc00a816f027e))) (q (q (w 0x56200ac56d0002 0x54669402d8402 0x68404040158ada 0x280c5208b94805f) (w 0x12dc002802f0d9e 0x12ac10383090486 0x10bc00b83cb07a2 0x15bc0db829b08c6)) (q (w 0x5400080030016 0x2002c0150032 0xa00bc0030246 0x7542654019832e) (w 0x64017c0f301ce 0xc36681f1002e 0x239408840178002 0x2ecc43140339316)))) (q (q (q (w 0x199c29384b3129e 0xb7c4918af91ab2 0x1fc425980a4806f 0x2e7401b87e70e7a) (w 0x35c401180331ad2 0xf1c36780010006 0x8e00580151406 0x2e7429380370fe1)) (q (w 0x1b3c6b484670bba 0x1c45ca8a03078e 0x5c00580050046 0xac0014033802a) (w 0x5c0198b4c806f 0x5e00080370016 0x149c16f84670bf5 0x82401480b303ee))) (q (q (w 0x19743c486a501be 0x5ac0b4824503b6 0x68436681f10246 0x5400080030016) (w 0x4dc06681d08053 0xce073800302da 0x7e200bc56f002d 0x684366816901e6)) (q (w 0x92a01cc0010006 0x37140a78983051a 0x1b3c08c800d801a 0x2c00280170072) (w 0xe6c66f4005802a 0x35c424483cf08be 0x7c436681a101ae 0x42c01940178006)))))) (q (q (q (q (q (w 0x1b3400b8033805e 0x42b7800303e2 0xe60028b64802f 0x19a41a282d91281) (w 0x13843ea86a10a4a 0x35c425c8b5b0006 0x5c36780010006 0xe40058015000a)) (q (w 0xc0158d58807b 0x2e54012c00b004a 0x2c000803d0042 0x1400b83c70072) (w 0x5400b8b4d002a 0x2d3200bc56f0016 0x8c0108b95004a 0x1400083c71406))) (q (q (w 0x2c00b8029002a 0x1466940178ade 0x9c0fd4005802e 0x1b340c28018802f) (w 0xb40008003000a 0x16000800502de 0x1b3401981230005 0x66000800303e2)) (q (w 0x122010c5650009 0x2c075846f02ca 0x8c00b800a8047 0x5400280210566) (w 0x8401840178032 0x99404880f68047 0x37144c1800d1b42 0x280c00080370042)))) (q (q (q (w 0x6400b802300e2 0x142b4800b002a 0x341328060800b 0x140958158801b) (w 0x542002c0010032 0x2c00f80bb006a 0x1354501800a802b 0x400280030b32)) (q (w 0x120c1fb84ea802f 0x34c01740198006 0x6940568b8502d2 0xc0d280190006) (w 0x37a00cc001000a 0x293a00fc1a51952 0x260c14682df0192 0x1b3c00f840d1b8a))) (q (q (w 0x135400c800b0ace 0x140018599002a 0x123420940218002 0x8e5f085950a86) (w 0x64010800d1405 0x2c26a8599002a 0x360018001000a 0x78409b8113067d)) (q (w 0x91407381d103be 0x2b40068019924e 0xc0008005034a 0x7c0d8819a801b) (w 0x4c426a800d0ada 0x8600080050006 0x2a2012c18b1a99 0x1bec381837d0192))))) (q (q (q (q (w 0x135402c80250e0e 0x8400b82df0006 0x4c40b9803b0016 0x340008005002a) (w 0x400281a50046 0xbc51f40158006 0x4400180ad0d9a 0x3c42ec81008023)) (q (w 0x44001801f03ae 0x4002800d002a 0x342cc8018801b 0xc00280ad034a) (w 0x6c43740058002 0x2d942ec8881111e 0x41c58581af003a 0x1b345c28a7502b2))) (q (q (w 0xbdc0e980070456 0x3cc089812d05b2 0x87c16982fb0846 0x4002815d01aa) (w 0x1604780018006 0x24b40f6813d0409 0x402880030002 0x1428e800a800f)) (q (w 0x25c4ae4007800e 0x9140ef81dd03c2 0x1c0d18177027e 0x60008003000a) (w 0x24000400386c2 0x1e1af8000800b 0x2004c00f0001 0x1d4000400b8026)))) (q (q (w 0x283c047881a801b 0xcbc116828d10aa 0x4d442c87e50a9a 0x1a540e185d9038e) (w 0x441e800d108e 0x2c00480070006 0x6fc00080bf000a 0x2)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h7 h59 h61 h94 h95 h109 h119 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u55 := (R u119 Z2806 119)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576215 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4053,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z948,Z2052,Z3323⟩,⟨⟨Z405,(R Z4124 u109 109),Z405,Z405⟩,Z1226,Z2255,Z3686⟩,⟨Z599,Z1436,(R u34 (R u18 Z2557 18) 34),Z3909⟩,⟨Z786,Z1777,(R (R Z2883 u55 55) u64 64),Z3980⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4069 u109 109),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1009 82),(R Z2112 u109 109),Z3439⟩,⟨⟨Z455,Z4140,Z455,Z455⟩,Z1282,(R u61 Z2284 61),Z3764⟩,⟨Z625,(R u94 Z1529 94),(R u119 Z2633 119),Z3928⟩,⟨Z808,(R u98 Z1838 98),Z2965,(R Z3998 u109 109)⟩⟩,⟨⟨⟨Z194,Z4086,Z194,Z194⟩,(R u18 Z1083 18),(R u98 Z2160 98),Z3517⟩,⟨⟨Z522,Z4160,Z522,Z522⟩,Z1341,Z2367,Z3828⟩,⟨(R Z669 u109 109),Z1606,(R u61 Z2705 61),Z3946⟩,⟨Z824,(R u34 Z1916 34),(R (R Z3094 u59 59) u64 64),Z4019⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4107,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1186,(R (R Z2222 u111 111) u123 123),Z3615⟩,⟨Z551,Z1402,(R (R Z2459 u47 47) u64 64),Z3875⟩,⟨Z751,(R u98 (R u65 Z1695 65) 98),Z2802,Z3963⟩,⟨(R u82 Z903 82),(R u119 Z1990 119),(R u63 (R u61 Z3137 61) 63),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4057,(R u65 Z27 65),(R u65 Z27 65)⟩,Z960,Z2056,Z3328⟩,⟨⟨(R u1 Z421 1),(R Z4128 u109 109),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1230,Z2259,Z3719⟩,⟨Z612,Z1440,(R u98 (R u82 Z2583 82) 98),Z3915⟩,⟨Z790,Z1792,Z2912,Z3984⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4074,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1023,(R u34 Z2122 34),Z3463⟩,⟨⟨Z497,Z4145,Z497,Z497⟩,(R u18 Z1296 18),(R Z2298 u47 47),Z3774⟩,⟨Z633,(R u94 Z1534 94),Z2655,Z3933⟩,⟨Z812,Z1850,Z2995,Z4006⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4093,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u94 (R u82 Z1113 82) 94),(R (R Z2191 u47 47) u59 59),Z3542⟩,⟨⟨Z532,Z4164,Z532,Z532⟩,(R (R Z1367 u31 31) u59 59),Z2371,Z3832⟩,⟨Z701,(R (R Z1631 u31 31) u64 64),(R u119 Z2742 119),Z3950⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1938 98),Z3117,Z4023⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4111,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1192,Z2230,Z3619⟩,⟨Z557,Z1413,(R (R Z2482 u111 111) u128 128),Z3897⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u98 Z1731 98),(R u127 (R u119 Z2840 119) 127),Z3967⟩,⟨(R u82 Z910 82),Z2016,Z3177,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4061,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,Z2064,Z3339⟩,⟨⟨(R u65 Z437 65),(R Z4132 u109 109),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1260,Z2266,Z3733⟩,⟨Z616,Z1447,(R (R Z2615 u55 55) u59 59),Z3919⟩,⟨Z794,(R u34 Z1800 34),Z2946,Z3988⟩⟩,⟨⟨⟨Z175,Z4078,Z175,Z175⟩,Z1057,(R u34 Z2137 34),Z3488⟩,⟨⟨(R Z511 u66 66),Z4152,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u94 (R u82 Z1319 82) 94),Z2332,Z3791⟩,⟨Z647,(R u94 Z1539 94),Z2682,Z3937⟩,⟨Z816,Z1877,Z3004,Z4010⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4098,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u82 Z1121 82),Z2198,Z3561⟩,⟨Z542,(R (R Z1389 u95 95) u123 123),(R Z2377 u109 109),Z3854⟩,⟨(R u94 Z709 94),Z1659,Z2768,Z3955⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1949 98),(R (R Z3122 u123 123) u128 128),Z4027⟩⟩,⟨⟨⟨(R u7 Z322 7),Z4115,(R u7 Z322 7),(R u7 Z322 7)⟩,Z1210,Z2239,Z3639⟩,⟨Z562,Z1425,(R Z2487 u128 128),Z3901⟩,⟨Z778,(R u98 Z1737 98),(R u127 (R u119 Z2847 119) 127),(R Z3971 u109 109)⟩,⟨Z917,Z2031,(R u94 Z3221 94),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4065,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z999 82),Z2089,Z3385⟩,⟨⟨(R u65 Z447 65),Z4136,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1273,Z2271,Z3760⟩,⟨Z620,(R u94 Z1481 94),(R u119 Z2621 119),Z3924⟩,⟨Z804,(R u98 Z1828 98),(R (R Z2960 u123 123) u125 125),Z3994⟩⟩,⟨⟨⟨Z186,Z4082,Z186,Z186⟩,Z1069,(R u98 Z2152 98),Z3498⟩,⟨⟨Z518,Z4156,Z518,Z518⟩,(R u82 Z1328 82),Z2339,Z3816⟩,⟨Z658,(R u94 Z1546 94),Z2693,Z3942⟩,⟨Z820,(R Z1904 u109 109),Z3071,Z4015⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4102,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u119 Z1168 119),(R (R Z2217 u111 111) u123 123),Z3578⟩,⟨Z546,Z1394,Z2435,Z3862⟩,⟨(R u94 Z717 94),(R u34 (R u1 Z1669 1) 34),Z2787,Z3959⟩,⟨(R u18 Z894 18),Z1959,(R u63 (R u61 Z3127 61) 63),Z4031⟩⟩,⟨⟨⟨(R Z401 u71 71),Z4120,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1222,Z2250,Z3670⟩,⟨Z588,Z1429,Z2537,Z3905⟩,⟨Z782,(R u98 (R Z1745 u66 66) 98),(R u119 Z2855 119),Z3976⟩,⟨Z937,Z2044,Z3317,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4054,(R u65 Z24 65),(R u65 Z24 65)⟩,Z951,Z2053,Z3324⟩,⟨⟨(R u1 Z411 1),(R Z4125 u109 109),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1227,Z2256,Z3688⟩,⟨Z604,Z1437,(R u34 (R u18 Z2560 18) 34),Z3912⟩,⟨Z787,Z1780,(R (R Z2884 u55 55) u64 64),Z3981⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4070,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1010 82),(R Z2115 u109 109),Z3452⟩,⟨⟨Z460,Z4142,Z460,Z460⟩,Z1285,(R u61 Z2286 61),Z3765⟩,⟨Z626,(R u94 Z1530 94),(R Z2644 u123 123),Z3929⟩,⟨Z809,(R u98 Z1839 98),Z2990,Z3999⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4090,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u18 Z1089 18),(R u98 Z2161 98),Z3521⟩,⟨⟨Z524,Z4161,Z524,Z524⟩,(R (R Z1363 u31 31) u59 59),Z2368,Z3829⟩,⟨Z671,(R (R (R Z1628 u30 30) u31 31) u64 64),(R u61 Z2708 61),Z3947⟩,⟨Z826,(R u34 Z1922 34),(R (R Z3096 u59 59) u64 64),Z4020⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4108,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1187,Z2223,Z3616⟩,⟨Z554,Z1404,(R (R Z2460 u47 47) u64 64),Z3881⟩,⟨(R (R Z771 u71 71) u95 95),(R u34 Z1723 34),Z2804,Z3964⟩,⟨(R u82 Z906 82),(R (R Z2006 u71 71) u111 111),(R u63 (R u61 Z3138 61) 63),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4058,(R u65 Z28 65),(R u65 Z28 65)⟩,Z961,Z2057,Z3333⟩,⟨⟨(R u1 Z423 1),(R Z4129 u109 109),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1231,Z2261,Z3721⟩,⟨Z613,Z1441,(R u98 (R u82 Z2586 82) 98),Z3916⟩,⟨Z791,Z1795,(R u61 Z2917 61),Z3985⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4075,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1048,(R u34 Z2125 34),Z3464⟩,⟨⟨Z498,Z4146,Z498,Z498⟩,(R u18 Z1297 18),Z2329,Z3784⟩,⟨Z634,(R u94 Z1535 94),Z2664,Z3934⟩,⟨Z813,Z1852,Z2997,Z4007⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4094,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1114 82),(R (R Z2193 u47 47) u59 59),Z3543⟩,⟨⟨Z534,Z4165,Z534,Z534⟩,Z1370,Z2374,Z3842⟩,⟨(R u94 Z703 94),(R u94 Z1643 94),(R Z2751 u125 125),(R Z3951 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1942 98),(R (R Z3118 u123 123) u128 128),(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4112,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1197,Z2231,Z3620⟩,⟨Z558,Z1421,(R (R Z2484 u111 111) u128 128),Z3898⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 Z1732 98),(R u127 (R u119 Z2841 119) 127),Z3968⟩,⟨(R u82 Z912 82),Z2019,(R u61 Z3182 61),(R Z4040 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4062,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z981 18),Z2065,Z3351⟩,⟨⟨(R u65 Z440 65),Z4133,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1262,Z2267,Z3741⟩,⟨Z617,(R u61 Z1465 61),(R (R Z2616 u55 55) u59 59),Z3921⟩,⟨Z795,(R u34 Z1813 34),Z2948,Z3991⟩⟩,⟨⟨⟨Z176,Z4079,Z176,Z176⟩,Z1058,(R u98 Z2145 98),Z3491⟩,⟨⟨Z512,Z4153,Z512,Z512⟩,(R u82 Z1322 82),Z2333,Z3792⟩,⟨Z650,(R u94 Z1540 94),Z2690,Z3938⟩,⟨Z817,Z1888,Z3015,Z4012⟩⟩,⟨⟨⟨Z276,Z4099,Z276,Z276⟩,Z1129,Z2200,Z3572⟩,⟨Z543,(R (R Z1390 u95 95) u123 123),(R Z2378 u109 109),Z3858⟩,⟨(R u94 Z713 94),(R u34 (R u1 Z1663 1) 34),Z2778,Z3956⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1950 98),(R Z3123 u128 128),Z4028⟩⟩,⟨⟨⟨Z353,Z4117,Z353,Z353⟩,Z1213,Z2240,Z3641⟩,⟨Z565,Z1426,Z2488,Z3902⟩,⟨Z779,(R u98 Z1739 98),(R u127 (R u119 Z2849 119) 127),Z3972⟩,⟨Z922,Z2039,(R u94 Z3222 94),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4066,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1000 82),Z2093,Z3395⟩,⟨⟨(R u65 Z449 65),Z4137,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1274,Z2273,Z3761⟩,⟨Z621,(R (R Z1499 u95 95) u125 125),Z2624,Z3925⟩,⟨Z805,(R u98 Z1829 98),(R (R Z2961 u123 123) u125 125),Z3995⟩⟩,⟨⟨⟨Z187,(R Z4083 u109 109),Z187,Z187⟩,Z1070,(R u98 Z2154 98),Z3500⟩,⟨⟨Z519,Z4157,Z519,Z519⟩,(R u82 Z1329 82),Z2342,Z3817⟩,⟨(R Z666 u109 109),(R u94 Z1547 94),Z2696,Z3943⟩,⟨Z821,Z1905,Z3086,Z4016⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4103,(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R Z1176 u71 71) u95 95),(R Z2218 u111 111),Z3579⟩,⟨Z547,Z1397,Z2448,Z3864⟩,⟨Z719,(R u98 (R u65 Z1689 65) 98),Z2788,Z3960⟩,⟨(R u18 (R Z900 u2 2) 18),(R u7 Z1965 7),(R u63 (R u61 Z3128 61) 63),Z4032⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4121,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1223,Z2252,Z3680⟩,⟨Z590,Z1430,Z2538,Z3906⟩,⟨Z783,Z1746,Z2859,Z3977⟩,⟨Z938,Z2045,Z3318,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4055 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,Z2054,Z3325⟩,⟨⟨(R u1 Z414 1),(R Z4126 u109 109),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1228,Z2257,Z3706⟩,⟨Z607,Z1438,(R u34 (R u18 Z2561 18) 34),Z3913⟩,⟨Z788,Z1781,Z2897,Z3982⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4072,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1011 82),Z2117,Z3458⟩,⟨⟨Z471,Z4143,Z471,Z471⟩,Z1286,(R u61 Z2293 61),Z3769⟩,⟨Z627,(R u94 Z1532 94),Z2647,(R Z3930 u109 109)⟩,⟨Z810,(R u98 Z1840 98),Z2992,Z4000⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4091,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u18 Z1095 18),Z2170,Z3524⟩,⟨⟨Z528,Z4162,Z528,Z528⟩,(R (R Z1364 u31 31) u59 59),Z2369,Z3830⟩,⟨(R Z694 u30 30),(R (R (R Z1629 u30 30) u31 31) u64 64),(R u119 Z2727 119),Z3948⟩,⟨Z829,(R u98 Z1932 98),Z3112,Z4021⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4109,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1190,Z2226,Z3617⟩,⟨Z555,Z1406,Z2472,Z3895⟩,⟨(R (R Z772 u71 71) u111 111),(R u34 (R Z1729 u2 2) 34),(R u127 (R u119 Z2834 119) 127),Z3965⟩,⟨(R u82 Z907 82),Z2011,(R u63 (R u61 Z3139 61) 63),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4059,(R u65 Z29 65),(R u65 Z29 65)⟩,Z963,Z2058,Z3335⟩,⟨⟨(R u1 Z426 1),(R Z4130 u109 109),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1235,Z2262,Z3722⟩,⟨Z614,Z1442,(R u98 (R u82 Z2587 82) 98),Z3917⟩,⟨Z792,Z1796,(R u61 Z2919 61),Z3986⟩⟩,⟨⟨⟨Z172,Z4076,Z172,Z172⟩,Z1051,(R u34 Z2128 34),Z3465⟩,⟨⟨(R Z509 u66 66),Z4148,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1303 18),Z2330,Z3787⟩,⟨Z645,(R u94 Z1536 94),Z2678,Z3935⟩,⟨Z814,Z1854,Z2998,Z4008⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4095,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u94 (R u82 Z1119 82) 94),(R (R Z2195 u47 47) u59 59),Z3559⟩,⟨⟨Z539,Z4166,Z539,Z539⟩,Z1375,Z2375,Z3848⟩,⟨(R u94 Z705 94),(R u94 Z1644 94),Z2753,Z3952⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1943 98),(R (R Z3119 u123 123) u128 128),Z4025⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4113,(R u7 Z319 7),(R u7 Z319 7)⟩,Z1200,Z2233,Z3632⟩,⟨Z559,Z1423,(R (R Z2485 u111 111) u128 128),Z3899⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u98 Z1735 98),(R u127 (R u119 Z2843 119) 127),Z3969⟩,⟨(R u82 Z914 82),Z2020,(R u61 Z3183 61),Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4063,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z997 82),Z2068,Z3355⟩,⟨⟨(R u65 Z443 65),Z4134,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1265,Z2268,Z3756⟩,⟨Z618,(R u94 Z1478 94),(R (R Z2619 u55 55) u59 59),Z3922⟩,⟨Z796,(R u98 Z1826 98),Z2958,Z3992⟩⟩,⟨⟨⟨Z184,Z4080,Z184,Z184⟩,Z1063,(R u98 Z2148 98),Z3493⟩,⟨⟨Z513,Z4154,Z513,Z513⟩,(R u82 Z1323 82),Z2336,Z3810⟩,⟨Z652,(R u94 Z1541 94),Z2691,Z3939⟩,⟨Z818,(R Z1900 u109 109),Z3016,Z4013⟩⟩,⟨⟨⟨Z287,Z4100,Z287,Z287⟩,(R u7 Z1135 7),Z2205,Z3575⟩,⟨Z544,(R (R Z1392 u95 95) u123 123),(R Z2379 u109 109),Z3860⟩,⟨Z715,(R u34 (R u1 Z1666 1) 34),Z2781,Z3957⟩,⟨(R u82 (R u65 Z866 65) 82),Z1955,(R u63 (R u61 Z3125 61) 63),Z4029⟩⟩,⟨⟨⟨Z379,Z4118,Z379,Z379⟩,Z1216,Z2242,Z3661⟩,⟨Z569,Z1427,Z2513,Z3903⟩,⟨Z780,(R u98 Z1740 98),(R u127 (R u119 Z2850 119) 127),Z3974⟩,⟨Z934,Z2041,(R u94 Z3223 94),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4067,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1007 82),Z2094,Z3422⟩,⟨⟨(R u65 Z450 65),Z4138,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1277,Z2275,Z3762⟩,⟨Z622,(R u94 Z1527 94),(R u119 Z2627 119),Z3926⟩,⟨Z806,(R u98 Z1836 98),(R Z2963 u125 125),Z3996⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4084 u109 109),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1072,(R u98 Z2157 98),Z3505⟩,⟨⟨Z520,Z4158,Z520,Z520⟩,(R u94 (R u82 Z1331 82) 94),Z2344,Z3823⟩,⟨(R Z667 u109 109),(R u94 Z1551 94),Z2697,Z3944⟩,⟨Z822,(R u34 Z1910 34),(R (R Z3092 u59 59) u64 64),Z4017⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4104 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1182,(R (R Z2219 u111 111) u123 123),Z3613⟩,⟨Z548,Z1400,(R (R Z2456 u47 47) u64 64),Z3866⟩,⟨Z724,(R u98 (R u65 Z1692 65) 98),Z2793,Z3961⟩,⟨(R u82 Z901 82),(R u7 Z1971 7),(R u63 (R u61 Z3135 61) 63),Z4033⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4122,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1224,Z2253,Z3683⟩,⟨Z597,Z1432,Z2539,Z3907⟩,⟨Z784,Z1763,(R (R Z2880 u55 55) u64 64),Z3978⟩,⟨Z940,Z2046,Z3319,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4056,(R u65 Z26 65),(R u65 Z26 65)⟩,Z953,Z2055,Z3327⟩,⟨⟨(R u1 Z420 1),(R Z4127 u109 109),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1229,Z2258,Z3716⟩,⟨Z610,Z1439,(R u98 (R u82 Z2577 82) 98),Z3914⟩,⟨Z789,Z1790,(R Z2911 u128 128),Z3983⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4073,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z1012 82),(R u34 Z2119 34),Z3460⟩,⟨⟨Z486,Z4144,Z486,Z486⟩,(R u18 Z1290 18),(R u61 Z2295 61),Z3773⟩,⟨Z631,(R u94 Z1533 94),Z2652,Z3931⟩,⟨Z811,(R u98 Z1841 98),Z2994,Z4004⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4092,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u94 (R u82 Z1107 82) 94),Z2172,Z3536⟩,⟨⟨Z531,Z4163,Z531,Z531⟩,(R (R Z1366 u31 31) u59 59),Z2370,Z3831⟩,⟨(R u94 Z700 94),(R (R (R Z1630 u30 30) u31 31) u64 64),(R u119 Z2739 119),Z3949⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1936 98),Z3113,Z4022⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4110,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1191,Z2229,Z3618⟩,⟨Z556,Z1411,Z2474,Z3896⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1730 98),(R u127 (R u119 Z2837 119) 127),Z3966⟩,⟨(R u82 Z909 82),Z2014,(R u63 (R u61 Z3140 61) 63),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4060,(R u65 Z30 65),(R u65 Z30 65)⟩,Z966,Z2060,Z3337⟩,⟨⟨(R u65 Z434 65),(R Z4131 u109 109),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1247,Z2265,Z3724⟩,⟨Z615,Z1446,Z2594,Z3918⟩,⟨Z793,Z1799,(R u61 Z2929 61),Z3987⟩⟩,⟨⟨⟨Z174,Z4077,Z174,Z174⟩,Z1052,(R u34 Z2131 34),Z3467⟩,⟨⟨(R Z510 u66 66),Z4150,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1316 82),Z2331,Z3789⟩,⟨Z646,(R u94 Z1538 94),Z2681,Z3936⟩,⟨Z815,Z1866,Z3003,Z4009⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4096,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u94 (R u82 Z1120 82) 94),(R (R Z2196 u47 47) u59 59),Z3560⟩,⟨⟨Z541,Z4167,Z541,Z541⟩,(R Z1388 u95 95),(R Z2376 u109 109),Z3849⟩,⟨(R u94 Z707 94),(R (R Z1657 u95 95) u128 128),Z2755,Z3954⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1948 98),(R (R Z3120 u123 123) u128 128),Z4026⟩⟩,⟨⟨⟨(R u7 Z320 7),(R Z4114 u109 109),(R u7 Z320 7),(R u7 Z320 7)⟩,Z1202,Z2235,Z3635⟩,⟨Z560,Z1424,(R (R Z2486 u111 111) u128 128),Z3900⟩,⟨Z777,(R u98 Z1736 98),(R u127 (R u119 Z2846 119) 127),Z3970⟩,⟨(R u82 (R Z916 u66 66) 82),Z2021,Z3220,Z4043⟩⟩⟩,⟨⟨⟨⟨Z88,Z4064,Z88,Z88⟩,(R u82 Z998 82),Z2076,Z3359⟩,⟨⟨(R u65 Z446 65),Z4135,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1268,Z2269,Z3758⟩,⟨Z619,(R u94 Z1479 94),(R (R Z2620 u55 55) u59 59),Z3923⟩,⟨Z797,(R u98 Z1827 98),(R (R Z2959 u123 123) u125 125),Z3993⟩⟩,⟨⟨⟨Z185,Z4081,Z185,Z185⟩,Z1064,(R u98 Z2151 98),Z3496⟩,⟨⟨Z515,Z4155,Z515,Z515⟩,(R u94 (R u82 Z1325 82) 94),Z2338,Z3813⟩,⟨Z656,(R u94 Z1542 94),Z2692,Z3940⟩,⟨Z819,(R Z1903 u109 109),Z3017,Z4014⟩⟩,⟨⟨⟨Z288,Z4101,Z288,Z288⟩,(R (R Z1151 u31 31) u55 55),Z2211,Z3577⟩,⟨Z545,(R (R Z1393 u95 95) u123 123),(R Z2380 u109 109),Z3861⟩,⟨(R u94 Z716 94),(R u34 (R u1 Z1668 1) 34),Z2782,Z3958⟩,⟨(R u18 Z891 18),Z1958,(R u63 (R u61 Z3126 61) 63),Z4030⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4119,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1217,Z2243,Z3665⟩,⟨Z586,Z1428,Z2525,Z3904⟩,⟨Z781,(R u98 Z1742 98),(R u127 (R u119 Z2852 119) 127),Z3975⟩,⟨Z935,Z2042,(R (R Z3224 u125 125) u128 128),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4068,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1008 82),Z2106,Z3434⟩,⟨⟨(R u65 Z452 65),Z4139,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1280,(R u61 Z2282 61),Z3763⟩,⟨Z624,(R u94 Z1528 94),(R u119 Z2632 119),Z3927⟩,⟨Z807,(R u98 Z1837 98),(R (R Z2964 u123 123) u125 125),(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4085,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1074,(R u98 Z2158 98),Z3506⟩,⟨⟨Z521,Z4159,Z521,Z521⟩,(R u94 (R u82 Z1332 82) 94),Z2345,Z3826⟩,⟨(R Z668 u109 109),(R u94 Z1552 94),Z2700,Z3945⟩,⟨Z823,(R u34 Z1911 34),(R (R Z3093 u59 59) u64 64),Z4018⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4105,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1184,(R (R Z2221 u111 111) u123 123),Z3614⟩,⟨Z550,Z1401,(R (R Z2458 u47 47) u64 64),Z3868⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 (R u65 Z1694 65) 98),Z2794,Z3962⟩,⟨(R u82 Z902 82),(R (R Z1979 u47 47) u55 55),(R u63 (R u61 Z3136 61) 63),Z4034⟩⟩,⟨⟨⟨(R Z404 u71 71),Z4123,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1225,Z2254,Z3684⟩,⟨Z598,Z1433,(R u34 (R u18 Z2551 18) 34),(R Z3908 u109 109)⟩,⟨Z785,Z1765,(R (R Z2881 u55 55) u64 64),Z3979⟩,⟨Z941,Z2051,Z3321,Z4052⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
