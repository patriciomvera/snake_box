import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2533055 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 138548935098396) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 1053944579064430763) (lf 14832738507) (lf 7584194641)) (node (node (lf 10182981059645553156114) (lf 123157785346106) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 92487031319405306755432466) (lf 5973385237) (lf 139104664395965)) (node (node (lf 14698373275) (lf 15436914790) (lf 14698373275) (lf 14698373275)) (lf 106115288703129) (lf 1558295504352788506) (lf 3391803)) (node (lf 106113677893785) (lf 581699) (lf 958565) (lf 3424633))) (node (node (node (lf 1269901) (lf 11677319203) (lf 1269901) (lf 1269901)) (lf 12684992653) (lf 114363102478534) (lf 133605898215603)) (node (node (lf 47832446984199) (lf 128655746220096) (lf 47832446984199) (lf 47832446984199)) (lf 12416622771) (lf 48934106587159) (lf 3318163)) (node (node (lf 121508719730837) (lf 15704391786) (lf 121508719730837) (lf 121508719730837)) (lf 103366643761306) (lf 68725987057749) (lf 3342661)) (node (lf 10773348927599370633250) (lf 118211393167559) (lf 127008761233574) (lf 95667175669776))) (node (node (node (lf 3154370577) (lf 11677491246) (lf 3154370577) (lf 3154370577)) (lf 11812593830) (lf 123709085573325) (lf 136905641320661)) (node (node (lf 101715094462613) (lf 128656685744206) (lf 101715094462613) (lf 101715094462613)) (lf 101717107957927) (lf 66526426882133) (lf 3522845)) (node (lf 1318945) (lf 106115557187741) (lf 139103053717661) (lf 3342681)) (node (lf 126456052383911) (lf 14027399367) (lf 130307900137643) (lf 86871619387416))) (node (node (node (lf 936845490254913676) (lf 113261912113206) (lf 936845490254913676) (lf 936845490254913676)) (lf 97318524526737) (lf 63228026216531) (lf 16712114409)) (node (node (lf 1269787) (lf 14630559834) (lf 1269787) (lf 1269787)) (lf 35737953542169) (lf 136904298930391) (lf 3408169)) (node (lf 53330676293661) (lf 9298023808193998979228) (lf 15101304993) (lf 3342691)) (node (lf 12416524425) (lf 129207314784459) (lf 139104127639757) (lf 86871887822876)))) (node (node (node (node (lf 319495) (lf 105563719991326) (lf 319495) (lf 319495)) (lf 3020251149) (lf 15906611405) (lf 7583965233)) (node (node (lf 116560313385109) (lf 128655343566906) (lf 116560313385109) (lf 116560313385109)) (lf 133603213631667) (lf 14564368595) (lf 2072769)) (node (node (lf 33537319477261) (lf 1876080) (lf 33537319477261) (lf 33537319477261)) (lf 136901614182553) (lf 120960977617098) (lf 3350935)) (node (lf 123708011454621) (lf 630857) (lf 2007269) (lf 3187075))) (node (node (node (lf 1663131) (lf 13825064995) (lf 1663131) (lf 1663131)) (lf 1433647) (lf 1712209) (lf 133605831098546)) (node (node (lf 118209782210711) (lf 138551351017536) (lf 118209782210711) (lf 118209782210711)) (lf 12685090997) (lf 1540279456911376406) (lf 3482023)) (node (node (lf 8117414157133615939732) (lf 16241279088) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026797) (lf 123709890977997) (lf 3342663)) (node (lf 1482925) (lf 117661570236615) (lf 66528037642281) (lf 113259361976336))) (node (node (node (lf 5301854215) (lf 123156980039726) (lf 5301854215) (lf 5301854215)) (lf 35737416622121) (lf 123709085573265) (lf 9298276040563618513108)) (node (node (lf 119307280507017) (lf 138552290541646) (lf 119307280507017) (lf 119307280507017)) (lf 101167352135846) (lf 66526426882121) (lf 3490079)) (node (lf 53328528793629) (lf 139100906021037) (lf 9298154428528259072156) (lf 3490139)) (node (lf 3825541159) (lf 14564335817) (lf 1062978719843958954) (lf 105563317338136))) (node (node (node (lf 1812111379) (lf 12214640694) (lf 1812111379) (lf 1812111379)) (lf 106114751766673) (lf 133605092925651) (lf 1121530463204868280)) (node (node (lf 32437673615379) (lf 14630649946) (lf 32437673615379) (lf 32437673615379)) (lf 66524279021593) (lf 136903762043033) (lf 3211569)) (node (lf 53330676293649) (lf 1441187618913452064) (lf 15101206689) (lf 3457393)) (node (lf 1400875) (lf 14698537163) (lf 1135037413527748780) (lf 102265050841116)))) (node (node (node (node (lf 4765048839) (lf 123155906297886) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 1695823) (lf 64329148555315)) (node (node (lf 30238650343447) (lf 138550948364346) (lf 30238650343447) (lf 30238650343447)) (lf 133053390700723) (lf 14832836821) (lf 138555109933248)) (node (node (lf 86322065875085) (lf 16644874360) (lf 86322065875085) (lf 86322065875085)) (lf 1414163272303001642) (lf 1810525) (lf 3473729)) (node (lf 8265006124671624773776) (lf 1745097) (lf 128108608643271) (lf 3416479))) (node (node (node (lf 10537279629) (lf 15704342563) (lf 10537279629) (lf 10537279629)) (lf 3288719399) (lf 53331750412305) (lf 66528306159669)) (node (node (lf 117659959279767) (lf 15704342595) (lf 117659959279767) (lf 117659959279767)) (lf 16443220149) (lf 119311441649815) (lf 3244303)) (node (node (lf 1302559) (lf 138554706460786) (lf 1302559) (lf 1302559)) (lf 68723570860077) (lf 121510733455517) (lf 3375437)) (node (lf 30239724199943) (lf 5436416071) (lf 1049465172316979368) (lf 15369109520))) (node (node (node (lf 97316510998665) (lf 128654538260526) (lf 97316510998665) (lf 97316510998665)) (lf 35737416605713) (lf 941365585509941392) (lf 2039929)) (node (node (lf 119309428007061) (lf 15369683030) (lf 119309428007061) (lf 119309428007061)) (lf 1515577) (lf 66526963769417) (lf 3227941)) (node (lf 35736342749201) (lf 139101174472877) (lf 53332555800609) (lf 3408225)) (node (lf 89464347826477860678582280) (lf 14564270217) (lf 1941613) (lf 123155503644696))) (node (node (node (lf 3422740499) (lf 12214730806) (lf 3422740499) (lf 3422740499)) (lf 864788446778294416) (lf 133055269994707) (lf 1711436585663037500)) (node (node (lf 10671595675) (lf 15369764960) (lf 10671595675) (lf 10671595675)) (lf 101717107974297) (lf 136903761928345) (lf 3359031)) (node (lf 123705863954589) (lf 106115557105825) (lf 106994141370980030466244642) (lf 3506547)) (node (lf 11745468587) (lf 6241755211) (lf 925743) (lf 119857237147676)))) (node (node (node (node (lf 110511187435657) (lf 10604118046) (lf 110511187435657) (lf 110511187435657)) (lf 11611234445) (lf 647243) (lf 1666395641519685682)) (node (node (lf 47830836371475) (lf 123158187999296) (lf 47830836371475) (lf 47830836371475)) (lf 4094107701) (lf 14832803989) (lf 3227907)) (node (node (lf 103914654638221) (lf 15435956326) (lf 103914654638221) (lf 103914654638221)) (lf 103916399648939) (lf 53332555816989) (lf 3178821)) (node (lf 417827) (lf 125358554317000) (lf 127558852821190) (lf 3383707))) (node (node (node (lf 13758603405) (lf 16912449571) (lf 13758603405) (lf 13758603405)) (lf 97318524510375) (lf 62128917192777) (lf 68727597867061)) (node (node (lf 84628054144109948558278664) (lf 119860592590926) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1396146674501828646) (lf 118761685827734) (lf 3490073)) (node (lf 87971601793174) (lf 68723839311917) (lf 139103322218709) (lf 3408215)) (node (lf 127005875314855) (lf 5973352521) (lf 59930564976683) (lf 133050571571216))) (node (node (node (lf 114910844690577) (lf 138550143057966) (lf 114910844690577) (lf 114910844690577)) (lf 62126769446953) (lf 1728595) (lf 1693419988130267224)) (node (node (lf 7969822190145161576596) (lf 133055269191766) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953558553) (lf 123709622509781) (lf 3162407)) (node (lf 35736342732825) (lf 9298023808194401697964) (lf 1585320401054597152) (lf 3539297)) (node (lf 15637749927) (lf 12175328513094859710530) (lf 68727060930605) (lf 10201464856))) (node (node (node (lf 5570453523) (lf 105565599039546) (lf 5570453523) (lf 5570453523)) (lf 63225878454323) (lf 6241820755) (lf 16980549853)) (node (node (lf 14698127515) (lf 133055940280416) (lf 14698127515) (lf 14698127515)) (lf 136902151184567) (lf 51133398278171) (lf 3522871)) (node (lf 106113677910161) (lf 12953526449) (lf 133056612303075) (lf 3342709)) (node (lf 12550791339) (lf 7315628109) (lf 843855) (lf 128653330300956))))) (node (node (node (node (node (lf 73735) (lf 95668115193886) (lf 73735) (lf 73735)) (lf 1417261) (lf 15906480331) (lf 7584194609)) (node (node (lf 99516339658901) (lf 12483076154) (lf 99516339658901) (lf 99516339658901)) (lf 102816619602099) (lf 7852499029) (lf 1139544861982818492)) (node (node (lf 981886983952629915) (lf 15704342629) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614280857) (lf 121510733439179) (lf 3440955)) (node (lf 123705863938201) (lf 614467) (lf 1876195) (lf 3449251))) (node (node (node (lf 1400973) (lf 12214255651) (lf 1400973) (lf 1400973)) (lf 15906349229) (lf 13960339658) (lf 134156727894226)) (node (node (lf 100615985504407) (lf 12885819456) (lf 100615985504407) (lf 100615985504407)) (lf 12685058227) (lf 1540279456911474758) (lf 3326211)) (node (node (lf 121508719730829) (lf 133056611369066) (lf 121508719730829) (lf 121508719730829)) (lf 102816283967642) (lf 68725987057741) (lf 3162439)) (node (lf 1417385) (lf 127007486189767) (lf 1908841) (lf 100065222246416))) (node (node (node (lf 5301854225) (lf 113261375242286) (lf 5301854225) (lf 5301854225)) (lf 11745444006) (lf 114912858316945) (lf 136905641320629)) (node (node (lf 119307280507029) (lf 13825343566) (lf 119307280507029) (lf 119307280507029)) (lf 101717107957911) (lf 53332287348809) (lf 3359007)) (node (lf 18144022470681) (lf 103916399665309) (lf 139103053652125) (lf 3359067)) (node (lf 126456052433063) (lf 14564270279) (lf 129207851638955) (lf 95667712540696))) (node (node (node (lf 936845490254913672) (lf 117659958689846) (lf 936845490254913672) (lf 936845490254913672)) (lf 106114751783081) (lf 63227757748243) (lf 16712114393)) (node (node (lf 32437673631771) (lf 15369715802) (lf 32437673631771) (lf 32437673631771)) (lf 66524816023605) (lf 123709622509721) (lf 3244331)) (node (lf 35736342700049) (lf 1581121) (lf 15101272273) (lf 3309933)) (node (lf 15637881001) (lf 14698520779) (lf 139104127639725) (lf 10469269532)))) (node (node (node (node (lf 581639) (lf 113260301500446) (lf 581639) (lf 581639)) (lf 7315234859) (lf 14832738445) (lf 62129722695729)) (node (node (lf 116560313417877) (lf 12483166266) (lf 116560313417877) (lf 116560313417877)) (lf 102266796671155) (lf 14832804051) (lf 2040033)) (node (node (lf 51131384569877) (lf 16241279077) (lf 51131384569877) (lf 51131384569877)) (lf 7084382990303170461848) (lf 120960977617050) (lf 3375425)) (node (lf 106113677861009) (lf 696393) (lf 1892455) (lf 3219847))) (node (node (node (lf 1663147) (lf 14362001443) (lf 1663147) (lf 1663147)) (lf 26941189349415) (lf 53331750412365) (lf 2007157)) (node (node (lf 100066162573463) (lf 13825065027) (lf 100066162573463) (lf 100066162573463)) (lf 12416622741) (lf 1540278906820018198) (lf 3514795)) (node (node (lf 8117414157133615939724) (lf 16643981424) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738222026781) (lf 139103322218715) (lf 3424585)) (node (lf 125356406571176) (lf 126457663258823) (lf 136904835915977) (lf 117657408552976))) (node (node (node (lf 5301985311) (lf 11677769774) (lf 5301985311) (lf 5301985311)) (lf 35737416622097) (lf 123709085556881) (lf 9150688575524852891828)) (node (node (lf 119309428007063) (lf 119861129461846) (lf 119309428007063) (lf 119309428007063)) (lf 101167352135830) (lf 66526426882073) (lf 3522847)) (node (lf 18144022437905) (lf 139100906021021) (lf 9298167940976408625308) (lf 3539291)) (node (lf 3825606697) (lf 15638077641) (lf 129758144315562) (lf 113259898847256))) (node (node (node (lf 3422724115) (lf 15369420854) (lf 3422724115) (lf 3422724115)) (lf 106114751733905) (lf 133605361361107) (lf 2072701)) (node (node (lf 50029859659795) (lf 133055537627226) (lf 50029859659795) (lf 50029859659795)) (lf 94298575369917379513745432) (lf 123709622493337) (lf 3277107)) (node (lf 88521357631641) (lf 1441187618913386528) (lf 1013430876934635680) (lf 3359091)) (node (lf 32438747504683) (lf 15772278987) (lf 925803) (lf 105563585773596)))) (node (node (node (node (lf 22541666230281) (lf 15369224222) (lf 22541666230281) (lf 22541666230281)) (lf 7315365933) (lf 5436465223) (lf 64329148424243)) (node (node (lf 47830836387863) (lf 113262583201856) (lf 47830836387863) (lf 47830836387863)) (lf 1482805) (lf 16443449557) (lf 3162371)) (node (node (lf 103914386186389) (lf 16912449637) (lf 103914386186389) (lf 103914386186389)) (lf 1414163272303001626) (lf 53332555817045) (lf 3506497)) (node (lf 8265006124671490523280) (lf 1745101) (lf 128108608643239) (lf 3441021))) (node (node (node (lf 11611021453) (lf 917539) (lf 11611021453) (lf 11611021453)) (lf 401455) (lf 62127843434513) (lf 68727329415253)) (node (node (lf 1253401) (lf 917571) (lf 1253401) (lf 1253401)) (lf 16443154581) (lf 118211661586583) (lf 3178773)) (node (node (lf 1288047087694594070) (lf 138555109113976) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 68723570860061) (lf 139103053766861) (lf 3244369)) (node (lf 88859811084653856798556166) (lf 5973286983) (lf 1117020815994978472) (lf 126453501706256))) (node (node (node (lf 114908697043081) (lf 11677859886) (lf 114908697043081) (lf 114908697043081)) (lf 62126769446957) (lf 1008921229322190992) (lf 66528306077785)) (node (node (lf 119309428007049) (lf 126458199326806) (lf 119309428007049) (lf 119309428007049)) (lf 35737953558581) (lf 53332287234073) (lf 3260709)) (node (lf 53328528793617) (lf 139101174472861) (lf 1585320401323098192) (lf 3440993)) (node (lf 11879653543) (lf 15638012041) (lf 68727060930667) (lf 15369175064))) (node (node (node (lf 5570224147) (lf 133053121708086) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 133055538430163) (lf 1711436585662906428)) (node (node (lf 102815008792731) (lf 126458870415456) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297269) (lf 9150593986187843240136) (lf 3408183)) (node (lf 88521357598865) (lf 12953559217) (lf 133606435250403) (lf 3539315)) (node (lf 129204361732267) (lf 6241787981) (lf 876647) (lf 123155772080156)))) (node (node (node (node (lf 110512261243017) (lf 133051511095326) (lf 110512261243017) (lf 110512261243017)) (lf 15906218155) (lf 647239) (lf 1666395090623021106)) (node (node (lf 47832446984211) (lf 12885729344) (lf 47832446984211) (lf 47832446984211)) (lf 3825639445) (lf 16443416725) (lf 3260675)) (node (node (lf 121506840682637) (lf 133056342933606) (lf 121506840682637) (lf 121506840682637)) (lf 103916399648923) (lf 68725718605909) (lf 3227973)) (node (lf 811043) (lf 1630279) (lf 127558852821158) (lf 83572547584016))) (node (node (node (lf 95118293082253) (lf 100067235512366) (lf 95118293082253) (lf 95118293082253)) (lf 96768768688294) (lf 53331750363153) (lf 112434528969722038816768052)) (node (node (lf 84628054252200188107210772) (lf 123159127523406) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1396146674501828630) (lf 118211594469526) (lf 3522841)) (node (lf 10738720922) (lf 68723839311901) (lf 123709890928797) (lf 3424599)) (node (lf 127005875364007) (lf 7047094345) (lf 7181459531) (lf 136349106503696))) (node (node (node (lf 792721505079361672) (lf 102266795671606) (lf 792721505079361672) (lf 792721505079361672)) (lf 62126769446929) (lf 50033618231379) (lf 1693419988130267192)) (node (node (lf 7969822186296669536392) (lf 136353804124246) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023607) (lf 136903762043093) (lf 3211559)) (node (lf 53328528777241) (lf 9298023808194401697948) (lf 12986944727638820388896) (lf 3162467)) (node (lf 12416589993) (lf 120410416455883) (lf 68726792233005) (lf 133051108442136))) (node (node (node (lf 1220629) (lf 113262180548666) (lf 1220629) (lf 1220629)) (lf 63225878470707) (lf 7852433491) (lf 16980549821)) (node (node (lf 120409073885339) (lf 136354475212896) (lf 120409073885339) (lf 120409073885339)) (lf 101717107875993) (lf 1558296054712647754) (lf 3211577)) (node (lf 123705863954577) (lf 12953526433) (lf 827491) (lf 3252619)) (node (lf 129205167055019) (lf 7315496973) (lf 843823) (lf 10469900316))))) (node (node (node (node (node (lf 2617319431) (lf 100066161770526) (lf 2617319431) (lf 2617319431)) (lf 3288703019) (lf 14832771277) (lf 7584161873)) (node (node (lf 117108525703317) (lf 15369453626) (lf 117108525703317) (lf 117108525703317)) (lf 133602945179827) (lf 6241820693) (lf 2072825)) (node (node (lf 1286173) (lf 15705350250) (lf 1286173) (lf 1286173)) (lf 106115288604825) (lf 121510733439131) (lf 3506491)) (node (lf 106113677893777) (lf 680003) (lf 1908965) (lf 3506553))) (node (node (node (lf 1663117) (lf 12482723875) (lf 1663117) (lf 1663117)) (lf 15906218125) (lf 13960339654) (lf 134156727894194)) (node (node (lf 118208171548823) (lf 133053792796736) (lf 118208171548823) (lf 118208171548823)) (lf 12148170901) (lf 12617969311018801217558) (lf 3350935)) (node (node (lf 6936696433977169445004) (lf 136355146301546) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1548349) (lf 68725987057693) (lf 3211591)) (node (lf 1482921) (lf 127008023060679) (lf 66528037642343) (lf 102264245534736))) (node (node (node (lf 5301985297) (lf 117659421818926) (lf 5301985297) (lf 5301985297)) (lf 1450033) (lf 123709085573321) (lf 139104664576213)) (node (node (lf 119307817394327) (lf 133054732320846) (lf 119307817394327) (lf 119307817394327)) (lf 101717107859607) (lf 66526963769431) (lf 3408159)) (node (lf 18144022470673) (lf 139100906021045) (lf 9298167940976811344076) (lf 3391835)) (node (lf 1384489) (lf 15638012103) (lf 129758144512202) (lf 100065759117336))) (node (node (node (lf 7674638256168252833928) (lf 119858981978166) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524493969) (lf 102158438020455122562727954) (lf 16712114361)) (node (node (lf 50029859676187) (lf 126458467762266) (lf 50029859676187) (lf 50029859676187)) (lf 66524816023593) (lf 136903762043081) (lf 3309867)) (node (lf 53328528744465) (lf 35738222010417) (lf 123709622460577) (lf 3285391)) (node (lf 15637749897) (lf 15772262603) (lf 130307900154029) (lf 95667980976156)))) (node (node (node (node (lf 2617434119) (lf 117658348077086) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 15906480269) (lf 13577312604388730732592)) (node (node (lf 1237015) (lf 133053390143546) (lf 1237015) (lf 1237015)) (lf 133053122248883) (lf 16443416787) (lf 2040001)) (node (node (lf 85837127663781805736280084) (lf 16242221170) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9150449853405433594024) (lf 120960977551514) (lf 3408193)) (node (lf 123705863905425) (lf 11953940565911115726914) (lf 7047274535) (lf 3375485))) (node (node (node (lf 111062084173964) (lf 14630469667) (lf 111062084173964) (lf 111062084173964)) (lf 3288719403) (lf 53331750412361) (lf 68727597867123)) (node (node (lf 117658348617879) (lf 14362001475) (lf 117658348617879) (lf 117658348617879)) (lf 16443187381) (lf 119311441748167) (lf 3547567)) (node (node (lf 8117414155484147122316) (lf 16912449648) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723839311931) (lf 123709890977949) (lf 3162443)) (node (lf 1368103) (lf 126458200129735) (lf 136904835915945) (lf 119856431841296))) (node (node (node (lf 1216014783430656006) (lf 15369355310) (lf 1216014783430656006) (lf 1216014783430656006)) (lf 62126769446959) (lf 123709085524113) (lf 9298262528114529304756)) (node (node (lf 101715094446217) (lf 123159664394326) (lf 101715094446217) (lf 101715094446217)) (lf 101167352037526) (lf 66526963769429) (lf 3178789)) (node (lf 35736342749209) (lf 106115557138589) (lf 1843297) (lf 3318163)) (node (lf 7046897705) (lf 14027399305) (lf 1062978719843958954) (lf 117657945423896))) (node (node (node (lf 5570207763) (lf 126456051843126) (lf 5570207763) (lf 5570207763)) (lf 864788446912544936) (lf 133605361377491) (lf 68727329366109)) (node (node (lf 50031738740763) (lf 136354072559706) (lf 50031738740763) (lf 50031738740763)) (lf 94300641436780481642561560) (lf 136903762026649) (lf 3309875)) (node (lf 88521357631633) (lf 1441187618644951072) (lf 1859683) (lf 3391859)) (node (lf 10994736874783114616866) (lf 15772377291) (lf 925799) (lf 113260167282716)))) (node (node (node (node (lf 40133852274697) (lf 126454441230366) (lf 40133852274697) (lf 40133852274697)) (lf 11879686315) (lf 663631) (lf 1666395641519816786)) (node (node (lf 47832447000599) (lf 117660629778496) (lf 47832447000599) (lf 47832447000599)) (lf 3825639475) (lf 14564368533) (lf 3187075)) (node (node (lf 103914386186381) (lf 16913309820) (lf 103914386186381) (lf 103914386186381)) (lf 1414163272302936090) (lf 53332555817037) (lf 3522881)) (node (lf 319523) (lf 1876173) (lf 128108608413863) (lf 3506557))) (node (node (node (lf 13758505101) (lf 16241279011) (lf 13758505101) (lf 13758505101)) (lf 385067) (lf 62128917192781) (lf 68727329415221)) (node (node (lf 48930482233367) (lf 16241279043) (lf 48930482233367) (lf 48930482233367)) (lf 9002857885867424759956) (lf 118761685926086) (lf 3277077)) (node (lf 88521357615255) (lf 68723839311925) (lf 121510733389981) (lf 3277139)) (node (lf 100617059377319) (lf 7047028807) (lf 1925227) (lf 128652524994576))) (node (node (node (lf 114910844559501) (lf 133052584837166) (lf 114910844559501) (lf 114910844559501)) (lf 62125695672337) (lf 1008921229322158224) (lf 66528306077753)) (node (node (lf 6789122479188201341064) (lf 128657222615126) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136309) (lf 66526963769369) (lf 3309861)) (node (lf 53330676293663) (lf 139100905971869) (lf 1585320401323098144) (lf 3490145)) (node (lf 12416524455) (lf 1663051) (lf 68726792478765) (lf 126454038577176))) (node (node (node (lf 3422773267) (lf 136351656640566) (lf 3422773267) (lf 3422773267)) (lf 32439284441139) (lf 133055538446547) (lf 1711436585126035516)) (node (node (lf 120407194837147) (lf 128657893703776) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719529) (lf 8265118743802991411352) (lf 3424567)) (node (lf 106113677910169) (lf 12953559201) (lf 128658297356515) (lf 3277173)) (node (lf 12550774955) (lf 7315529805) (lf 876623) (lf 15369207836)))) (node (node (node (node (lf 109962438246537) (lf 136350046027806) (lf 109962438246537) (lf 109962438246537)) (lf 12685025453) (lf 114912858300615) (lf 134706483716307)) (node (node (lf 30238650327047) (lf 15369502784) (lf 30238650327047) (lf 30238650327047)) (lf 7852204085) (lf 9003002018649834406036) (lf 3285391)) (node (node (lf 103914386137229) (lf 136354877866086) (lf 103914386137229) (lf 103914386137229)) (lf 103366643826858) (lf 68725718605901) (lf 3260741)) (node (lf 368681) (lf 56629748359175) (lf 1044962122311188646) (lf 85771570872336))) (node (node (node (lf 112710479126669) (lf 102266258800686) (lf 112710479126669) (lf 112710479126669)) (lf 96768768688294) (lf 62128917192721) (lf 112434676543674628493180980)) (node (node (lf 84628054252200188107210760) (lf 13825253454) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1396146674501730326) (lf 1777753) (lf 3391773)) (node (lf 10738720918) (lf 106115557187765) (lf 139103322218701) (lf 3490135)) (node (lf 100067236446375) (lf 5436416009) (lf 7181262891) (lf 138548129792016))) (node (node (node (lf 936836693155217544) (lf 105565330604086) (lf 936836693155217544) (lf 936836693155217544)) (lf 91882494582086001678942224) (lf 63227757764691) (lf 1693419988130136120)) (node (node (lf 7969822190145161576584) (lf 138552827412566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279136297) (lf 119311441764505) (lf 3309863)) (node (lf 35736342732817) (lf 9298023808194401632412) (lf 15101305049) (lf 3260771)) (node (lf 11879653513) (lf 129206509478091) (lf 110016382146554406048989228) (lf 136349643374616))) (node (node (node (lf 15944596496403) (lf 117660227125306) (lf 15944596496403) (lf 15944596496403)) (lf 63225610002451) (lf 6241853525) (lf 16980484317)) (node (node (lf 12550660251) (lf 138553498501216) (lf 12550660251) (lf 12550660251)) (lf 136901614297257) (lf 1558296054712647706) (lf 3277113)) (node (lf 123708011454623) (lf 12953460897) (lf 860261) (lf 3375481)) (node (lf 15772016811) (lf 100344827939109294114947084) (lf 647215) (lf 133051376877596))))) (node (node (node (node (node (lf 188423) (lf 102265185058846) (lf 188423) (lf 188423)) (lf 4094009387) (lf 15906513101) (lf 7584161841)) (node (node (lf 117110136316053) (lf 126456320278586) (lf 117110136316053) (lf 117110136316053)) (lf 133603213615283) (lf 7852433429) (lf 2072801)) (node (node (lf 51129237069845) (lf 917605) (lf 51129237069845) (lf 51129237069845)) (lf 136902151184537) (lf 120410684874907) (lf 3522875)) (node (lf 123705863938193) (lf 811075) (lf 1941733) (lf 3539321))) (node (node (node (lf 1400987) (lf 12885426211) (lf 1400987) (lf 1400987)) (lf 8707709976289488486540) (lf 13893189830) (lf 134156727763122)) (node (node (lf 118209782161559) (lf 136352327729216) (lf 118209782161559) (lf 118209782161559)) (lf 16443154611) (lf 1540279456911474710) (lf 3449251)) (node (node (lf 8117288054694580748428) (lf 138554169589866) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738222026805) (lf 123709890978005) (lf 3293511)) (node (lf 1876137) (lf 127008023109831) (lf 66528037642313) (lf 105562780467216))) (node (node (node (lf 3154370567) (lf 119858445107246) (lf 3154370567) (lf 3154370567)) (lf 35737416622125) (lf 114912858284177) (lf 139104664576181)) (node (node (lf 101715094462601) (lf 136353267253326) (lf 101715094462601) (lf 101715094462601)) (lf 100617327796375) (lf 53332287348761) (lf 3440927)) (node (lf 35736342749213) (lf 103916399599773) (lf 8265136760400524181660) (lf 3440987)) (node (lf 3288670247) (lf 13490512009) (lf 129758144512170) (lf 102264782405656))) (node (node (node (lf 1543675923) (lf 123157516910646) (lf 1543675923) (lf 1543675923)) (lf 106114751783057) (lf 120410953392339) (lf 16712016057)) (node (node (lf 50031738724379) (lf 128657491050586) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023577) (lf 119311441666201) (lf 3326251)) (node (lf 53330676293657) (lf 1441187618913452080) (lf 15101272225) (lf 3375473)) (node (lf 8560118009301034123400) (lf 129207314800843) (lf 1135037413930598572) (lf 100066027552796)))) (node (node (node (node (lf 4764917767) (lf 119857371365406) (lf 4764917767) (lf 4764917767)) (lf 3288702989) (lf 8707854109071898132620) (lf 1990771)) (node (node (lf 17044108140563) (lf 136351925076026) (lf 17044108140563) (lf 17044108140563)) (lf 133053390684339) (lf 14295916693) (lf 1843393)) (node (node (lf 85837127663781805736280076) (lf 16643981413) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1531963) (lf 120410617757850) (lf 3440961)) (node (lf 8265006124671624773784) (lf 1679561) (lf 6913024071) (lf 3391869))) (node (node (node (lf 42333143965709) (lf 15435874339) (lf 42333143965709) (lf 42333143965709)) (lf 3288719399) (lf 62128917192783) (lf 66528306159701)) (node (node (lf 117659959230615) (lf 15435874371) (lf 117659959230615) (lf 117659959230615)) (lf 12685058197) (lf 119311441748119) (lf 3383707)) (node (node (lf 8117414157133615890572) (lf 136355683172466) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570860085) (lf 139103053766869) (lf 3342667)) (node (lf 56628540153895) (lf 1646665) (lf 1117020816129425608) (lf 123154966773776))) (node (node (node (lf 1187857) (lf 126455514972206) (lf 1187857) (lf 1187857)) (lf 62125695688721) (lf 1008921229322191048) (lf 9298276040562678857908)) (node (node (lf 119307280490633) (lf 14362124374) (lf 119307280490633) (lf 119307280490633)) (lf 100617260679318) (lf 53332287332377) (lf 3195173)) (node (lf 53328528793625) (lf 106115557073053) (lf 53332555800657) (lf 3375457)) (node (lf 7046766601) (lf 15638143177) (lf 129207784521898) (lf 119856968712216))) (node (node (node (lf 1812127763) (lf 128655075131446) (lf 1812127763) (lf 1812127763)) (lf 797232803100295312) (lf 119861130461395) (lf 1711436585663037532)) (node (node (lf 50031738707987) (lf 138553095848026) (lf 50031738707987) (lf 50031738707987)) (lf 106115288719541) (lf 123709622395033) (lf 3326259)) (node (lf 106113677910173) (lf 12953559225) (lf 106993846205060452603936802) (lf 3424627)) (node (lf 102816082665643) (lf 1679437) (lf 925775) (lf 117658213859356)))) (node (node (node (node (lf 92919001391241) (lf 128653464518686) (lf 92919001391241) (lf 92919001391241)) (lf 12684992683) (lf 5302214727) (lf 1666395641519816754)) (node (node (lf 30238650327059) (lf 119859653066816) (lf 30238650327059) (lf 30238650327059)) (lf 7852171315) (lf 16443482325) (lf 3195139)) (node (node (lf 121508719730843) (lf 128658296356966) (lf 121508719730843) (lf 121508719730843)) (lf 1414162721943142426) (lf 68725987057755) (lf 3547567)) (node (lf 352291) (lf 1876181) (lf 127008828350631) (lf 3539325))) (node (node (node (lf 11611119757) (lf 16643981347) (lf 11611119757) (lf 11611119757)) (lf 385063) (lf 53331750395921) (lf 68727597867093)) (node (node (lf 48932092846101) (lf 117661569302606) (lf 48932092846101) (lf 48932092846101)) (lf 1499191) (lf 118761685926038) (lf 3375385)) (node (lf 87971601793174) (lf 35738221912093) (lf 139103053766813) (lf 3359063)) (node (lf 127005338443943) (lf 4899528713) (lf 7315742795) (lf 9664593936))) (node (node (node (lf 114910844559497) (lf 136351119769646) (lf 114910844559497) (lf 114910844559497)) (lf 35737416572945) (lf 1008921229187940496) (lf 66528305946681)) (node (node (lf 7969714099905612644488) (lf 14362214486) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558569) (lf 103971162662587912732344344) (lf 3326245)) (node (lf 18143888220177) (lf 139100905906333) (lf 1585320401323032608) (lf 3514795)) (node (lf 11342766217) (lf 58829979639883) (lf 68727060930637) (lf 128653061865496))) (node (node (node (lf 5570256915) (lf 138550679928886) (lf 5570256915) (lf 5570256915)) (lf 63225610018867) (lf 1744981) (lf 16980549869)) (node (node (lf 12550643867) (lf 15033303136) (lf 12550643867) (lf 12550643867)) (lf 106115288719513) (lf 1794139) (lf 3506487)) (node (lf 123705863954585) (lf 106115288670369) (lf 133056343867619) (lf 3309941)) (node (lf 129205167038635) (lf 5436448781) (lf 876591) (lf 126454307012636)))) (node (node (node (node (lf 109962438312073) (lf 138549069316126) (lf 109962438312073) (lf 109962438312073)) (lf 15906250925) (lf 114363102478534) (lf 134706483716275)) (node (node (lf 47832447049751) (lf 126456722931776) (lf 47832447049751) (lf 47832447049751)) (lf 7852236853) (lf 1761367) (lf 3293443)) (node (node (lf 121506572181645) (lf 138553901154406) (lf 121506572181645) (lf 121506572181645)) (lf 103366643826842) (lf 68725718605853) (lf 3293509)) (node (lf 434221) (lf 98531217785703672605851654) (lf 127558852591782) (lf 86871082516496))) (node (node (node (lf 2080514055) (lf 105564793733166) (lf 2080514055) (lf 2080514055)) (lf 11812593834) (lf 101553901283135817486237712) (lf 112434676557187076642734132)) (node (node (lf 84122774184073) (lf 126457662455886) (lf 84122774184073) (lf 84122774184073)) (lf 1396146124410372118) (lf 53332287348821) (lf 3490077)) (node (lf 10671571094) (lf 106115557187757) (lf 123709890863261) (lf 3539287)) (node (lf 126455515512999) (lf 99135754527527676485877768) (lf 130307900334251) (lf 85772107743256))) (node (node (node (lf 936845489248239752) (lf 12214362166) (lf 936845489248239752) (lf 936845489248239752)) (lf 106114751783085) (lf 63228026200147) (lf 1693419987324829752)) (node (node (lf 7969822190145161560200) (lf 123159932829786) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279136281) (lf 123709622509769) (lf 3326247)) (node (lf 53328528777233) (lf 9298010295745849426076) (lf 15101305041) (lf 3309923)) (node (lf 15637815465) (lf 13893214411) (lf 110016824868412175078228012) (lf 138548666662936))) (node (node (node (lf 10182981059645284720658) (lf 119859250413626) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 92484965266054652776169490) (lf 7852466261) (lf 16980484285)) (node (node (lf 14698143899) (lf 15435874405) (lf 14698143899) (lf 14698143899)) (lf 136901614297241) (lf 1558296054712582170) (lf 3359035)) (node (lf 88521223381137) (lf 869298094524989600) (lf 893029) (lf 3408249)) (node (lf 15772115115) (lf 14027432139) (lf 7584194665) (lf 136349911810076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x177a49ac46d0969 0x96c41f45df8afe 0x9343d3424f849e 0x22fa127c24f0f42) (w 0xe6249bc5ed0bde 0x10941ee89398792 0x10a4211493b884e 0x109c1e08422927b)) (q (w 0x24642f8884e927f 0x17b42fd88529283 0x1043d949419282 0x1b0a4a1c815109e) (w 0x251638586c38f32 0x7f44a049478266 0xe641ee85cb074e 0x19dc2c486450742))) (q (q (w 0x4b422181929293 0x2ac04484230276 0x1f524a5c0270046 0x1e64385494d89aa) (w 0x23dc26a87d8929f 0x3b409949519256 0x252e054894a92a7 0x1c524aac4430845)) (q (w 0x255e1b687158d5a 0x253648e894d11e5 0x1c3c4acc7830f01 0x18741f585c492b7) (w 0x12f44a484b512bb 0x3b444049498cee 0x25862b9859892bf 0x12d24b1c3cb0849)))) (q (q (q (w 0x139c1cc493b9276 0x16244ae893a92cb 0x1d4a49dc6450cee 0x259e3c0895d8f06) (w 0x15624b4c65d0ab2 0x17b440a496b82aa 0x16962d2865892db 0x1df24b7c6c30e9d)) (q (w 0x1e643a749718f32 0x25ae4b7896a92e7 0x1d3c37fc7990dfd 0x1eca4bbc31512eb) (w 0x1e7a4bcc919087a 0x1b524bdc819087a 0x25f60d0871f0e9a 0x944193897f871a))) (q (q (w 0xdb41b4843b0a26 0x7140b485590aaa 0x7cc4aa81ab0f6e 0x1a9c38787531282) (w 0x222c16d865d0f02 0x241c49588e910e2 0x16242f688331166 0x26061ee83ef0c56)) (q (w 0x1ecc4bc81690ab1 0x1e04353875312aa 0x247443682db0cba 0xe9c342862b1302) (w 0x19e428486770b96 0x16241d0839907ba 0x19744ad836c9303 0x26040fd89409307))))) (q (q (q (q (w 0xe641ee85cb074e 0x260633b85890742 0x7540d581f3037d 0x4ca4c2c2cf0596) (w 0x20640b380ed12d6 0x25ae47487d91116 0x110c4b585ed1285 0x252c0fe84230852)) (q (w 0x7fc4c2808d014e 0x19ec34486871302 0x142433b85cb074e 0xe841cc83dd0cf2) (w 0x17b447949438b12 0x187c4a1894b91ee 0xe641ee85c50c3a 0x252449d83a70742))) (q (q (w 0x191433b86870b12 0x258c2cc493b8c8e 0x17b446989438746 0xf741cc893b11ae) (w 0x162432286770b8a 0x258e2f688d29293 0x14224b5c9710de1 0x15cc4b1497187ce)) (q (w 0x24ee49d88d71292 0x109a4a4c39b084d 0x7642d949818966 0x166420f83cb130b) (w 0x261e34283a70b42 0x261c4c4c5ed122d 0x24ec490858911aa 0x262e2368508930f)))) (q (q (q (w 0xe8425a83c90849 0x263e1ff8938931b 0x264e25a8991884a 0xe844cac3df0731) (w 0x26661ff8424932f 0x10941e585991311 0x261c4cb89990732 0x235449086450b12)) (q (w 0x264c21349879276 0x261c2ba861d074e 0x19142c4893b11aa 0x110c2238398930f) (w 0x6ac10181a09313 0xb3435081b90daa 0x169c1c6886f0e3e 0x73416882db05c6))) (q (q (w 0x196422d808d122e 0x128c25485a50cba 0x1abc35387370f02 0x5a42ac874f0ea6) (w 0xe641f784430f6a 0x18ac2c484290782 0x131448188b11062 0x239c21384230736)) (q (w 0x191c32286790a12 0x23d434289251242 0x265222dc9870d0e 0x16242f689170746) (w 0x1a8622d89210c8a 0x21ba4c9c0290275 0xb6c428859f0376 0x169432e85f1122e)))))) (q (q (q (q (q (w 0x15643a986a70f02 0x111c1e587b502d2 0xf7c21283990852 0x116c350862b0b12) (w 0x249426289210c8a 0x261c34388f50d0a 0x1abc3a7855888b7 0x108c39b81550852)) (q (w 0xe6c07f84a3102e 0x11bc1f484270a1a 0x23d4262845b08b2 0x19e43438685124a) (w 0x116e4c3849f0c8a 0x19e6213893f0759 0x1a861f585c50ae6 0x24ac3c0c5ed1239))) (q (q (w 0x19dc24f86a0923b 0x1b2e35686ca8d43 0x10924cac1fb0485 0xa2418e49978852) (w 0x26762f687b29337 0x116e22d86a1130d 0x1a8647485190ff5 0x261e1b686090ab1)) (q (w 0x5544cfc09f12a5 0x268e19587fa9343 0x201a4d2c5ed11ed 0x222a4d3c80303f6) (w 0x227a4d4c8870bda 0x26b645189ab8bda 0xe644a1868908b6 0x228433b85c507ba)))) (q (q (q (w 0x1624322868908b6 0x26be4c4841e9287 0x228c4a185731355 0x116e344845b1142) (w 0x250e2f585f31231 0xb224c8c991084d 0x5443d749ab83c6 0x112421249b182aa)) (q (w 0x26d60bd813c9367 0xae24dbc0a9027d 0xcb41b349b985b6 0xab6156864e9377) (w 0x26f631c832f0ce1 0x26fe1e083c90971 0x1c2a4e0c2a10515 0x6ec2cd49c38dfe))) (q (q (w 0x271e18081aa938b 0x27263c787910ea1 0x1e324e5c0a50279 0x1d5c3aa49cd8d5e) (w 0x155c4e8c713139f 0x1a9e35386f493a7 0x1c3237ac96f0aad 0xdac4eac78f0f22)) (q (w 0x27663cc874293af 0x1aac38249db8e9e 0x1c063c8870093bb 0x27743a449df8d8a) (w 0x27864ec878c93bb 0x1b4a4f1c9d306d5 0x1fc0d086b50eca 0x1ad61d3841e80ff))))) (q (q (q (q (w 0x14f629e85390731 0x14324e3c305138d 0x25924f2c53307b6 0x11041cc496589ba) (w 0x27a63cc86f093cf 0x1c2a4f5c95b0cb9 0x27be15e89ed93d2 0x1bda4f8c2730625)) (q (w 0x1b2415e89f38d56 0x27de3c1873a93eb 0x27ee25489f98d8e 0x1b1a4fec7990e6d) (w 0x7c411f49ff8d4e 0x218c16d88da9403 0x6ec1674a03912a 0x14ce2998398940b))) (q (q (w 0x219c43184c510e9 0x28264fe874e940f 0x1b223c7c7910f1d 0x253c39b46ab8d56) (w 0x226416d88fa9417 0x1e2c3674a0d90ce 0x4ea507c1a10df6 0x1a1c43b4a1181fa)) (q (w 0xa0434e86ea9427 0x23440d5469d8da6 0x285638c838c8da7 0x202a48ac9150355) (w 0x224a50bc8190bde 0x286e4518a198bde 0x1a960d086a50dad 0x1b5e1c6829b12f9)))) (q (q (q (w 0x18924bec3e90a19 0x9c18e4a1d8b12 0x27441b54a1f863e 0x288e07e813e9443) (w 0x4f2512c1fb0b95 0x1c043794a278152 0x28ae15f83131453 0x902516c5730b8d)) (q (w 0x1e443a24a2f8376 0x13f4519c7391463 0x28de1d38424946b 0x142251cc3a10849) (w 0x17ac40b4a3b87d2 0x6ec1214a3d9032 0xeb4520c02b147f 0x202a521c4250846))) (q (q (w 0x205a522c8150bf2 0x2002523c80b0bea 0x1fda524c32d0656 0x2232443c8870656) (w 0x2162525c7fd0656 0x22a526c7e50676 0x39446f4a4f854a 0x16243114a518fe6)) (q (w 0x7e411f4a538b06 0x7cc2f285c894ab 0x17b449045c987ba 0xa0c18e4a578be6) (w 0xffc22b4a59867a 0x296e21284270792 0x214a354c6a90ed1 0x21423b4c9210bee))))))) (q (q (q (q (q (q (w 0x1da63b485f10bd6 0x297601485cb0af1 0x297e42284c510ad 0x298642485f711e9) (w 0x1fcc47e851f11bd 0x85c11185ca94c7 0x161c20385e894cb 0xe441c9845694cf)) (q (w 0x1dbe3c1876e94d3 0x1e643b54a6b8e06 0x4e2537c70b14db 0xc32538c0a502d6) (w 0xda2539c1a30352 0xcec53ac67313aa 0x1db43c886f294ef 0x1dae4e6876a94f3))) (q (q (w 0xc7a4e6c9670ab5 0x1dfa53dc2a10552 0x7bc11f477f8f1e 0xda44e1831294fb) (w 0x2a063c4869294ff 0x2a0e0d080010d9a 0x1972542c62f0cb9 0x18b440e4a8789aa)) (q (w 0x1db63c8876c9513 0x22a545c3250ce1 0xf4400e4a8d892a 0x2a26544881e87a3) (w 0x1a4e34a86930001 0x197a34ac62d0c31 0x1f724b5c2bd12d6 0xc52547c2d905b6)))) (q (q (q (w 0xb6c41f4a919386 0xac1914a939076 0x2a5e1ed8426952b 0x2a1a356c6ad0e0d) (w 0x13544e6870785be 0x2a1e046813e939b 0x1e322bbc5830aed 0xfac2134a998dfe)) (q (w 0x9c01485ce9537 0x2a7e1f38426953b 0x2a860d681e90485 0x2022551c1fb047d) (w 0x9c09d4aa585b6 0x14ce2978532954f 0x1043d74aa98a12 0x87411f4aab9022))) (q (q (w 0x8fa557c217155b 0x9ec1894ab183a6 0x2ad6135805a9567 0x2322396c7890e59) (w 0xf9c2874ab78c5a 0x16762d1859c9573 0x92e429824b0f6d 0x92a55dc229049a)) (q (w 0x6b415e424b849e 0x2afe2e98674957b 0x12e2560c2df114d 0x143a561c4df0742) (w 0xe9c2134ac588da 0x2b262948398958f 0x8fa565c3330fd5 0x12441cc4aa7954e))))) (q (q (q (q (w 0x2b3e013823e959b 0x9c2568c5610275 0x137c1cc4ad38352 0x122c1cc4ad589b2) (w 0x2b262938ac895af 0x108a56cc5690275 0x2b765688adb8052 0x2b7e213802915b1)) (q (w 0x279a570c1fd0485 0x7540df49e7888a 0x1abc3c6867495c7 0x454087188d5f) (w 0xd3c0924a81871a 0x3fc09d4ae5806e 0x2ba614482ce95cf 0xc82575c2890645))) (q (q (w 0x160c2ba4aed867e 0x2bbe1e183a88aeb 0x1562578ca210aa9 0xa42134af3887a) (w 0x2bde24b862295eb 0x8fa34ec69d0341 0x8fc1254af984ce 0x25bc2aa4afb848a)) (q (w 0x142a57fc13315fb 0x4ca580c50f0802 0xa243144b038126 0x2c1e2cb8576960b) (w 0x2f2584c7910d89 0x167a009c01305d2 0xc52174c3cb0782 0x138425b4b0b93be)))) (q (q (q (w 0x142c014850889c3 0x2c3e19d8368961b 0x1d0a4f5c9eb06d1 0x7a357c4fb0d5e) (w 0x28242ac4b11878e 0x1d1258ac4a91627 0x16ec2804b099612 0x1e443b887450c2a)) (q (w 0x2c5e36486c50eae 0x13be27784eb0731 0x2c6615382b10639 0x4ca58dc96f0ab1) (w 0x131c4fd4b1d81c6 0x12ea58fcb030126 0x145c27f4b21874e 0x2c9622d86269647))) (q (q (w 0xd82558cab10485 0x1552593c68f0d0e 0x173a4edc4fd13b6 0x18b430a856d004e) (w 0x1a1c345892d1256 0x1da42f883d511ee 0x1e443b887450a02 0x38436486c50eae)) (q (w 0x18543ab87709653 0x1d7c280856f0e92 0x1a7c211874d07aa 0x24ac00084490c5a) (w 0x22cc48387b7125a 0x23dc343868b1066 0x11842f885f70bf6 0x104023809901c2)))))) (q (q (q (q (q (w 0x118459480e10266 0x86c53384229653 0x15b41ea85c50b9e 0x1dc43a286150a02) (w 0x2c5c3ab879110a2 0x1b2607086c90d8a 0xb441b686070cb5 0x1dc430c82730596)) (q (w 0x1e643ab870b0efa 0x7258bc7430e92 0x21406b80d903c2 0x279c2b184490ad2) (w 0x147c211893f0fca 0x2c5c28084fd07aa 0x1f0c046809f1076 0x18b43648b030266))) (q (q (w 0x1a2c429885910ae 0x2ca442688490d0e 0x1cba0f0c0e108c2 0x41ec86a30e12) (w 0xf742f085c48d93 0x2ca60b9813c962f 0x4ea595c2890c49 0x3d409d4b2d81e6)) (q (w 0x2945944b2f82da 0x2cce32085b29663 0xaea4f9c9f30e79 0x25742aa4b3593fe) (w 0x2c6c099473b8e76 0x27ee4fd813292bb 0x7fc5754b1b813e 0x2ce62168558966f)))) (q (q (q (w 0x1f0a390c7210719 0x29c3e14b3b81b2 0x1bc64b986f0967b 0x21224b9c9d50ce9) (w 0x1d5c39e4b3f8d16 0x2d060bb80ae8e7b 0x2d0e09f80c50275 0x1be25a2c1410275)) (q (w 0x4f440146f98e2e 0x2d260c58456968f 0x297a5a5c18d0ad5 0x1e5433a4b4d8d0a) (w 0xc4a3aac7550eae 0x108c4214b4f8666 0x2d4e0bc813c96a3 0x6f25aac5ef10a5))) (q (q (w 0x15cc599859b058e 0x2d5c0d185e896af 0x124c4268393096e 0x15cc31186450c52) (w 0xfac1d44b579282 0x2ccc5acc5cf0b32 0x17a42b981a30436 0x1914426839316ae)) (q (w 0x2cce4a085730c46 0xb221d5c3ab0969 0x7fc1454b57837e 0x16b45adc59b0372) (w 0x173c15381ab0c9e 0x25042b986230c52 0xe6420185e10bca 0x200a599c84d1666))))) (q (q (q (q (w 0x101c2114b5d82aa 0x2d8604f813296bf 0x1c625b1c18d0f85 0x1c661c6875b0f12) (w 0x1dda5b2c3d50d5d 0x18f438f8b678e9a 0x76c1664b69871a 0x2db617a82c896d7)) (q (w 0x59c40189cb0f85 0x166a5b7c14102aa 0x2dce2d68b718372 0x2dd632182850c49) (w 0x210a5bbc0270a19 0x101c35a8b798bde 0x2dee1cc846f0806 0x2df65998941109a))) (q (q (w 0xe7c31d8b670e4d 0x10bc21c829f001e 0x154c33784a3094e 0x1e443a7878d0e72) (w 0x1abc3a187450f32 0x86c2e783d509f6 0x11dc23485e9108a 0x13dc28b8b7d0726)) (q (w 0x183c426884b1082 0x162c59984590ba2 0x194442989410ae6 0x2ddc2e747278cd6) (w 0xe6420184090e8b 0x211c2b98b6788d6 0x21644a0872716ef 0x2cfc4268b330d0a)))) (q (q (q (w 0x1c6e38d838c8e4f 0x213427b8b7b1281 0x4bc3f24b7b9666 0xff42ab81090282) (w 0x1d9438e838d086a 0x19bc14f863b0eea 0x1e64398874f0f1a 0xf5427d86af0e86)) (q (w 0x88c11284c30b9e 0x122c2f488450436 0xe4c23b8469091e 0x212c420851716f6) (w 0x15cc22c85d10c1e 0x1c9c32888531282 0x2134599868510b2 0x2d9c4234109967e))) (q (q (w 0x2ccc426810907fb 0x6f2084c9410ae6 0x16cc0d5859b050a 0x6942b98b5a88ef) (w 0x1c9e5bd88528d5f 0x68c10d85b316b1 0x10a43a785528e63 0x128c39b84230f32)) (q (w 0x1abc0ec85a10736 0x15cc2e7884d08ee 0x2d661d48598967f 0x11645bc83eb167d) (w 0x189452f884510a6 0x1c9c2348731091a 0x25042b981091666 0x5042ac4b3f909a)))))))) (q (q (q (q (q (q (q (w 0x1e6421481270e9e 0x1cdc21180270046 0x7642d0839b0946 0xfac2b985cf0d5e) (w 0x1f945bc857308ee 0x18943988b3f0a32 0x1234245884514be 0x21343938469091e)) (q (w 0x25042b98b3308b2 0x168223bc10910a6 0x2dda357c599130a 0x21344a08b3308ee) (w 0x1cde1d38b7888ef 0x17a23ccc2b1063d 0x1c9c1c987310d0e 0x1abc23b88490e6e))) (q (q (w 0x2504429884d0ae6 0x2ccc42683fd0212 0x108a084c9410ae6 0xf7421143fd87d6) (w 0x16c60ec85b088ef 0xe32393c62b0ce5 0xa9c327471f8e3e 0x20fa398c6230c52)) (q (w 0x5641b447378d12 0x1d5c3a4498585ce 0x2cce080850e8e93 0xaea3a1c94f0e85) (w 0x21424e494f813e 0x171c01585c4893b 0x2d6e051813c967f 0x2cf25b3c0e1027d)))) (q (q (q (w 0x2cf641f8a9305ce 0x25c25bbc95b06d1 0x2de44294b7b8a4e 0x2dfe1d384b496fb) (w 0x15cc2e2802b1459 0x2e0e4a081091703 0x19225c2ca990ce5 0x162432546498b12)) (q (w 0x19362c4864c8c97 0x193a156c5890559 0x16142d7464f8b12 0x16ce2c285b28b5f) (w 0x179a2f4c5870bd1 0xd8c12545e78b0e 0x7b60cb81ec8497 0xf6231ec5810c79))) (q (q (w 0x160431f43d98706 0x18ee2c0863a8c7f 0x9fa140c1990501 0x15fc2ee427f8332) (w 0x11961c284648bbb 0xe7a0d9c1950365 0x66c2b7439f8702 0x66e0cd85708adf)) (q (w 0x1b222b8c36315f5 0x1a7c00046c98706 0x1a8e35180008d3f 0x234bc6970001) (w 0x1a6c00046998d32 0x1a6e36681a08003 0x682366c6cf0341 0x1b540d046cf8da2))))) (q (q (q (q (w 0x74637081d08343 0xefa1c6c71d0719 0x1e4435e43bf8e56 0xefe3c183be8d7b) (w 0x1afa35cc7570d71 0x1c5c35d46bf8eae 0x1b0638b86c08d77 0x1c8a368c7890eb5)) (q (w 0x1e2436c46d58f12 0x1a5e3c586968db3 0x1a62366c78b0d99 0x1dec36746998ef6) (w 0x1b863bd871a8d9f 0x238bc7650eb9 0x1d941c640018eca 0x1a7e3a6869e871b))) (q (q (w 0x1b7a38dc74d0e3d 0x1c2437346df8e12 0x1bbe38486ee8dcf 0x15ba351c7090d45) (w 0xe1c0cd456f870e 0x15be2bd856e8337 0x15e20cdc57b0335 0x9c52e45798b06)) (q (w 0x1c760a78b1e8e13 0x130626484c10e35 0xe6c20f471f8946 0x1cae0738b4e8e47) (w 0x2c0a3a6c2c31381 0x5c43e1880301da 0xda23abc1410306 0xb9c587475b8656)))) (q (q (q (w 0x1d96173836c8ebb 0x1bb23bdc71506d5 0x3cc09446ed8d3e 0x1e260728b608f07) (w 0x18a23c5c48b15ed 0xdaa3c8c625091a 0x1da252ec24f149a 0x278427f4af79706)) (q (w 0xccc28f80e70cea 0x2c7e1cd86ae95f7 0xdaa5a7c0f10275 0x1a8c3b04b8792e6) (w 0x2e2e51b88429713 0x256e1b6895b0cbd 0x167a5c6c4590c4d 0x2e3e1cd85a3035a))) (q (q (w 0x2e4619680fb1079 0x2e4e58783690fca 0x129c07084590a15 0x2e5e05180d8972b) (w 0x129a5ccc9e109f9 0x132c04984fd1466 0x17fc32d4b9b88c2 0xe6c04684aa973b)) (q (w 0x15b440186af0272 0x13f430a80e101ca 0x2de25cfc84d08c2 0x29b45cf884516fe) (w 0x19cc3c689fd13b2 0x1a3c2b0883f149a 0x215c31687e50a22 0x214c42c8af710aa)))))) (q (q (q (q (q (w 0x211c29d848b0922 0x21341cc85390a4e 0x19ca29cc68b1282 0x2de619980e71732) (w 0x27f44ec8a6d173d 0x184c27e4b998f1a 0xdb25cfc6730e56 0xb9c04984a71416)) (q (w 0x20fc3e188030996 0x6240c18171049e 0x1c7a505c141030e 0x15bc357875f0736) (w 0x3945cd471f8ada 0x5ec0c688030f86 0xcec5cc86729737 0x2e6642b862d0a3e))) (q (q (w 0x214c5cc85ed109d 0xe6c2554b99907e 0x1c2c4fe8ba1884e 0x20ec549809f06da) (w 0x2140944ba3907e 0xdac17383250f86 0x17442e24ba586da 0x185433783d50ada)) (q (w 0x2764536878f09f6 0x2e925d3c70b0e1a 0x20f20f0c15103c2 0xdac5d2832d01e6) (w 0xb445cb8a92974b 0x214596883d1376 0x200c5d281630f86 0x216441f854d03c2)))) (q (q (q (w 0x15ac22487a10d0e 0x1c7c4a041e18d1e 0x29b428e86150bda 0x7843858ba713fa) (w 0x11241278b990fca 0x2104425856b16fa 0x214c29c884d0732 0x18b434784610b6a)) (q (w 0x2bdc42a868710b2 0x93c1b541e190ae 0x293428f8b9b174e 0x7840a08a0b0fca) (w 0x1a1c41f88590c5a 0x215442b84610d1e 0x19ca0f0c85315ee 0x18b428f833b13ae))) (q (q (w 0x17a24ebc15d0e3f 0x2e662e78b978436 0x10742bb8b9b8b8a 0x2cea5d2c4b516fe) (w 0x20fc1688b3d05ce 0x20f43c188029677 0xd9c4dd8151064a 0xe9c357478386da)) (q (w 0x29b430a89410ada 0x123c59d87830e16 0x275c3f28ba508b2 0x2df422487a1049e) (w 0x14e442683990ad6 0x20fc0f0884510a6 0x1a1c42c862d0d1e 0x1e0e42b8af710aa))))) (q (q (q (q (w 0x63438a875d0f85 0x1c7c339824f0f2e 0x18b441f851f0676 0x28dc4a0471f8282) (w 0x21143c1856916fa 0x129a0f0c76903c2 0x58c1b6475d812a 0x1c5422487a1049e)) (q (w 0x19742f787871086 0x1e0e41f82e70c5a 0x129c0468093168d 0x18b432e877d13fa) (w 0x1a1c41f885905ce 0x1f0c25e88570d1e 0x1364422846109d6 0x2154426839903c2))) (q (q (w 0x7860f0856715ee 0x13ae2ee871b0ec5 0x18522b3cb890add 0xf9c286458f8b1e) (w 0x25264a484a28bbb 0xb224ebc9710ed1 0x75c0808b3b851e 0x2cf606f801d034a)) (q (w 0x185400380710acd 0x1b0c53681330c32 0x2cf4168836d0e16 0x215441088411746) (w 0x1c62f580e1107e 0x3fc40181510bda 0x2164316883f0a0e 0x1e8457b88550d0e)))) (q (q (q (w 0x14e42b58449049e 0xe6424784590d1e 0x2cf626587c3109a 0x1f0a5a3c3e70ed1) (w 0x1e0c0a8858b00e2 0x3fc59e88031282 0x11642478b470a1a 0x11243d0824f13ae)) (q (w 0x214c426839916fa 0x2164316868f107e 0x215c57b88550d0e 0x78442385390ad6) (w 0x1e0e2338b0c80e3 0x1432283c5070845 0x2cf64eb8507168e 0x1c42b48b551086))) (q (q (w 0x21341cc8783108a 0x1c60f088470a72 0x2df25a3c14b1605 0x211c038848913ae) (w 0x14e4426839903c2 0x7860bb89ca80e3 0x25fa29cc51f16f1 0x1caa4ebc5d90bae)) (q (w 0x3842864b798d5a 0x2e261f38b9a96fb 0x2e6e28f80e7173d 0x13f2038c68b00e1) (w 0x1f0a5cfc0e50a3e 0x60c41f824f0eca 0x1d960c381410312 0x1c6a5d1c76f0e8d))))))) (q (q (q (q (q (q (w 0x2bc228dc75f0a36 0xb2c5494ba582c2 0xe625d3c2d104e6 0x186a2a1c5410a86) (w 0x13ea5d4c5c50ada 0x11a424e4bab88b2 0x59c1b44bad8c8a 0x2ec623984b4975f)) (q (w 0x1cc25d9c3a50b31 0x15cc2e24bb58ae6 0x2ee61d284b8976f 0x2eee32284690c45) (w 0x2ef614286470c49 0x3e45dfc3ed0a19 0x2f0e0b087369783 0x15525e2c34d0355))) (q (q (w 0x15525e3c6731392 0x2e0a5e4c36913a2 0x2f2e4268bb50722 0x6ca5e6c101177d) (w 0xe3c2f44bcf8dba 0x2edc2e781090436 0xf142cd4bd18ae6 0xcac5d24bd38b42)) (q (w 0x2f56158864e974b 0x2f5e19082a30519 0x1bd40994bd98646 0x20ec16f82ba8deb) (w 0x18925edc2730512 0xc825eec647050e 0x2f860ff8bdf81ee 0x26ea5f1c0e113e1)))) (q (q (q (w 0x196a5f2c25905ca 0xf545d54be78c16 0x20fa5d5cbd11796 0x29344c24a5d94ba) (w 0xc9433949858fca 0x20fc0ae8a5c9797 0x2d8a52ec7a10fca 0x1d9441f8a5d130a)) (q (w 0x2f442818bb4930b 0x7dc1904a5d909a 0x15b430a4b63867e 0xe441d28bb097d3) (w 0x2fb61448a1e97d7 0x37a5f7c2890591 0x14c41cc408b8116 0x10245cb45358a6a))) (q (q (w 0x7b25cbc5c50b9e 0x4ea367c6cf0dc6 0x1d542ab46e382da 0x2fc629283330eab) (w 0x166a371c6e30fc9 0xa841474bf3837a 0x29325fac2cf059a 0x263a5c8c36b1722)) (q (w 0x136c1cc498f8912 0x16ac2cc4bf789ca 0x2ece2d58bb297f3 0x2fee27884ed0731) (w 0x24e624884051271 0xda25fec4710a11 0xcb41b54bff865a 0x300e146831c9803))))) (q (q (q (q (w 0x301641f824f1801 0x372158c2b10c99 0xe4c0384c07802e 0x7dc18e4c098722) (w 0x2440994c0b8512 0x10242018508981b 0x30462028398981f 0x304e32182870c4d)) (q (w 0x16a38cc7190335 0x11bc3114c158076 0x30662b98bb2982f 0x306e0cd86d10d35) (w 0x2e6a391c3d50e45 0x1b8c4014b9b8666 0x1b8e07080ed01ce 0x2764251872309f5))) (q (q (w 0xe4c5fe472393fa 0x108a60ecb89172e 0x12245fe4c1f87ce 0xe62610c93912e2) (w 0x1f0c27884ed08ee 0x13c61d3859888ef 0x20f2611c3db17f9 0x101c60285cb03fe)) (q (w 0xf7438a841f0886 0x25043b48759074e 0x21345fb8b6f0aaa 0x214c25e8b551086) (w 0x59c23b4b6f907e 0x2134391874f0aaa 0xe241cf4477897a 0x1bc35186c90e52)))) (q (q (q (w 0x13ec27e806f801e 0x27641c4c4a70946 0x10a42a9874f13fa 0x17ac2f6876908ee) (w 0x21045b7884508c2 0x12f45aa88431042 0x11de42a883f10a6 0x2fdc1ed8ac71281)) (q (w 0x1ca65aa8843109a 0x1da41f38c210845 0x216423b88470e52 0x210c42686850d1a) (w 0x2a6a23bc84916aa 0x1cb41ec4729874e 0x15dc2e2472d942a 0x186c14b863e96df))) (q (q (w 0x1dd43af856f0c2a 0x129a602c38d0e36 0x1d72037c4a300de 0x1644213475d898e) (w 0x308e1c98c229843 0x210c4a087290ed1 0xfac5a84c2596aa 0x19a25a8cb551086)) (q (w 0x30a61b68c2785a2 0x200a5a8cb510ed1 0x5543f28c2b969e 0x2ea2616c14102c2) (w 0xc7c0fb82730bd2 0xc94196883d0642 0x1cb41f785d70cea 0x38403784c3097e)))))) (q (q (q (q (q (w 0x29b43c784fb09fa 0x1d3c3a889fd13b2 0x21044258c2d0aae 0x118442c88531042) (w 0x210c1f585b50b16 0x2d545a887690852 0x2504342868d107e 0x21244238c25108a)) (q (w 0xf9c563406f90aa 0x210c4a0876916a3 0xf9c60e4ba996aa 0x2d5460f8842983b) (w 0x2e465c88858984b 0x2e4430183650ce9 0x30a25c8c8591726 0x18ac22385ab049e))) (q (q (w 0x122c20286150732 0x2e44287850d08b2 0x1d4438a8a6d0f1e 0x10a42ab87590e9e) (w 0x15b42bb8c2d184a 0x2ea43b483e7183a 0x1a34429883f00de 0x2d54421884d0d0a)) (q (w 0x1be23b88551092 0x2e2a127c5350a19 0x3c1cf447796aa 0x19ba007c4a70946) (w 0x2e2e31686590bfe 0x2ec21c4c4610711 0x2dba5c8c3910742 0x2e2a5b7c3d50b16)))) (q (q (q (w 0x1d443a9878f12b2 0x11644a44b938aa6 0x181c1b6494992e2 0x1ca44214ba98cbe) (w 0x30a64a08c2596aa 0x21643448c2d107d 0x1e342aa88531716 0x1184391874f0efa)) (q (w 0x1432616cb551086 0x141e1f389710a0e 0x211a4e4c9c90ce5 0x210c42a8c2d183e) (w 0x2522616c84516aa 0x24fc299494987ce 0x21345c988591292 0x27641c4884707ce))) (q (q (w 0x10a42a9874f13fa 0x210441085b50b16 0x30b44298b551086 0x297c4a0884510aa) (w 0x1bc42b88491852 0x2086316867280df 0x1552614c3cb0d5d 0x1bc3b4496792ce)) (q (w 0x94c12c86a480df 0x30be1f3893c985b 0x1814337877f0cb1 0x2e4e3168b930c02) (w 0x1c8a618c6130575 0x2dbc27d472388c2 0x27f42da84610712 0xe8c4b04b6f93b2))))) (q (q (q (q (w 0x210c4a08b830b56 0x20fa619c06f16aa 0x10a41fe4b5d96ba 0x18ea61bc553186b) (w 0x2ca231dc71b0eee 0x30cc3b44b298146 0xf745db4c3390ae 0x30645dd81090732)) (q (w 0x2b3261cc573109a 0x30a423b4c3b8802 0xe9c426857312c2 0x1da45aa884308ef) (w 0x1bc61986511853 0x210c1f58bd0987b 0x2504037876916aa 0xe4458f84a297a3))) (q (q (w 0x116c3118c1708b2 0x210c426874f13fa 0x13dc328884516aa 0x210c61b85730b6a) (w 0x107a58fc76916aa 0x2e0c1d189610796 0x211c5c1c76907ce 0x2d544218c3d163e)) (q (w 0x1bc5e88c331092 0x11fc31d4b1f9282 0xa7e33a866f053e 0x25043288c2914bd) (w 0x30cc424806f163e 0x18ee1ee895480df 0x107a4aac62b1795 0x255c3ac4b1f87ba)))) (q (q (q (w 0x2f2e2f9885092af 0xa2a5e8c993084d 0x2b6c09d4c298546 0x2b5e2008ad69867) (w 0x1d3c4fe89d90711 0x255431343898aaa 0x2eac4a04955863e 0x180433a4bab93b2)) (q (w 0x15545b7874e986f 0x30f6139861a96df 0x20f261fc2730c49 0x2f6e0498bdb12a6) (w 0x265a620c4c50ab1 0x3e42864c438736 0x2d54421876907ce 0x1f9428b88470a22))) (q (q (w 0x2164424806f0a4a 0x1d3c4fe8948988b 0x141c21488490ab2 0x2d54421806f0a22) (w 0x11ca5e5cbcb1293 0x30944224c478912 0x1aba612c9410ed2 0x1e82624c599079e)) (q (w 0xb6c03a827f0dc6 0x140430d8af305c6 0x28c43b68753130e 0x1cfc39c89f70e2a) (w 0x1b4436a856f001e 0x212c3908a150dde 0x1b8e2308b551082 0x186c32f808d174d))))))))) (q (q (q (q (q (q (q (q (w 0x27f45368959094e 0x15642b6874f0ea6 0xebc21c85a70d5e 0x2134344883f0dc6) (w 0x162c2da85130a2a 0x1a1442b83d510a6 0x11845aa8843083e 0x311442a8847184a)) (q (w 0x3112377c84900de 0x1b5400749878d0a 0x30f4165400f942a 0x1a243578a930ada) (w 0xebc2d3865f05a2 0x2344c38857001e 0x27f45368959094e 0x10a42ac874f0ea6))) (q (q (w 0x2104425884d0dde 0x1bc2898515188a 0x215461284611092 0x214c2c58b55108e) (w 0x1a24371883e801f 0x10e4602842307aa 0x1db43a985590852 0xe6c251873913ee)) (q (w 0x19ac420884b001e 0x212403785130a2a 0x211c42a8c2508c2 0x31145aa88430b6a) (w 0x1dc2007c8530b16 0x3c4a046d58e7a 0x261c52f400f8ed2 0x2124612849f001e)))) (q (q (q (w 0x2d545a88842801f 0x1e0c54b83988dc7 0x15e42788a370796 0x144442683a70dc6) (w 0x2d54421800f00de 0x21245a689488dc7 0x1b8c4228c45001e 0x1b8e1d18bf8801f)) (q (w 0x3e4a0800f0ed1 0x11da377c4070731 0x2d5442187691872 0x2eda23bcc45001e) (w 0x305c1c8810907d6 0x1da42da857308b6 0x3c5aa884308ee 0x28ea084c941188a))) (q (q (w 0x3c037851108da 0x11de5aa88430212 0x210c0848b83001d 0x2f2c084400f96aa) (w 0x11dc422800f109e 0x21246228477169a 0x42651b8844801f 0x30aa23bc461094d)) (q (w 0x504344883f02aa 0x1bc42385190fca 0x1be424800f188a 0x1cde3d081690e6d) (w 0x2d723c1c4610945 0x2f0c3f28689165e 0x21240078c4500de 0x311400788490e6e))))) (q (q (q (q (w 0x1be1ee8768801f 0x26cc21183c300e2 0x2d544218c0913ce 0x27aa39bc00f109a) (w 0x1cdc2b548498c5a 0x61c4268c0913ce 0x1cde0078b551086 0x210c4d983a31281)) (q (w 0x14fc038800f16aa 0x12aa39bc00f0e6e 0x1ad2427c4fb1466 0x30244f38ad500de) (w 0x3c4268b551086 0x107c1ee857880df 0x146a4a4c38f0d5e 0x19645c5856f0b4e))) (q (q (w 0x1e3c3be86150bd6 0x1e0c39c89fd0eda 0x183c1f789490736 0x146e230858b0c5a) (w 0x1f0c0b182e71305 0x1bc422851b09de 0x210442584bd1282 0x2d544218c0913ce)) (q (w 0x214c347883f109a 0x3c34588570c5a 0x30244f384248a37 0x21345aa8843001e) (w 0x1c4425c9410746 0x279c28d856b0a7e 0x21345aa88431812 0x1a3c41f824b0f42)))) (q (q (q (w 0x2bda125c847001e 0x210c12588551096 0x92e42c873716aa 0x19744a084cb0211) (w 0x210c60489e70c5a 0x215c173884d16aa 0x3c347883f0d16 0x38427c89548213)) (q (w 0x2d1c5ed8459107a 0x28e44228a0b0eae 0x2564084885515ee 0x1c3c36189e90f1e) (w 0x200c3e1870b0e1a 0x5040b881830eca 0x30244f388470496 0x21644268b551086))) (q (q (w 0x215c42987370f42 0x2cf2084c00f0d16 0x30244f381090a5a 0x21345aa8843001e) (w 0x92e4ee83148213 0x12f403787231089 0x2d544218c0913ce 0x1be0078941109a)) (q (w 0x10042308be9172d 0x15ac51b8549108a 0x1e34536894100de 0x147c38f86730ed2) (w 0x210c60489e7108e 0x214c3f2884d16aa 0x424347883f149a 0x3c34588570c5a)))))) (q (q (q (q (q (w 0xe8c2bb406f90b2 0x14a420f8b9700e2 0x1bc3b4850707ce 0x3c60489e70c1e) (w 0x1be4268b551086 0x1da2038ca5d1281 0xf3c1e1894112c2 0x146e037885515ee)) (q (w 0x19d42e98bab10a1 0x2614385870d0f1e 0x211c2a4851f0ad6 0x2d544218c0913ce) (w 0xe3c3f28859109a 0x214c037885515ee 0x20fc526868b10ae 0x146c084800f0d1e))) (q (q (w 0x279c03885068213 0x424345884d1812 0x210c0378855001e 0x12d2037c76916aa) (w 0x9cc16440718742 0x3c343806e8213 0x1be37c82bc801f 0x141e292815f178d)) (q (w 0x146e31c863713ad 0x1aba294c0e709f9 0x6a42f4471f8ae6 0x155a33bc6770c9e) (w 0x17bc4384723986e 0x21c23abc8610e6f 0x8fc41d4765885e 0x1d5a3d0c245049a)))) (q (q (q (w 0x129c43184b3084e 0x14442aa874f13fa 0x234287850d08b2 0x21bc2fa8860907b) (w 0x4fa421c3ed07d2 0x20f642180ff107a 0x21bc421c5eb10e1 0x2184425c3eb108f)) (q (w 0x7f42e5484d8e6e 0x21b42f6887090a3 0x2c5443183a710af 0x108c21384290736) (w 0x218409f808d109a 0x914578484d8e6e 0x216c11f85190656 0x3c407e80270fce))) (q (q (w 0x20f641e8865109a 0x20ec426c5f110e1 0xc8241ec83d1077 0x1b403f485983f2) (w 0x83c05b84810536 0x43c08684fd0396 0x1b044ec836906d6 0xcac3ac874f0e2a)) (q (w 0x2b6c3b2886080db 0x20f403685570852 0x1f9c42d88650a32 0x38407880fd01fe) (w 0x1b5a03fc8691046 0x72c10783f70902 0x201205bc10f021a 0x5840aa87e7169e))))) (q (q (q (q (w 0x172c437420f8282 0x2bc214dc5d10ba6 0x21d2240c33b0a4a 0x2943e246d785ce) (w 0x25260fd83228ecb 0x255628b89d31801 0x3d63f380f510c9 0x260e199829b0ce9)) (q (w 0x2e9442e8af91075 0x281c26a8764930b 0x1fa3b2c54d10ea 0x1a344c3c85d041e) (w 0x1f9c28c89850eca 0x216c07f886501e2 0x173a4c2c0fd004e 0x21cc4368a0b8ae6))) (q (q (w 0x16f423085ed10de 0x2944318afb09fa 0x300418a81590f8a 0x1e3438a86ad13b2) (w 0x147c14d86750f2e 0x217443b8a4910e2 0x2614433868f0d0e 0x3fc42d87e710ca)) (q (w 0x3f407880270052 0x17bc43045bd81c2 0x16f62de87a2930b 0x219a51dc2670481) (w 0x293628c851f1426 0x217443880270f41 0x1a3442e47a18d1e 0x155c2a9820f0eca)))) (q (q (q (w 0x29760108060841f 0x297e28c8b4f0fcd 0x21c2549c3330ce9 0x261c34488771306) (w 0x3f4013802910b6 0x1d443c78b4f0fce 0x91452e8429041e 0x4d43d0886714be)) (q (w 0x83c07f8864841f 0x8fa107c7a30b7a 0x21722dec31503d2 0x26d4433817900fe) (w 0x83c09e81410f46 0x149428b80f4841f 0x169c2d489d681eb 0x2ed45b788728f43))) (q (q (w 0x115c2038863140e 0x108c49f8ac714d2 0x17bc2f6886110da 0x217c43585eb10de) (w 0x1a342a6804f1046 0x13f422c84ff07aa 0x276407080ff10ca 0x21c421e85570e9e)) (q (w 0x1a2443b80f5041e 0x3002027c07f10ba 0x216c14d807f92e6 0x96c07e80270052) (w 0x2194526820f10e2 0x1a3c42e833b01fe 0x13c433868710ee 0x219a027c0f10fce))))))) (q (q (q (q (q (q (w 0x57c42e80f58d1e 0x13c07887e702ba 0xe74436404f841e 0xe6c03e871f0d3e) (w 0xebc00a83bf0172 0x21cc3d0886f0342 0x18e42e985d90a36 0x141c33a86370c5a)) (q (w 0x21a4411885f10d6 0x4c3a8878f0ea6 0x10f42ad87590d76 0x5bc3f3852510e2) (w 0x5d43e2868910ee 0x21d40bc87a3011a 0x4fc34788670eca 0x13c09d81410d1a))) (q (q (w 0x7fc2f5886e8027 0xccc00940158642 0x21c41ba801510b6 0x1a2443b816f0fce) (w 0xc8a009c04f0276 0xff44c2407d83fe 0x21c42b485eb10de 0x21ba05cc04f0276)) (q (w 0x20f2107c84307fa 0x2174027813b0282 0xa6e05c88670026 0x1f9c12d852513c5) (w 0x5040b9816b0f46 0xb844eb8674873b 0x1e3c1b4836b0396 0x155c3ac87510e2a)))) (q (q (q (w 0x504434882310be 0x2e4433839d0f8a 0x13c09d801310ba 0x145c4be8864875f) (w 0x2e4433804f0a22 0x134c26783ae877f 0x21c409d839d0f8a 0x217402780b910ce)) (q (w 0x5442d439d8026 0xefc1ce8325065a 0x2174027829b10e2 0x5610784290026) (w 0x21dc34287651079 0x4ec0a0813f002a 0x219c009885d009e 0x972009c7570172))) (q (q (w 0x5636686e90086 0x13e26a82e71791 0x19ca05cc0e90d45 0x92434d420f853a) (w 0x2a44600425d848e 0x3ac34f429b865a 0x14fc29d8398873b 0xc9c1708368875f)) (q (w 0x91c12481a085c3 0x9261518322848f 0x14644ed43bf8642 0x124c2448622899f) (w 0x156e0fd83208a37 0x218228dc5730a35 0x18de42387371536 0x90a374c48908dd))))) (q (q (q (q (w 0x7f42e786370b2e 0x17b42f5886d10de 0x704121463790e2 0x20f60fe87659562) (w 0x201231bc84b0c6d 0x18dc41d48438026 0x20ee3078b068c6f 0x2722425c5171725)) (q (w 0x6dc2cd485f8c5a 0x18de31b875690d3 0x21ae2808a330945 0x4fa436c2870639) (w 0x77458849838052 0x2e624c2c05d00c2 0x18924c3cbb70ae6 0x19ba4e4c2870c86))) (q (q (w 0x6dc11e4a4d8ca6 0x297e1d1839894bb 0x142a54bc15f0fc1 0x12b44c84af78a66) (w 0x168c0d6896a895b 0xdaa4b5c5990b42 0xa8c1b04a919522 0x27bc1b64361843a)) (q (w 0x14342458c1093df 0x109c21183c10a1e 0x188c153828a965f 0x9c1214b3d8c52) (w 0x10944c784b8969b 0x2d461be823e931f 0x18a25aac3a714b5 0xa9c3144b5d88da)))) (q (q (q (w 0x18a25b7c46d0c46 0x2dbe2368b6f0516 0x8fa5c1c1f917b1 0x2e661b68b8b848a) (w 0x2cba5d2c1bb0599 0xac3b24ba787d2 0x2eae2128423074e 0x6f24f7c2d913dd)) (q (w 0x2f0e2cc85a103b2 0x16a09bc0f1026d 0x123c06c4bc986f2 0x2f6e12688f69797) (w 0xc84191833d0519 0x152e204854a97d3 0x16825fcc4090bd1 0xe9c5e14c05874e))) (q (q (w 0x75414782ca9813 0x6fe5fa81bf034a 0x172a608c27b0c31 0x64a612c3d50ba2) (w 0x101422b4c2b8d1a 0x30f613d82b89873 0x160c2c284f11201 0x2b1c4c78b20988b)) (q (w 0x1224256498f874e 0x312e1d3859e895b 0x12e208dc11b0059 0xae2626c3cf078a) (w 0xac2627c70b13d2 0x89401642b18d02 0x88c2f446818436 0x16be62685ae98a3)))))) (q (q (q (q (q (w 0x1432626c43d1251 0x314e59984710916 0x19c262acb970e89 0x122c238477f8efe) (w 0x9d4197831098af 0x316e224842298b3 0x31762e384030b9d 0x116022804b0f3d)) (q (w 0x11440580410f51 0x317e04f84a6808b 0x192630c33b0fe5 0x54c3d34c63807a) (w 0x1fea632c8991012 0x319e445881901c6 0x3a634c5250aa9 0x31441904c6b808a))) (q (q (w 0x19a2628cc5d0b8e 0x2292636c3c90796 0x6aa637c7b904ce 0x97c0d54c71921a) (w 0x22140d54c7384c6 0x31d64e78770910b 0x6aa63bc0fd0641 0x11ca63cc81314fa)) (q (w 0x6aa63dc5050916 0x1dfc32d4c7d9026 0x31fe44e81aa8eff 0xab631287910559) (w 0x185c640c76b1041 0x321631685389907 0x259c32e4c8788c2 0x3226557832092cf)))) (q (q (q (w 0x1682645cbd30751 0x15cc2cd4c8d8ae6 0x3246154831c991f 0x324e0ed81d50479) (w 0x11ba64ac3491805 0x178c2e34c978916 0x322264dc1f31933 0xa846484c8983de)) (q (w 0x10c421e88c29923 0x145c28c8800993b 0x32860bb813c993f 0x328e3ff84d50f7d) (w 0x329644085190fd1 0x23ba653c68f1101 0x327e64f87f10a4a 0x11da55bcab71189))) (q (q (w 0x2a3406a473b8e76 0x18ac5c64a8d81ba 0xe3c1c88548971b 0x298e64f8a629953) (w 0x12da655c68910ed 0x11341cc4cad8156 0x2ab418e4caf8896 0x114c1c78454955b)) (q (w 0x1156013831e88a7 0x35a658c42f0aad 0xf5c27f4cb38032 0x32d61e785b287af) (w 0x258265bc517101d 0xa2a65cc3cf0786 0x16b42cd4cbb8372 0x32f62f888188b5b))))) (q (q (q (q (w 0x173c0fe8cbf9006 0x2fca660c57307d6 0xfac4c34cc38b66 0x331e15682ca998b) (w 0xa2a660ccc1142d 0x6a41ae4cc9859a 0x1184427435b86b6 0x213e12f823e86bb)) (q (w 0x1f42665c3cb0b65 0x23ea666c4c50996 0x333666687dd098e 0x333e46684d50f99) (w 0x236a668c4d50f81 0x19c2667cccd199e 0xf141d5476b8ed6 0x131c3eb4cd3896a))) (q (q (w 0x7a411d4cd591ea 0x33660ba8b5a99af 0x8fa66dc0a31941 0xd3463e4cdd83e6) (w 0x7f411f4cdf869e 0x338e660881a99c3 0x118423b86d50c35 0x77c0ec824099cb)) (q (w 0x30360a18c0c99cf 0x160c2ba81b70355 0x1cbe373872e99d3 0x2042675c3c70039) (w 0x26c64d8879f02d2 0xad2676c08301bd 0x19cc03d82730c56 0x1c043c7810d0626)))) (q (q (q (w 0x278a03dc3330d7a 0x13d24f1c32b02c2 0xac227ac38f0726 0x16142d842b1892e) (w 0x26c64d88c648b63 0x1c2256ec55f15b9 0x13745d647098b06 0x1cc65298730975b)) (q (w 0x12021c1c3830e59 0x15fc4eb448182c2 0x1e862be87a08e5b 0x2e422a0c5411759) (w 0x59c02744e589ca 0x1b6073806c809f 0x275e34c86b10099 0x2e4647e81491001))) (q (q (w 0x2eb63c8864f0c49 0x2582632c5110a15 0xf9c5974cef8752 0xd6e1ad82b499e3) (w 0x19e2679c587167d 0xf544354cf58056 0x1faa67bc4230736 0x2f4c2d94cf982b6)) (q (w 0x1bec1754bd38b36 0x1a3c40842eb8d9a 0x1ebc21988ba8d9b 0x1bee19988208867) (w 0x17a267dc3e7127d 0x6aa67ec5c718ba 0x322c2d04cff9222 0x34061f586789917)))))))) (q (q (q (q (q (q (q (w 0x340e46f84771199 0x5f447c4d0591f2 0x236431688dc9a0f 0x342e34788f69a13) (w 0x27865cf89e10ce5 0x6aa686c3d3003d 0x287a687c33f067a 0x29c1654d11867a)) (q (w 0x345614482ac9a27 0x345e5d681b90ae9 0x2b5268cc4610c29 0x160c0d54d1b8a7e) (w 0x347e14181aa9a3b 0x3486496862d1251 0x348e3fe851f11d5 0x3496247848d0569))) (q (q (w 0xff2693c0290641 0xfac2e74d2994ce 0x173c58384269a57 0x34be1f68b329a5b) (w 0x347a698cbf90b95 0x34ce1918321068e 0x12dc25d83c31599 0x16761cd859c959b)) (q (w 0x193269ac6d50c31 0x171a69bc2890506 0x2f4a69cccfd043e 0x6ec1644d3b83be) (w 0x319622c8c649a7b 0x347a69fc02b0845 0x350616582cd0372 0x19ca645c1b91915)))) (q (q (q (w 0x15525c6c4fd171a 0x2974401485f90be 0x17b42f889a7102a 0xdce1b98819147a) (w 0xdca401c26314b9 0xcfc19e8c7d061e 0x269e660881686e7 0x7ec4014d439036)) (q (w 0x351e13d82ba9a8b 0x34723b5c76b0c2d 0xc7a649cc911926 0x1e645954d49868a) (w 0x28e651c83988f33 0x6aa3e9c7d30355 0x34745d64d4b920a 0x245a6a6c2f905ea))) (q (q (w 0x1fc26a7c5fb0bee 0x9026a8c0ed01c6 0x6b466b41c18382 0x27c04887cc99af) (w 0x57c0ad879a8f9b 0x39c07687e09aa7 0x355e07287e89aab 0x1f343e2809310c5)) (q (w 0x52c0a787ae9ab3 0x23c647881aa9ab7 0x24d26aec9010355 0x24d21e7c3c5079e) (w 0x334a6afc3c10792 0x1e2c49a859107d2 0x2b141e783991876 0xf3e236850b1602))))) (q (q (q (q (w 0x3032580c09f0579 0x7ec5584cd381c6 0x7de0fb8c989ac3 0x326668a86651655) (w 0xdbc1778c0b1a99 0x324c10e823c9817 0x3456126836a847b 0x353616c814d06d1)) (q (w 0x19c26b1cd39047d 0x1d8431586a50bb2 0x66e2b6819b0c4a 0x17a26b2c1ed0621) (w 0x124c324440d881a 0x30462308c109acf 0xc4c30c84f90ce5 0x13e6380876d0f1e))) (q (q (w 0x94c3388a991ac9 0x35a619685eb0c06 0x35ae49389bb1141 0x9b24b9c9731375) (w 0x9b6030805d03ba 0x266e19f81f51335 0x278619d851f13c1 0x306a125c24b09fd)) (q (w 0x84431cc62d0c72 0x1c6a108c6730cea 0xb9c5d74c1b8a42 0x176e2ed8674975f) (w 0x358a6b6c3e71195 0xcb443e8d6f83f6 0x2d3c3f74d718cd6 0x35ce0aa8161101a)))) (q (q (q (w 0x17b446b4d758282 0x134431687189aef 0x1c6632f865b099a 0x5844068b2d0fdd) (w 0x30026bcc14102aa 0x14843904d7b9aea 0xb9432d4d7d8a46 0x9e42ff85d90d4a)) (q (w 0x1e3c27c89590ce2 0x18b4196870d0e1e 0x2cec0d28bd284f3 0x26ec1688a030376) (w 0x183c60e88cb04f2 0x234c2b6882b119e 0x1d8446a866b06c6 0x1a2c46d8d770ade))) (q (q (w 0x235c2f788b710fa 0x35943158c3e84f3 0x1bfc2ff85d90cb6 0x13e638789590e16) (w 0xc4410181e919f9 0xb9427c4c3f9aca 0x18ac14986710336 0x30fc1398625175a)) (q (w 0x1c2c38686ff0f1e 0x66e196866b0ada 0x80c27cc1fd19f9 0x2f941718d7f8d4a) (w 0x15b441588cf1376 0x15bc3b088d50cd6 0x1a2c46d88d71aee 0x9e40cd88d89b03)))))) (q (q (q (q (q (w 0x1b9c46a882b119e 0x235c6bb856f0ec2 0x3604114868b11b6 0x17c4422419b90fa) (w 0x66e46b819b04f3 0x9e26c0c3ed0b9d 0x15b40cd8d839ade 0x66e46b88d50cd6)) (q (w 0xa245d681ff1631 0x145c4654b2b9656 0x183c3088c1d0ce6 0x1b4a308c66b0ada) (w 0xe642cd85c9036e 0x18943c886610c86 0x1b8c139861111b2 0x17c445b8845187e))) (q (q (w 0x15b446888d70bde 0x1b9c46a866b11a6 0x17266bb856f0ec2 0x306a308c4d11671) (w 0x172434846e38a46 0x1c2c38686ff0f1e 0xcb4466866b06c6 0x66c4668d7b0b93)) (q (w 0x7a40d48cfc8337 0x189413983110516 0x66e0cd887c9673 0x2354335856d1add) (w 0x17c446b419b8336 0x66e0cd88451837 0x18e41718be71379 0x236c1298259185a)))) (q (q (q (w 0x233c2e4868b11ae 0x35dc2b787611056 0x2564386878f0336 0x93442245c98e1e) (w 0x2f9e43e88d71ade 0x2354335856d0b92 0xa546b445c98336 0x30b46ba8369053a)) (q (w 0x1a2c46688d7049a 0xcb4373882b119e 0x9cc4d58862852b 0x6dc61f8c590b36) (w 0x7cc3c386d30d5a 0x182c2e3865b03d2 0x19ac469856d0ba2 0x15bc3b086e711aa))) (q (q (w 0xa4c46b88451aee 0x30fc13a8862853b 0x1e5c2d186ad138a 0xb8c14e89bd0efe) (w 0x2f941298c2d0c72 0x15b441588cf11ae 0x1b9c46a866b11a6 0x172414a88db065a)) (q (w 0x35dc2b787610336 0x93446b4295908a 0x15b45f3819b052a 0x66e0cd88d50cd6) (w 0x66c14ac5eb11ad 0x2d605a84d68337 0x28bc4e281bb1a75 0x35dc469856d053b))))) (q (q (q (q (w 0xfe438d44d78d0a 0x15642ab84cd09a2 0x6740d945c98c02 0x9ec61e800d1aca) (w 0x67637f89e91a8e 0x9cc18881e91a55 0x236449d86398c4a 0x15b42f788b7033a)) (q (w 0x280c431822911ae 0x2374342836309ae 0x1b9c36f88d50336 0x1bfc6bb856f0ec2) (w 0x135c501836d0e16 0x23346ba868506c6 0x1b9e0cd88dd0d0e 0x6b42668c3d0c79))) (q (q (w 0x16a45e9865f0cb6 0xca419386a5038a 0x1c3c4f489590dce 0x20ac467836d0e16) (w 0x236c46b88d30ada 0x218c34388cd1aea 0x1a141b184d71406 0x1dd43b0819b11ba)) (q (w 0x7166bb856f0e2e 0xaec373c00d0365 0xda438589e91372 0x964616832704ea) (w 0x15bc3b086df038a 0x235c6bb882b119e 0x23346ba822911b6 0x135c50188630d0e)))) (q (q (q (w 0x66c46e868506c6 0x9e443e88d70bd6 0x6b44ca41c591ae 0xc744f482731372) (w 0x171c1b6867f0e16 0xa740fd88631406 0xd8c6bb88d30ada 0x23346bc868511b6)) (q (w 0x9e40cd88dd0d0e 0x66e46a81c511ae 0x9141268aa31089 0x71446b88d50336) (w 0x18320cdc8d70bd6 0x2f4a0e2c719086a 0x1a3413ac59b19ce 0x135e2b68d7711a6))) (q (q (w 0x2eb427cc1a909f1 0x30f415c88d904e6 0x135c0d681bb10c6 0x17ac46a89e90d1a) (w 0x235c34485f1108a 0x35dc469819b112a 0xb546bf467f8ada 0x135c0dd886305ba)) (q (w 0x15bc42287610cfe 0x233c2f585f111aa 0x35dc469856d1056 0x1a2434688db11ae) (w 0x1c6233fc19b112a 0x154a0e2c1c50bae 0x18142ff86e3149a 0x15bc3af81c50b4e))))))) (q (q (q (q (q (q (w 0x35dc46788ad0bd6 0x236c46b868f119a 0x225434488dd0d1a 0x1df43b3874f0336) (w 0x21120e2c67f0f1a 0x135e46b85f109ae 0x1b8c32a84390c19 0xcc42ec86750ce2)) (q (w 0xb7416a86a48baf 0x135c0dd88448cab 0x235c6bb88d30be2 0x1d842eb865510c6) (w 0x233c456856f0ebe 0x1a3c4668d771056 0x236c46b868911ba 0x1d9c0cd88950d1a))) (q (q (w 0x17ac0e2867f0f1a 0x360c46a41c591ae 0x225446b86890ada 0xa540e2887d0336) (w 0x34241f78cc4838b 0x233c456865b0e32 0x1a3c4668d7711a6 0x1a3446d868911ba)) (q (w 0x2e24465429591aa 0x8443d585170c76 0x72c352820d04aa 0x1df43c689bd052a) (w 0x1d846b7887d0cfe 0x23542b78845116e 0x180c30385f10bde 0x15b441588cf0bd6)))) (q (q (q (w 0x237434788cd1aee 0x1a3446d88d70d12 0x66e0e2819b112a 0x199c31c84f91675) (w 0x22dc4e281bb0cc2 0x21f42f685ef11a6 0x1c2c37f86851ade 0x1a1446e8d7106d6)) (q (w 0x71634588cd1aea 0x2352106c1f91559 0x7160e282118bd6 0x22540e2829d12c5) (w 0x17144aa8d6c838b 0x17bc45b85d10c02 0x2ce460e88ca84ab 0x19c433a862b0a2e))) (q (q (w 0x21f42f788b704aa 0x1e3c38586ff11ba 0x35bc6b8836b0e1a 0x23346ba868511ba) (w 0x342212ac2110d16 0xa5643e862b1672 0x1cb42e381e918b1 0x169c2d485d108fa)) (q (w 0x196c33886730cba 0x1bfc3c78959052a 0xd9c385870d0e1e 0x22b46b78d7110fa) (w 0x95446d88631056 0x18f214ac2110cd6 0x177c192819f033a 0x120c28883f90d06))))) (q (q (q (q (w 0x1b943b187770c56 0x172432d85570dba 0x17442f685ff0c02 0x171c0fd887d033b) (w 0x8a446788ad0ba2 0x273c38789590e16 0x23346ba836d0e26 0x67e46a88dd0d0e)) (q (w 0xe6446c82730f21 0x22dc61a860c87df 0xfbc15c43f98bde 0x16640d683a3187a) (w 0x23441fc85a30b36 0x1c44354870b13d2 0x22dc46a8d7506da 0xfbe2f688d30bde))) (q (q (w 0xfbc43e81fb1a55 0x23342f788b7162e 0x23740cf88d50d0e 0x236c50182950bd6) (w 0x22540e2886304aa 0x71607d85dc833f 0x18520cfc19f04f1 0x1444336897108b2)) (q (w 0x18044aa85571196 0x273c2f788b70336 0x19c212acc010e26 0x1c3c3c78959173a) (w 0x2b8214ac3670e1a 0x17b446983ef8376 0x11e43d043f991aa 0x2652241c6710cb6)))) (q (q (q (w 0xfe442244d78376 0x145c4b888ca87f3 0x1c343c786750a22 0x23346ba82551802) (w 0x116468488db0d16 0xcb413d861b0c2e 0x23642f788b70336 0x7143f7425591ba)) (q (w 0x144428b85251196 0xcec5f087ee838b 0x1d6438a836b064a 0x2c1c0e289970aae) (w 0x22dc44a8d75132a 0x17b446985730bde 0xc9414a41c5833e 0x342430b8273063a))) (q (q (w 0x233434588db1406 0x95443e81fb038a 0x29b444a819b11ba 0x234c2b988d910c6) (w 0x18320e2c19f0bda 0x2a0212ac5590ca6 0x18bc12a84350872 0x186c30b800d00e6)) (q (w 0x9ec6a38c3d033a 0x66c41588cf115a 0x23343358a6d13d2 0x3634288db0d0e) (w 0xc741a483450da5 0x6b40db89b904e6 0x3443e81fb132a 0x1c4c4ac86a9139e)))))) (q (q (q (q (w 0x35d41b6870f0e22 0x1a1446688db1406 0x15cc46c81c50d0e 0x23544f485ed11a6) (w 0x67c1fc8863108a 0x120c339400d912a 0x1c34387878f12b2 0x9dc18e832506ce)) (q (w 0x342430a861704e6 0x66c41588ad11b2 0x17c4006407391ba 0x66e1f4893e801b) (w 0x108a006c5eb0019 0x21120cecadb152a 0x17b42f888d307de 0x26ec34581c59406))) (q (q (w 0x2374006870b112a 0x9546b988cc84ab 0x1c2c44a8c010282 0x1fba12ac8dd001a) (w 0xc9419d832101ee 0x21140fd8d7906d6 0x2d415d42778be2 0x19bc139874108fa)) (q (w 0x169c37c831d0d4a 0xcd419c85a90bfe 0x196c32e8773064a 0x280c039836706da) (w 0x236c68484d710c6 0x7ec13b88cd0d16 0x17c446988450ae6 0x225441588cf0bda)))) (w 0x1e343be870b033e 0x95443e88dd001a 0x7391aa 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(6,15237974480765047193648),(7,1425454),(9,12215115830),(10,18611220377559431438428876180721778719),(34,113260302041135),(39,4464548965583463874585),(54,58654213782778251633642296189116481565),(55,1950089428668301334),(56,972895731106570441),(57,76170222706938443670929456),(61,69289822828910869351608530264234631194),(62,129205167079578),(63,309517654212968340240143351840),(69,534854176828936409132123234440),(91,212523165492200682788326650029407069528578917757329434),(92,123615100291544634567647238),(122,106115086680118),(132,101167352037427),(141,8154370701173644828826),(155,87971601817750),(205,14698537161),(206,114363102355634),(208,14905419600110310195234),(217,10847144907794660253702),(223,8929260061856581927062),(224,1035927981665935528),(226,74962071749697533278601273),(232,125732122414916735919767560),(240,123709487833241),(246,1342130966160048171),(251,1139539913509134509),(262,102816284008621),(263,14020088496554242416693),(264,128657222672470),(286,68613513974664914764382374),(291,122105197422654854925770786),(292,851283146058317978),(293,27808651491857247890653210),(295,8412701696994047139994),(302,117269494144196338226946082),(310,62871226953405925453602956),(314,1117019716348928166),(316,117659422040150),(319,11289668611578937106450),(320,11289920815357093109778),(333,37781330205425513064038426),(334,1117019716348993711),(335,517249969341432039186687935647780430217282),(342,9298276039463032791218),(344,134706416558269),(368,11806208973589042167833),(372,127007620407462),(373,2028399433919380983149711151349784),(429,5111771392894694571468327620935828),(430,34760011924705551143452694),(432,9298023808193931911324),(441,869298644481982494),(449,32040223946947669793529928),(452,1282437145588709876344517400990511179273355296),(454,14794739153262386675778),(462,122407096840658888262115334),(463,12027736546106405347334),(469,8486475169637500305608),(471,1026944424931295389),(479,102816485294234),(487,8966167083895043580058),(488,119308287082633),(491,12765628834750780792858),(492,1486246156383649867),(503,129208119910575),(510,15772287183),(518,138554371309709),(537,8265069165717538734161),(553,123159329751184),(554,103366643826859),(557,1139545412208287850),(562,12470512453668838203410),(571,12618090910408166268950),(576,4612122915974116933661),(590,73752592536779443454320793),(598,1026940026482221263),(608,122408203798455938494070850),(615,29319808829438021958082586),(624,1121520016703504534),(626,9187568539678377894089),(629,2271899778577775247328590166507564),(631,1026944424662892697),(632,1044962122311327951),(634,1008925627905581208),(643,37783211944479808718872593),(653,1094503917571219669),(660,12765561280206010277917),(665,1139536064883155144),(666,1026942225773822109),(668,4612208486017445355549),(670,1139536065151606984),(672,9335146994218279608473),(673,1139536064882999453),(677,9298226489421435928732),(685,1058449279075868826),(691,32040297801471359153487878),(695,194620672491619),(696,93468152569905),(698,15705358563),(699,16242229475),(700,16242262243),(711,13651113095330674655303),(718,1040455769877454919),(722,13872496542763753201752),(726,1121523315976249510),(727,1117020816129319062),(728,128108541313191),(729,136355079848104),(734,11585348008035310067738),(749,14020088496555383291949),(755,138554371817644),(756,138554371571884),(776,12987052816778052313120),(795,1490998),(797,129206509478033),(798,13724936101522781667380),(799,13724936103172250435636),(804,1135043461982863572),(805,1117027414004367540),(806,1135041812513849524),(807,1135043461982617780),(810,123617129618052973334986786),(827,1117027413668823244),(828,126458200187082),(832,130305685299354),(841,1751936541212688390),(842,13651153631026661179442),(843,1769950939722170374),(844,1787965338231652358),(845,14315123789751604543522),(846,2312442300355490579888528234397714),(847,1823994135250616326),(848,981870488190722141),(849,1842008533760098310),(850,15089887040847405711394),(851,3449143),(853,3514655),(854,3547451),(855,9150625517433353994438),(858,1040449725382910154),(860,3514649),(861,3547417),(862,3416349),(863,3514653),(864,3547421),(865,3383583),(868,32039412254177977467813894),(869,3547423),(870,106113476067358),(871,262473513392659557448776220706),(872,3187043),(874,3039575),(875,9150404751430072582169),(876,3186983),(880,14647165200672710262850),(883,10847144907794660253719),(884,119861331804371),(886,1382641371768307718),(887,1067478470241165512),(888,2892087),(890,29319845686869884500394006),(892,3547447),(893,114852565094406981989916701),(895,3383611),(896,3416379),(899,13872496542762679066649),(900,133056746512539),(906,3547457),(907,3285347),(909,14942313105852063088706),(910,3579060201952221806617),(911,74962366992199753001402566),(912,15052993570294320398402),(913,940940819941210074808477777952),(915,1711502556964552764),(916,129208120172751),(917,11585118278274758623261),(918,2535581007851665260734022372622370),(919,2711851),(920,9298276039463033012434),(923,12214460470),(925,284755528881373903497283764246),(926,3514711),(929,2842945),(930,1058470172011749578),(932,3514715),(934,102266997989527),(938,37782916796576829731733536),(939,13825916982),(941,11806208973589243494429),(942,12618009843415447429145),(946,126456052441258),(948,1917102),(949,37783212025555599678210098),(950,3416435),(951,3449203),(957,1950094376806252576),(960,136354877866097),(961,12618090910408166268998),(964,86441553801710807428620317),(965,133605831188693),(967,3416445),(968,133605831123122),(972,73450582312183786861117594),(998,963853886832238615),(1001,810742502202212376),(1025,1040437628540108969),(1040,14020088512500852293692),(1053,124807925784691),(1054,129208052793519),(1057,12214255646),(1059,15704965174),(1060,309521584070535900715876286496),(1061,37783396492999085485940824),(1062,12214255663),(1063,106114617548970),(1064,129758144315567),(1067,15436529718),(1068,103366643802266),(1071,309521584070576447957808676896),(1076,1044962122311000233),(1077,27506309415048039130251290),(1078,1094478076094881962),(1090,837768498281513018),(1091,8486340029205837258813),(1144,1008905284121591904),(1162,1135006073687965820),(1166,16644882552),(1178,1094495120471548102),(1179,15436726385),(1180,125359158403281),(1182,13893189713),(1183,13893189833),(1184,1884334),(1185,1884267),(1186,2629919),(1187,1445673074652561430),(1188,1058448728716075162),(1189,15436873824),(1190,9150621011629736509529),(1191,11437373169657520209951),(1192,1117015863091658841),(1193,10551947470165694996502),(1194,309514329630138468605683433504),(1195,1589806406348177440),(1196,3449209),(1197,36573843362462369216593952),(1198,29319698112917294823981078),(1199,8264979067335235330075),(1200,1094503917638443206),(1201,126458199416918),(1202,1026940026482163865),(1203,36574286124867380446691360),(1204,36574286124865180886564896),(1205,571996609764109550677930729494),(1206,126454441320478),(1207,2892063),(1208,1058466873409683663),(1209,309517654212968340240143417392),(1210,2892091),(1211,1589803657770385434),(1212,1035907085978312785),(1213,711647912471961630),(1214,120960977592474),(1215,2028448957264014187371642338213922),(1216,968389932254576791),(1217,13624402070),(1218,7674741838960152158348),(1219,9298253517067185127626),(1220,1026937277300465809),(1221,1094495670428688586),(1222,118211594543305),(1223,1040456872678252694),(1224,1026940026280861894),(1225,13624410271),(1226,129205167055014),(1227,13893156945),(1228,113813212455110),(1229,1094480824873967789),(1230,126453501796368),(1231,86441553801713007995387935),(1232,708131022280062442320593084447),(1233,702623118883528763),(1234,15033229408),(1235,1094501713648107550),(1236,15436562490),(1238,15436611648),(1239,8412670174545569169553),(1240,1008911880251637793),(1241,123708951281809),(1242,123705729663121),(1243,118209782210714),(1244,11437526296992653131814),(1245,11806479192865622130736),(1247,118211527385238),(1248,102266998014131),(1249,2629947),(1251,1026926830329102489),(1252,1121529913046163637),(1253,118208238706841),(1254,299616551934913576221182001177),(1255,3514721),(1256,2892097),(1257,1445708812874547232),(1258,3121473),(1259,23576488659887274332389382),(1260,3383643),(1261,29319845736440270149648410),(1262,2842939),(1263,2580767),(1264,37783211917454912755327005),(1265,29319845686888028321480733),(1266,1139531116141191322),(1267,1026944424327389391),(1268,3383607),(1269,36574286084320138514333728),(1270,2629943),(1271,19647073926779507122053142),(1272,1414228693312036890),(1273,2810167),(1274,1292563883072208918),(1275,3449175),(1276,2810143),(1277,26599578080260235488083990),(1278,3383639),(1279,2547999),(1280,11812593837),(1282,1040432131183337622),(1283,9150593984536427307062),(1284,2892119),(1285,1094503917571096746),(1286,9150593972441799458873),(1287,11548112178695171801122),(1288,12550668447),(1289,123707272953910),(1290,14315123807345938333762),(1291,13825720350),(1292,113262583488576),(1293,13825998912),(1294,133606032556210),(1295,12617998514),(1296,1589806406616612896),(1297,12550660246),(1298,1062978718233223343),(1299,118209782218911),(1300,2580791),(1301,18136064257745605194104854),(1302,1094504467595583658),(1303,127005875372207),(1304,3416411),(1305,2842967),(1306,1544785255830536218),(1307,127008023118031),(1308,8412683688093633077452),(1309,106114617491601),(1310,15704768542),(1311,127005875364010),(1312,127007217606831),(1313,7896143326083057901743),(1314,126457662914590),(1315,128656686170142),(1316,1134992872366907451),(1317,8929061886975671803965),(1319,116560246309013),(1320,8265123215508995563547),(1321,16309330130),(1322,12550799535),(1323,1917031),(1324,869297544702107818),(1325,1008925627435761808),(1326,1040428282691272873),(1327,8523422699330979070151),(1328,128657894260832),(1329,1135030266030686301),(1330,129206173802669),(1331,138554371612844),(1332,123159598211216),(1333,3039547),(1334,3383667),(1335,3039553),(1336,968361341596418201),(1337,1116998273120780461),(1338,37783211921949166198521888),(1339,37783211921949165929889821),(1340,3039543),(1341,102816753819802),(1342,102816149790893),(1343,19647258443769736931311642),(1344,247613398103517356855681761286),(1345,247607957051759260403119570950),(1346,13872496542212319518776),(1347,10671570967),(1348,9298275992726473170974),(1349,1711471770639171692),(1350,55617229250801190030196872),(1351,1116976274834137143),(1352,19647258443765338347929626),(1353,14020088505352482938909),(1355,5829873742162616893457),(1356,3121467),(1357,15772278982),(1358,15772434587),(1359,129207314800838),(1360,11744403495),(1361,129205167063215),(1362,7084261359569871495198),(1363,96768768606367),(1364,9335079442422691348680),(1365,1008893187614048303),(1367,12685009069),(1368,11745444009),(1369,11585073225236054728730),(1370,7121204408759574691976),(1371,9298248997517256466510),(1372,1058466323049865370),(1373,79169199677487),(1374,1396207697464320022),(1375,14020088508102268911676),(1376,9150449786876590481433),(1377,1013428127551529110),(1378,1094495120404332698),(1379,127008023109834),(1380,1026944424931451080),(1381,7084252354570109820987),(1382,8412710711340798935190),(1383,11812593819),(1384,123709890486426),(1385,864790646137094288),(1386,1026944424662982860),(1387,1026942225236975816),(1388,123709085180058),(1389,13960339611),(1390,123709890879647),(1391,1013424829016621215),(1392,15772016806),(1393,126456253759655),(1394,7121222423158889595028),(1395,14698152095),(1396,1094477526070509718),(1397,1094477526070542490),(1398,869297544030929050),(1399,119311374598343),(1400,29319845722916825407553568),(1401,12987016787981636993041),(1402,13893157019),(1403,9335079442422691332250),(1404,106114617524369),(1405,4612172457219889520669),(1406,1292586425544015904),(1407,29319845722898681519357974),(1408,11437373169657520111647),(1409,10551929440923711389721),(1410,1094498968359362743),(1411,133056142303399),(1412,2842911),(1413,1292566082363932698),(1414,14765744338),(1415,11806479192865420607517),(1416,109412682498185),(1417,1544788004408262688),(1418,29319698144468883111936022),(1420,134702725243050),(1421,26599578080272879938953242),(1422,10551803340134145040406),(1423,1058460275534569670),(1424,1040449725517127830),(1425,12765709902292852490266),(1426,9335146991469098057834),(1427,1013413832088191132),(1428,100615985504401),(1429,76171477315286115179520183),(1430,102815075917981),(1431,1026941125456904346),(1432,118208171548817),(1433,120410617757883),(1434,1292563883072307222),(1435,1094503914618151066),(1437,8929061902373466046630),(1438,1094498968359354550),(1439,15839617250),(1440,8301998703555919470743),(1441,119307683184793),(1442,10671570977),(1443,10551929440373620023313),(1444,67707557556286332475809945),(1445,8302025743848535433361),(1446,11745411227),(1447,10738720925),(1448,106114617524385),(1449,106113543618705),(1450,8523404687681785553040),(1451,8486331036855090659496),(1452,8560329705974331457736),(1453,100616052662425),(1454,1094498968963571890),(1455,130306021105866),(1456,10551929453568162258970),(1457,1058452027854921882),(1458,61357597517900201402712124),(1459,10671538203),(1460,2515308503280075497729613917339700),(1461,824256049930616982),(1462,869295345343209638),(1463,8966135553749580988598),(1464,1044962122311065769),(1465,1121523315976364201),(1466,1121529913046130869),(1467,1697892797673570336),(1468,15975443367817631907869),(1469,8670983144970466771151),(1470,120960977551387),(1471,1040450275608510671),(1472,133606502392039),(1473,1089973926376104090),(1474,1418702609883824188),(1475,37782916774043986845630496),(1476,9298217483321558556876),(1477,11745443889),(1478,7708172377343631389729685710012442),(1479,127000640020519),(1480,9298167905236373741599),(1481,37783396492999085485949016),(1482,103371275130779929384542230),(1483,1135036313882042570),(1484,11806704430571753766944),(1485,940939013525403965817992208413),(1487,12765709898993713274909),(1488,12618505302596712546326),(1489,3039579),(1490,1040432681274695830),(1491,125359024103578),(1492,931027628072796158036596424736),(1493,968388282986971311),(1494,9298276039463032750258),(1495,11806461196059701379097),(1496,8929206035155875692742),(1497,1121523315976626377),(1498,623996742166823858302160109778),(1499,1094504467595583690),(1500,1040450275608436886),(1501,1139544311555875029),(1502,1139544311555612853),(1503,129207382007962),(1504,129207382007965),(1505,1040455772025569454),(1506,8412584596255030968477),(1507,37783211944482009621430304),(1508,7121276466353612619912),(1509,65289853522526062886723734),(1510,129207382007995),(1511,14905428604010761609222),(1512,113812742340767),(1513,1117019716348870822),(1514,1135043461982617789),(1515,8929066404873313271962),(1516,1089973926376063130),(1517,1008859097451601967),(1518,1139544311555645621),(1519,103366643761309),(1520,129205234262173),(1521,1414228699687387195),(1524,8929093429220057890970),(1525,8929264583050610270409),(1526,133603280773303),(1527,1094477526137757862),(1528,37782916796570231252451357),(1529,8560329705972183711912),(1530,1089973376687325334),(1531,1121521666105204940),(1532,138554371711148),(1533,1121521666105114777),(1534,8929215044004330766538),(1535,11806479192865622130720),(1536,11806479192865622065184),(1537,8929070911221921120426),(1538,1040455773166624934),(1539,65288783422205408773849233),(1540,8523413693780991590574),(1541,623995230714212259459847610546),(1542,10551785325185745502233),(1543,130306826453197),(1544,111829918476942290041921591),(1545,1121529911972421813),(1546,6494033124652764766344),(1547,9003105606939157643476),(1548,9187573052624927908041),(1549,14362001455),(1550,76171255918323485374070991),(1551,129207314809039),(1552,1049465722005741770),(1553,8929215044004330725581),(1554,129204025663563),(1555,1121530463204868153),(1556,103916332564659),(1557,9187487443545043959952),(1558,123616834470152191827386402),(1559,129207314800721),(1560,93696068076206599713513494),(1561,114363102134431),(1563,14020088508101262188604),(1564,1008927826593251472),(1565,1026942225639629000),(1566,11437499272096421175334),(1568,12987052816778589241376),(1569,13892198471),(1570,125908511481958),(1571,133055538471123),(1572,9150625517433354133702),(1573,1044962121573064870),(1574,1089933788496666641),(1575,1445686270402904102),(1576,9298217483319410770074),(1577,8929210537655118815386),(1578,1135036313882026186),(1579,133055739773139),(1581,123708951314577),(1582,129207784546474),(1583,12617969311018801094687),(1584,8264843975289668640829),(1585,62871706577752443885592712),(1586,120406858768467),(1587,837756402579406875),(1588,12987070831177165439005),(1589,113261375897744),(1590,1121530461661241528),(1591,8929021365024385925136),(1592,1089970077414260850),(1593,1026926829993599151),(1594,3039585),(1595,103366643761311),(1596,56523923687580202316316702),(1597,133055739748507),(1598,810742502202261534),(1599,864790096045736000),(1600,13688047119174080364604),(1601,309521584107551004197323767858),(1602,37783396492986989851140125),(1603,37783396492986990186684445),(1604,102816082665626),(1605,8523413693231168676009),(1606,1094503917571063974),(1607,1094503917638443174),(1608,102816753819818),(1609,8375664084311025746090),(1610,76473487157030168680571050),(1611,121510666354899),(1612,9298253512116429856951),(1613,1139539913509036205),(1614,113256207884305),(1615,1135026963334570077),(1616,123705729687702),(1617,9150287705671201398812),(1618,8264979100320718872634),(1619,106115355115578),(1620,1135028616763613340),(1621,106115086909494),(1622,7969961829223346978968),(1623,1026944424327389329),(1624,12987016787981905813536),(1625,65289410570967669760229521),(1626,136355079987368),(1627,8043492053604476100638),(1628,1094503917571219657),(1629,8523233530552564129959),(1630,10603585566),(1631,11678236702),(1632,1094503917570736158),(1633,74961924229792541808378024),(1635,76171477315281164491440278),(1636,6863017556719449718934),(1637,136355079921832),(1638,1117015863091470423),(1639,1117015867252736089),(1640,5829855740962542395422),(1641,10551803352778528759833),(1642,8634085116382599127127),(1643,96768767647783),(1644,106115154305177),(1645,123707340349593),(1646,129204428857517),(1647,7121294485151041167390),(1648,15772025007),(1649,1058472916629209118),(1650,34760233285634986286137366),(1651,15637799081),(1652,8634098642579275219111),(1653,109412682432649),(1654,65288783476248604570755208),(1655,73450914556265487358607560),(1656,1058471271456170138),(1657,15772459234),(1658,126458200187051),(1659,515045625596097268704669745178),(1660,7084252339176946802713),(1661,129207314800841),(1662,1135036313881641130),(1663,1116991675178483832),(1664,129208053055695),(1665,846818694760842776950768074774),(1666,846824135148410040490903928854),(1667,8929093414924862767200),(1669,12952928352),(1670,128104380170377),(1671,1026926830597660840),(1672,106115422920882),(1673,968375087236792473),(1674,11806425149670160719904),(1675,5111781311830583937523975525310631),(1676,13651113095330339184727),(1677,8412728729038313152669),(1678,124806650757288),(1679,8412557571359201657000),(1680,1135040155125457008),(1681,8929206002164486258781),(1682,7859263338288086687922),(1683,111613048217770),(1684,1135037413997535404),(1685,129207784562858),(1686,8929282591400865906855),(1687,129207314825403),(1688,9298217480571638349994),(1689,68915671624569631903293594),(1690,1544798451580682290),(1691,9298262511619103187123),(1692,1135036313881682090),(1694,1040432681274720431),(1695,13960339627),(1696,69823878640316744065187990),(1697,1040418382992457758),(1698,8671010152272834715817),(1699,11437499272096421175318),(1700,1139513522210095258),(1701,1053941280395296874),(1702,11806208974138932191257),(1703,15705358383),(1704,981870484633411611),(1705,684626314707345437),(1706,711654509138894875),(1707,6862891406993494630427),(1708,963870386016215063),(1709,1008885483583037465),(1710,1035926881885814886),(1711,1094495120404390089),(1712,129205167055017),(1713,1135036313881665706),(1715,1135043461982863577),(1717,792357796103220073476047437872),(1719,1135036313881764015),(1722,963823652343128097),(1726,123315045737123898500644930),(1728,129207784661162)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2533055,get4 s2533055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2533055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22546ba81c506d9 0x1a1c466800d0e16 0x17ac46a80730d0a 0x21141228ce0801b) (w 0x235444a800d049a 0x1ce31d8b88801b 0x3205ac6d90365 0x145c2ab400d8bd6)) (q (w 0x17ac67088d4833f 0x8e469c8210838b 0x234c0e2826317a6 0x34344868d0bda) (w 0x71663a8616801b 0x22dc57085971535 0x258c108800d0bde 0x2e245af85c4801b))) (q (q (w 0x3413c421187ce 0x9562d98b58801b 0x4260dd82d10211 0x235a13bc2451545) (w 0xfa4211400d801a 0xa560db85ac84f3 0x2d9a19ac3dd0b95 0x1e4423743f9811a)) (q (w 0x6b415f44838c52 0x19d42dc84fe89af 0x1e3c5188b8c89f3 0x169e35685bc8b47) (w 0x28aa2d4c43d033d 0x1a4a2d6c1ad011a 0xf402d45b9813a 0x172600c83ae8b7b)))) (q (q (q (w 0x19c00383b91501 0x155c33983f7090e 0x43c08681330aaa 0x1afc35589cf0f1a) (w 0x149418987050dfe 0x14a2033c33301c6 0x11ec31f410d8a32 0x175e36c869a87ef)) (q (w 0x2aca2eec7610add 0x108a2efc70b0dfe 0x1a4a306c93f1872 0x25c2dc462f81d2) (w 0x141e19985068b73 0x186a31cc6d10add 0x1de42b7861707ee 0x1a6c35286d107ef))) (q (q (w 0xfde3b083f68c7f 0x2032329c18b06fd 0x3b42d146619ab2 0x7a451f46678a2e) (w 0x173c0138b2e8cdb 0x3b44f886668cdf 0x85410f85ca8ccf 0x1aa60f18b708cff)) (q (w 0x18f2369c5731779 0x18f632d865f08fe 0x1b7e15182a90591 0x2cea371c1f3147d) (w 0x295c48b41b5836a 0x1f9a388c9430dcb 0x1bb4140471985b6 0x1bb602188928503))))) (q (q (q (q (w 0x2f7a30cc4610c31 0x98453e474183f2 0x1d9e02588c88ec7 0x91c38d83f50ce9) (w 0x10c45d424785a6 0xe041c284aa8eeb 0x1dde120800e8703 0x8be12281ad045e)) (q (w 0x6660cc80750501 0xb5c12bc25706d9 0x2064660896c8503 0x2cd45b0477f947a) (w 0x145c3394787813e 0x1eae2f285ca8f43 0x29123f3c261047d 0x2042415ca471982))) (q (q (w 0x1043db47758eea 0x218e2f588e8908b 0x22562fa85eb1185 0x20643bf8b931035) (w 0x23361e9801c915b 0x32743d4842f0f6d 0x17f42fd88be91a3 0x234e0728afe917f)) (q (w 0x155421e84c51255 0x145c39d49178aae 0x2a3c36b87c49277 0x2a3c56087c88daf) (w 0x356404a87c092c7 0x17d43eb49ab893e 0xcd62f08334937b 0x1e263c4851915f9)))) (q (q (q (w 0x27161a4834511e1 0x228a4f8c725073d 0x14644694a038be2 0x2916529890c91a7) (w 0x17f4526c5f11185 0x1eec16d87a294a7 0x29f602588188f47 0x207a54ac3ed0b95)) (q (w 0x8b41b54aad996e 0x1b0c380870b062a 0x6e459d422d8d8a 0x8cc11a829a9583) (w 0x15f432c4aff81da 0x27c432457d8b02 0x27b458048cb9196 0xc8258bc15506da))) (q (q (w 0x347c6a44b3583ea 0xa9c0d54b398356 0x25042b98768854f 0x2d6628b892c9677) (w 0x1725afc0ed10b5 0xf40934b678032 0x2e26042812696e3 0x14543708733087d)) (q (w 0x12a42aa84790762 0x1d3c2be8381094e 0x1b1c361895913ee 0x3b4262895312ba) (w 0x10fe17d8c068703 0x1b8617882851a25 0x1e72399c03100b9 0x197a5c6c16102d2)))))) (q (q (q (q (q (w 0x79a5cec2db098a 0xd0c63e41e78386 0x1c643ff4bdf868e 0x218416d88c68e33) (w 0x2f9e0b087ec97cb 0x301e13d84610c35 0x20cc48388b312fd 0x249c28b88e692ff)) (q (w 0xd641108126986b 0x6b404682bc8443 0x3be077869e9873 0x1faa507ca0f05d9) (w 0x14643f54c3f8292 0x85610a81aa98b3 0x1eba63ac1490fd1 0x1043da47758eea))) (q (q (w 0x5240a9879c993b 0x29f653e88c2996f 0x9ba5c8cb91103d 0x1e7a137c1a50352) (w 0x6aa54bccb7152e 0x10c40f4cb78b0e 0x1fca660c8c90f7a 0x5243c44cc5828a)) (q (w 0x342642288188f13 0x34ee3ec81671145 0x35260aa814f0f91 0x35960aa81670f81) (w 0x35a60a781490f7d 0x35a43e0815b0fc1 0x35b648481aa9ad3 0x35c63e584d5118d)))) (q (q (q (w 0x223a471c8e30355 0x1ec40d54d7389aa 0x1efc0b2879c8f63 0x86c5db4d539aa6) (w 0x13544994d759416 0x35cc3e34d778fbe 0x24b429287fa9ae7 0x1f7c26388dc9af3)) (q (w 0x35ee1348d6c91bb 0x35fe0a981650f81 0x35fc3cf814f0f35 0xb061608bd29aff) (w 0x360e3ec815b0ff5 0x49409584990111 0x145c57e89529b0b 0x361e05682ca95fb))) (q (q (w 0xdfa6c4c68d19fd 0x31c26c5c18504d2 0x17c43fd4d8d869a 0x10a460f87689b1f) (w 0x2c0a6c8ca530452 0x1d643658093172a 0x32f42ac874f13fa 0x32f25cac5111b22)) (q (w 0x1da25cacb95029e 0x8a4254839b153e 0x24c2aa874f13fa 0x364665e8a53172a) (w 0x53c34688ad1039 0x24b2456cb951b22 0x22b64568b958be2 0x36461a7834d11c5))))) (q (q (q (q (w 0x12c43d8afd1171 0x131c0a788ad0ece 0x1041c047678126 0x17c449588e91116) (w 0x53c45687670822 0x1a243468093098e 0x11dc4fc89528703 0x22b62b98b2a8ecf)) (q (w 0xa244568c0b16ad 0xe04114868d0ed2 0x160c68f8d8695fb 0x2cac0808b629657) (w 0x38449e895c9657 0x2cac1778d1d16c6 0x294c3b483e7183a 0x127c0a780b30452))) (q (q (w 0x2bf41c08093098e 0x23a449d89288703 0xe042f8893b925a 0x24c263814f15fa) (w 0x2b416643818d12 0x8a424f89410372 0xe061c082f50166 0x362a49eca670b95)) (q (w 0x8a43b44afd869e 0x1eb407687a49657 0x25025abc1330082 0x345c5b64c0b8452) (w 0x266c68e4b6d834a 0xd3c5e2499b975a 0x347e3948a529a2f 0x332c5f583e90d69)))) (q (q (q (w 0x31142788c490d5e 0x1da2357c58b074e 0x24aa665c2291a3e 0x250268fc9250bd6) (w 0x34665c2291996 0x69456043818702 0x296419e84549583 0x347462844558506)) (q (w 0x16142cc4a5996c6 0x361e394857896c7 0x173a6c5c3a70971 0xe9c4c84d9383fe) (w 0x3296652887e9b2b 0xab26cbc1850251 0xe0465e42ad8582 0xe062f688188583))) (q (q (w 0x1f5a577c4b115dd 0x17c43ec4d998bee 0xdfa6cec2c11b37 0x9526cfc1811a2e) (w 0x6ac1fe838f0dc2 0x161c2b98a670bd2 0x114134865284ab 0x9541118d7507d6)) (q (w 0x2cac329c573167e 0xdfa370c68d1b3a 0x2cfc12a8223043e 0x34a464542558ae6) (w 0x322e0d18573167e 0x2caa694c35f06fd 0x6e416680a71916 0x2cfa370cd9d0dc2))))))) (q (q (q (q (q (q (w 0xd341a78d1d196e 0x23a402a8c1e996f 0x36862888517025e 0x197419881cd05d5) (w 0x1e3c4ac88210cb2 0x36842aa87510ea6 0x21146bd82930106 0x241c49589291a42)) (q (w 0x294c496888b1066 0x2b0465b837f0be2 0x1b843468d9b0302 0x73615b83630582) (w 0xa456d80271279 0x2bf40418031024a 0x17c452987b71af6 0x32dc1bf81cd02a6))) (q (q (w 0x1b846cd8ac10302 0xccc42f41cd8582 0x1fec0a482eb8a4a 0x24b4445892b1252) (w 0x1a3437081cd0be2 0xb320e6c2290ed2 0x1b860dc8c8b014e 0x24aa12ac68d04aa)) (q (w 0x217e34688458be2 0x344c06c8083051d 0x131442f4c8b814e 0x60412a8c8b001a) (w 0x1b843294255897a 0x36a329cd9d0d1a 0xe94147801d054a 0x340538d130972)))) (q (q (q (w 0x367425e8845098a 0x1a343298ac1039a 0x3642478a4e851f 0x194e0538d13096e) (w 0x194c00684c51089 0x954346828f0316 0x7360e684bd1b3a 0x2caa12ac0171569)) (q (w 0x7361148941039a 0x6940d1826b1a51 0x7360e68cbc851f 0xb040e682f71b35) (w 0x254c3f841cd8d12 0x34444cd42c1963a 0x194e14488ad16da 0x1b860fa80f715d9))) (q (q (w 0x8a41a08be10ed1 0xdfc49f8b489337 0x88c10f85e515b6 0x11542e58a591ada) (w 0x1da452983eb03fe 0x7342a682290be2 0x34ba22acd9d05ee 0x1da449d8bcd18ae)) (q (w 0x29c00684c50be2 0x68c0d38d41011a 0x734114865308aa 0x367417b885f0ca2) (w 0x17963fa81aa88ab 0x194e1a0818106fd 0x302a06dc48f01b5 0x266c6c7445588aa))))) (q (q (q (q (w 0x1a240e684550292 0x131c46b41cd997a 0x2afc47444558fb2 0x24ee66a88d490bf) (w 0x1fbe3df84c70fdd 0x20cc494838911d1 0x306c2fe85f11166 0x29660b78b4e9337)) (q (w 0xa46ba4abf839a 0x2cfc2c389b70356 0xb2c16682850372 0x2de2576c5730152) (w 0x120c474875904e6 0x1edc1088525122e 0x294c496888b0ff6 0x15cc576800d0be2))) (q (q (w 0x2afc6a9868d039a 0x8a43b482291282 0x348428387b6922f 0x17c4496888b0ff6) (w 0x2d263468507908a 0x2cfc46885d117e1 0xb3425c8597074e 0x328c6b98ccf0152)) (q (w 0x15345a484bd1aee 0x354c0e689170d1a 0x25041148769157e 0x5e45a749178452) (w 0xb1c07f8482957f 0x2bb45e9813d0276 0x2afc1478b2b0ae6 0x1a3448b81cd02f2)))) (q (q (q (w 0x245a147c2291282 0x360a55fc1cd157e 0x17dc4cd4aed8be2 0x15345318ccf15da) (w 0x289c2fd817915ce 0x5e455f828f0d1a 0x73466c8917039a 0x245e0148678851f)) (q (w 0xab21bdc37b051d 0xbd417c82291676 0x7a156cc0b051e 0xf3602d8061079a) (w 0x289c6678b4f0a0d 0xbe417b81cd0a9a 0xab61bd82ad051e 0x841e685f11af5))) (q (q (w 0xbd415681790276 0xa3c17b81cd05de 0xab60f28d0c851f 0xf3a112c2250819) (w 0xadc4d542f78b0a 0xdee1358d7a85f3 0x2d3a1e7c90118e5 0xa0c3cc416d82da)) (q (w 0x13ae2bf84ea881b 0x702033c14900cd 0x15cc31141c18346 0x15fe0ba89ca8a0f) (w 0x234a3ccc32d12e5 0x7fc59548d38292 0x3f414783750642 0x7324b9c1cd051e)))))) (q (q (q (q (q (w 0x7364b9828f1422 0xa3e3d685190f39 0x133a10dc21b0355 0x1a240e644cf81ce) (w 0x25ce2f888f6839b 0x20020e6c68f039a 0x147c3f4499b81ce 0xcf467f49ab90fe)) (q (w 0xcf46384abf867e 0xd344784aed867e 0x2db61a6837e9693 0x1f5a5bcc22319f9) (w 0x2f4a5e6c8d50996 0x13144404c1b8376 0x17e4461487d90fa 0x247a49bc9371232))) (q (q (w 0x35b2645c9270be6 0x33144084ca38bda 0x357265bca970f5e 0xbd617a8d6d0bda) (w 0x6d2662c1430fe5 0x76435741b5834a 0xc4a357c4f1180a 0x33661998cd581c6)) (q (w 0x206237dc51f0df5 0x7a4188496d92da 0x235c26288f699fb 0x21f44474d0d9256) (w 0x7360e6800e90fb 0xdfa688c15315e5 0x17dc0074d2984d6 0x24162f589049a5f)))) (q (q (q (w 0x73438881fd1a71 0xf3a69cc5770d12 0x98c12f82851946 0x1c446808936879f) (w 0xfac49e83fc9947 0xb2411c8937127b 0x97c69c8711079e 0x1c4211cc1cd0d12)) (q (w 0x8e60e6823919c2 0x24921e7c02b047d 0x2b842bc4d398bd6 0x28bc2c18c73050a) (w 0x7340dd829d0592 0x17bc49542398472 0xbd466e87109a83 0x8e41bc82ef039a))) (q (q (w 0x8fc10c83cc85df 0x73451782ee85eb 0x20220e6c23906f2 0x1e9a11ccd491aca) (w 0x46402f416582ca 0x10345d6411980c6 0xbbe1448b370aea 0x172c211821f14cd)) (q (w 0x35760fe83eb047e 0x1cb641888b10e59 0x1a426bbc0f9049d 0x2ce26bdc54d039a) (w 0x90a6c7c3210692 0x7d459c4d9d858e 0x27941cc4b399b1e 0x3dc3f04d8f8742))))) (q (q (q (q (w 0x5943e44da181fa 0x30fe61f880882cb 0x34ae3888d2b126d 0xb42f0805508ad) (w 0x172c11f8423127e 0x1c4449b81fd07d6 0x36060fe8d809b47 0x25046bd854d1b45)) (q (w 0x369623486269b47 0x34741cc8647050a 0x2ac448085e10aee 0x24fc2e585cf0cfe) (w 0x24dc2f68ca3047e 0x368c01380290e22 0x492323c9411af6 0x25645d4490182fe))) (q (q (w 0x2ea63ac87530e2a 0x1564304860512b5 0x316444b495b9752 0x5840aa87e09753) (w 0x5544054c3f987e 0x55440a4c599126 0xf4406a4da7913e 0x19fc13843d181b2)) (q (w 0x169c3ac4da99562 0x11a459245a7848a 0x15dc1cc81ab050a 0x2ac449f85e10bc6) (w 0x24dc65185cb0b9e 0xa401387111286 0x191c48489411af6 0x17cc45046479b46)))) (q (q (q (w 0x35ee6a7800e964b 0x227a6d1c5f3102d 0x1314006489f964a 0x22fe45f800e964b) (w 0x358a12bc2e504ad 0x368c40a4d6383fa 0x5a40b3879a9b47 0x36b60aa8c7e9b57)) (q (w 0x15126d7c0f7187d 0x57c3d34db18f16 0x1f2a5c6cb8d0fd6 0x160c6794db3829a) (w 0x36d607f813e99e7 0x36926dbc1f90645 0x4046294da58c8a 0x25f607f897c98a7))) (q (q (w 0x2ff61c9840317f9 0x2b025b1cb631891 0x29ac5594ac18d52 0x36e60708ab29893) (w 0x186a6ddc3e918a5 0x1982535cab314d6 0xfac35a42f985f2 0x1cc456b8b968cc3)) (q (w 0x174c3964dbd8f16 0x36fe0ae879a8e5b 0x37060ac81630f39 0x29d26dfcdbf0f7d) (w 0x2efa6e1c33b0c5a 0xf0425a4bbf81fe 0x371e48483989b8b 0x159a6e4c2250b95)))))))) (q (q (q (q (q (q (q (w 0x37046df4387870e 0x36fe4b1885c8acf 0x249c46483d711dd 0x266e4cd88ee87af) (w 0x248267ec27319f9 0x372e44a8dc18bde 0xf5c27e885f11cd 0x1e721ebc78f1462)) (q (w 0x13f23cec151028e 0x254c584885f81da 0x1f446ad88109b9b 0x316445d4d5b9afe) (w 0x23d40aa88a098b3 0x373e0aa88969aff 0x203a6e8c1690f69 0x35fc40b4dcf9b9e))) (q (q (w 0x203c0a387f09ba7 0x1f240a188089bab 0x5343df41438fd6 0x10243c585489baf) (w 0x251a2a4cb810ae6 0x1e9a6a6cd4d0122 0xe442a24dd98086 0x374447a4ddb871e)) (q (w 0x1f440b187ae9ba3 0x373c46f4dab9b56 0x15cc2048db09bbb 0x372c4604db19702) (w 0x2d926f0c8951bbf 0x1e2c3988b9708b2 0x24dc5c085730ba2 0x224c19687318a22)))) (q (q (q (w 0x17bc19688a296cb 0x1cc66f08b650e62 0x1cc25b2cdb1126d 0x1cc66f08b650d1e) (w 0x2d9647485ef1171 0x161c1d747318e62 0x2e0460c85491b62 0x1cc649b87311bc2)) (q (w 0x2322333c7010ccd 0x1cc460cc92d0bde 0x378e2f7892c8e63 0x1ea26ebc1471bad) (w 0x3796449880b02a2 0x160c0d3858517e5 0x160e0138a3e834f 0x22643f981471021))) (q (q (w 0x27d40994de7987e 0x24dc33e8b8093eb 0x2262398c7311bc2 0x2f0a0b2cdab02ca) (w 0x224a6d5c573074a 0x268c4514be797ce 0x23dc2f788ba9347 0x1f040ac87e09bd3)) (q (w 0x24da0a1c1431bae 0x202a2a4cde10a92 0x29c25cfc7ed173e 0xc1432940f381e6) (w 0x2fb408b8db694e3 0x17bc4454db78512 0x1cc63988deb90f6 0x37a6f6c5fd001d))))) (q (q (q (q (w 0x36dc3108cad0036 0x31441918d1d1926 0x45c1a18121068e 0xe642b08b2d0e82) (w 0x14ec29f8cf315aa 0x6e6f081fb0a92 0x45e20484011449 0x48624584910755)) (q (w 0x376c6d881170a8a 0x6e3988de10036 0x15cc0d38dab1b79 0x6e6f0801b126e) (w 0x6c45680f705dd 0x6e3988de10a92 0x69e1ca83970a89 0x22fa00dc68b0035))) (q (q (w 0x4842a28731022e 0x6c6ed8de11b62 0x1f840ae879e8037 0x4865f388ba822f) (w 0xbbe3fd816111ed 0xe5647d81551039 0x6c33e8b811bc1 0x1e7408b401b926e)) (q (w 0x152655b88c6822f 0x1bee37d8a990e55 0x1cc61d78d1b17d5 0x22b61898a991041) (w 0x27643a784150aad 0x29fa45fc41909fe 0x2e9416782d104e6 0x1b2c0994a7f8376)))) (q (q (q (w 0x2ade11f800e9533 0xbe66ac82f91009 0x28aa596c1710fd5 0x27e42554b818666) (w 0x2f9e4ee852893f3 0x36ae3628a3109f9 0x232445c8461173d 0x254c6ab48b7916e)) (q (w 0x1040074b9f8266 0x7ec69385ce9aaf 0x36de1ed86b49b63 0x23e26dec031024d) (w 0x14b43984def8d16 0x37c63858c008e63 0x914517ca2f001d 0x1ee26f9c36b1a2a))) (q (q (w 0x76c0da4df584b6 0x108621088c49bef 0x11e623c80771501 0x1a624280691501) (w 0x206c3fe816d0f71 0x12160aa816102d2 0x2152540c141169d 0x37ee11f8df98be2)) (q (w 0x24a46fd82671bf1 0x57c3dc813b004e 0x22940a08a810ffa 0x2be44524df9890a) (w 0x9ac6384dfd8f72 0x304041805b15fa 0x17c44944dff817e 0x9c6fe885590aa)))))) (q (q (q (q (q (w 0x38061808c709bfb 0x3802701c5ef1189 0xc43fe4e01860a 0xd3412a8c709c0b) (w 0x38146ff8125069e 0x24e406f4dff8ffa 0x37f46ff4e05824e 0x54c0a487db0f72)) (q (w 0x5046fc881b029e 0x380a6fcc485114a 0x10141cc8929088e 0x49424c80cd00ca) (w 0xec1a78afd0256 0x380a223c90d04d2 0xf241cc89290886 0x9ac00b80dd00ca))) (q (q (w 0x2434042808318e2 0x36326fec4471c02 0x37f406a8125002e 0x31c26c6c4471c02) (w 0x20c08e8d299a52 0x2db46384dfd9c02 0x37f406a801700a2 0x1ff42238e011b1a)) (q (w 0x206c0a981490f72 0x121445281410272 0x14406a41399bf2 0x14608a811106fe) (w 0x30ec088c4231c05 0xd341bf812f00ae 0x36400b801918e2 0x3804494890d01aa)))) (q (q (q (w 0x44c0418d28888f 0x1467008051088e 0x17ac00781f31245 0x24a41348dfb0be2) (w 0x5243dc87fd00a2 0x1214452814102a6 0x206a028c1391bf2 0x5040288139827a)) (q (w 0x53c09c40519bf2 0x5046fc80510fb6 0x15602a812e80a3 0x14409cc68f11f1) (w 0x1f607e807c888f 0x23e2203c4070b95 0x2b7446244858d0e 0x2b7602888f90bde))) (q (q (w 0x10941d185ed1235 0x14447c890d075e 0x206c0a387fd0abe 0x23e422388a515ba) (w 0x2b764948e0300a2 0x17ac49183dd1c05 0x33c02e4b6d9252 0x2db42774d29825e)) (q (w 0x15ac277840f121a 0x23e44868add0282 0x15ac277803500a2 0x23e4486814115ba) (w 0x100c0884b6d80a2 0x5042b584ef16da 0x23e44868add1252 0x1124701411180a2))))) (q (q (q (q (w 0x14447c89290222 0x894111812e80a3 0x33c03241118bd2 0x15ac277803d024e) (w 0x5445a2881a8807 0x111c45280510f72 0x206c0ae87fd01e2 0x229402887b902a2)) (q (w 0x5b43fe4051888e 0x206c0b187b902b2 0x229402887db029a 0xbc46384051888e) (w 0x2d160fc8d9c888f 0x145c44c851f1659 0x2ac464481aa965b 0x16422b4b6d83f2))) (q (q (w 0x36761b0823e9b1b 0x14026fcc9f30951 0x1b542554dfb88c2 0x31266248c108dab) (w 0x300a584cb090a01 0x9ec4454dfd9922 0x380669f802c9bff 0x314a703c243001d)) (q (w 0x25442e4e098056 0x82c18a4e0b8f92 0x1b5c6df42138426 0x80670482009b7f) (w 0x13f2704c0fd1671 0xd7443f4e0d88c2 0x2e7c43f435d911a 0x29446a642c18582)))) (q (q (q (w 0x294644c88670fa2 0x2e7e048814d13dd 0x2e626a6c14d1a99 0x2f944494b9983f6) (w 0x2a86550831697cb 0x7b61ec872f03d9 0x217c280820707e2 0x1ab43a483170626)) (q (w 0x3b430d87730ee2 0x37842b98936840f 0x168e28f85a287b3 0x2c0a397c1f30fcd) (w 0x51c3f647e7829a 0x30360728c0c9607 0x2dc2707cb99001d 0x145c2aa453f8a7e))) (q (q (w 0x38461a0832096e3 0x297a0f7c1ef109d 0x2624211842507b6 0x297e21e8556909f) (w 0x11ba709c51909fd 0x1baa70ac48b0a0a 0x16dc27f46eb8e2e 0x195c60845b78cea)) (q (w 0x1be404f8c5f1a8e 0x1d1c3b789f70e96 0x130c390471788c2 0x282423b4747897e) (w 0x384a70bc4c70ab2 0x10ec50a4e1381ce 0xf0c61d4437886e 0x7321e1c423084a))))))) (q (q (q (q (q (q (w 0x251c1b441cd8d1a 0x100c2e480628877 0x92e196824a8807 0x15ac1d780190e65) (w 0x1726041853f09de 0x100c13282611ada 0x1edc3ec87fb0892 0x5040a8814d028e)) (q (w 0x4ec40c88a31212 0x35b62f688e48807 0x172622485c90355 0xd6a70cc3e91951) (w 0x2eac058435b8646 0xd6e06c835b058e 0x22226eacdd5112d 0x1d2c38a85eb1ad6))) (q (q (w 0x2b746ea846109f6 0xa845d58627001a 0xd6c1688a7b05e2 0x6ac01583eb0486) (w 0x2b5c1cc84970932 0x10041e18e191592 0x316c1ea86870a22 0x100c2e4813b0892)) (q (w 0x100e2f587f88787 0x15ac2e4c3df09dd 0xf0e2248c5b0786 0x2b763fc81471141) (w 0x21e26b5c4ef0ad5 0xf0a70dc88f05b6 0x2b6a1e1c44915b6 0x172462d4e1d8892)))) (q (q (q (w 0xd746a889f48b93 0x174c3cc435d813e 0x284c42e886f10b6 0x189c51e835d10e2) (w 0xbc41508bab001a 0x12641ad82d114f6 0xebc56b8399092e 0x90c02e81ad0032)) (q (w 0xf543438d3f004a 0x38741e184250736 0x11242b584010a22 0x99c2e481ab18b6) (w 0xbc61328261048a 0xd6e48d85ed1251 0xbc622483fd05e1 0x15ac2968e191591))) (q (q (w 0x1a1c22483db09de 0xd744c982f086bb 0xfac3b442f198b6 0x1ffa178cc5b05e2) (w 0x222a1aec8a7028e 0x22621e1c8e901da 0x252400743db9a92 0x1f40ff8bd68803)) (q (w 0x1e664ef8cd88b93 0x284e25489f31a8d 0x2f5e6a389ed17fd 0x1f1c44680951c2d) (w 0x12a266cc87f1102 0x263c46c4d498836 0x4ca70ec08d1c33 0x27c70c4e1f93f2))))) (q (q (q (q (w 0x173a70cc90d011a 0x19ba710c3eb03fa 0x17ac491466f87ce 0x2c4e58984a69c47) (w 0x31da659c17f1965 0x16402a4c7783fe 0x38960c5806480ab 0x1f5269acd35094d)) (q (w 0x389e40a88f3029e 0x1f44408814d07b5 0x27543d042398472 0xffc20343db86d6) (w 0x2fdc5fd80ac880f 0x10942b28a5a9c53 0x38ae22a88f68acb 0x30ae01b80331855))) (q (q (w 0x64c02f83610641 0xd8607e82ad0276 0x7d407e85851a65 0x38b40e683609c5b) (w 0x1a2c615802d083a 0x161470481ab03ea 0x1c442d0859b16e6 0x28c16382830276)) (q (w 0x3784144857901fa 0x16862f8800e86c3 0x1a142e58a6514cd 0x214c52983fd07d6) (w 0x2b8463b81ff0b42 0x172a1b0c2c706c2 0x101c22743e587ca 0x214e5568810889f)))) (q (q (q (w 0x207c407824d07b5 0xcec40c88111012 0x93640487e1103e 0x379c4d880f71b79) (w 0x34dc33443db8282 0x30ae16180850186 0x22424d84db0cd1 0xb0c1418c2b015a)) (q (w 0x318444c449b86c2 0x7940ef805a9857 0x26c407b8d330062 0x16162c281411bce) (w 0x10ce468843311ed 0x2d14468ca53001d 0x31de0ff8de098c3 0x298a699c1ff0ed1))) (q (q (w 0x15da69bc10101ee 0x1da41f58d931842 0x30865a28c610512 0x18ac12686f512e5) (w 0x10a42038e290cd2 0x2f840708adb1a6e 0x172c2c3808d0642 0xb2126c1ff07d6)) (q (w 0xe9c629824d0636 0x364c11285770b3e 0xa240ff83eb0b96 0x1a2c63082c70586) (w 0x1a345a2800f0d0a 0x115a112cc2106c2 0x108c01680390062 0x8943b4424d927e)))))) (q (q (q (q (q (w 0x24e43344225968a 0xfa41ed82b1034e 0x1614126826d0936 0xb0c1448319068e) (w 0x3dc0a08b450d0a 0x379c4d8803118c2 0x1a341b0868b044a 0x12641008544834f)) (q (w 0x7d469f8405014e 0x2f840958d85024a 0x3dc01881a70642 0x8940a08de71362) (w 0x1a343458685168a 0x31841b082830512 0x7d66c38c04834f 0xf32100ca9d18a1))) (q (q (w 0x1cec47440338066 0x93637687a6844b 0x9b60ea8a7b0355 0x3402141c0950951) (w 0x2a9a158c0a907de 0x245a161c17904ce 0x2b6a18cc027147e 0x109a1b0cacf00b2)) (q (w 0x1e6458e43cd9332 0x12661e6839888af 0x16c224dc6130f41 0x69c16645858b2a) (w 0x165622c84a2859b 0x16c60dd8a4d001d 0x34541b58b8b001d 0x51c09986c30e16)))) (q (q (q (w 0x3dc07e87ed1016 0x224c144832301c2 0x202a309c08d039a 0x16c449b46ed9b66) (w 0x1e6626589ea8b63 0x287c1928c770c25 0xa2446185b115d2 0x184e0fc8d328b63)) (q (w 0x1e86451879d1031 0x22824ccc5eb134d 0x26643ce89a78bd6 0x29c53283ad0f42) (w 0x379c0a18b270892 0x226428c86f493d7 0x1b142d188a90d0e 0x202444b87eb0266))) (q (q (w 0x29ee12185a094cb 0x29ec1b489471031 0x109c49f89eb14ca 0x3dc07e81010052) (w 0xb44309832301c2 0x2fb41928bef0dbe 0x234144819d0852 0x345435085568c27)) (q (w 0x2b3c224800f17b6 0x10a41b582450ae2 0x15c63a7870b004e 0x1e843ce89990759) (w 0x379c0a184491a26 0x204428c85568f3b 0x168c4e7881f0d0e 0x3a2d1c70d0e26))))) (q (q (q (q (w 0x345412287a1959e 0x368440785a306d6 0x15c436181331032 0x2fb419282890f3a) (w 0x3f407b80e10852 0x15c6014893f0202 0x5146f384490f4d 0x15c440487eb14ca)) (q (w 0x3f40808029084e 0x2fb419280e101ee 0x234144819d0852 0x2c120cec613058a) (w 0x109c33c85750966 0x10342c481aa858b 0xb140dc85970c4a 0x2cdc10b802b084e))) (q (q (w 0xa24309819d15d6 0x347450e419d97da 0xa24575821704da 0x3262136c2a903aa) (w 0xb1614486250cf6 0x165c68e820d15c5 0x9b40148427058a 0xb3c16581d50552)) (q (w 0x16c41448bed033a 0x6a464a419d839a 0xa26262855484db 0x2bda154c2cd0591) (w 0x86a162c39108ce 0xc141bf421b8b0e 0x5143d342c984d6 0x51608b87eb1012)))) (q (q (q (w 0xb22165c4111b95 0x61c29f418b8316 0xb362048bfc8593 0xca167c18d05e1) (w 0xe5c16240338346 0x65e0cb86ce858b 0x2db2178c38508f1 0x68c17a438581fa)) (q (w 0x91e1b2824685eb 0xbd21cbc6510c8d 0xd1468e42f584c2 0x2a94402440d8692) (w 0x14fe4e8828888f3 0x2c022b8c9ed1371 0xb7c4b34587845e 0x24fc37784228b47))) (q (q (w 0x184e07387f28b63 0x14a233dccdd001d 0x118434a46cf88c2 0x1e76407881d0ddf) (w 0x2fc21e2c3c50b09 0x1d3431345858ba6 0x35a466287d08ba7 0x251e07288be8e9b)) (q (w 0xb6c4dc89ed1731 0x26662f48b3e92cf 0x40c4f5c021025d 0x88611081288207) (w 0x297250ec34b0e81 0x3a434c86903be 0x255440447638ec6 0x29964078807103e))))))))) (q (q (q (q (q (q (q (q (w 0x202c45c80ed10f5 0x13e28c804e9017 0x229a53dc1d316d5 0x11e440e4395872a) (w 0x2b8e70d885a954b 0x21c445182db1255 0x2bae1318c6a95d3 0x2ffa249c4930c9d)) (q (w 0xcb46a6464f85b6 0x206412d879e95ef 0x2a32532ca651012 0x145c4644a8d8322) (w 0x1fa419d8890960b 0x40c0944b379492 0x22e658288b88207 0x143a378c6f10aad))) (q (q (w 0x1fa582c50d18ae 0x86c2e7407f865a 0xfa46bb421b8b8a 0x17c0bf8b1096d7) (w 0x17ac451405f80c2 0x25dc2ab4b119142 0x14044ee831692ef 0x173a5b6c46104f6)) (q (w 0x9c57087650b2e 0x4ec1588bd10052 0x27cc2554b8b827a 0x29ec13849f3857e) (w 0x4f402c8da903e6 0x17b448f4bed839a 0x2a45f64bef925a 0xff41f58d010eca)))) (q (q (q (w 0x24dc3888acf004e 0x348c4984bed9282 0x22640ae87ae97fb 0x35f25c6cb8d0fe6) (w 0x30862aa8559085a 0x31461888205032d 0x31f205bc3b9016d 0x62a1dcc26104ca)) (q (w 0x6dc6d14c5386e6 0xee45518a3c98af 0x8e41a08d6898c3 0x2a8c62b4c779022) (w 0x9045ef83430772 0x1a3c0a183430772 0x6946304c5798ee 0x31de5f08a3c98c3))) (q (q (w 0x35a43664c5798ae 0x31e2366cc570286 0x31f262bc37f0602 0x314c62b833d067e) (w 0x940304c5384ce 0x291a62bc44918b6 0x314c6f38c571546 0x285a523c1410d9a)) (q (w 0x204c6f38a47059e 0x1b360a086cd18a6 0x1b346308bdf18ed 0x1f840a18b0e948f) (w 0x20243e082e71012 0x15bc375827e961f 0x13ec30a80750b76 0x11843ce8c8509fa))))) (q (q (q (q (w 0x285a03ac81d101e 0x1d440680a71b16 0x276415b858b05c6 0x2074410878d14da) (w 0x9fe0e688090676 0x196c1b386071031 0x1d4271880c89f7 0x2c3c27d82e304fe)) (q (w 0x1c544ec8a6d12b2 0x20843cb878d0f26 0xcec15b858b1512 0x207c3f081cd1012) (w 0x1dfc40d4075903a 0xebc345807504ff 0x14444098ac90a7a 0xb8e4ee8ab280eb))) (q (q (w 0x3a27dc27b0df5 0x201c08b85f10d9a 0x202455284fb14ee 0x1a2c347881d1512) (w 0x2b2440785111032 0xebc3f0853d103e 0x206c03a88051026 0xdfa03ac96d0efe)) (q (w 0x17ac444453d8602 0xaac06b46cd9116 0x35543f442ab81ba 0x3966a8887f01ca) (w 0x224a375cdab0265 0x1eb237dc7ed0656 0x21923cec89702a2 0x51c3fd4a7796be)))) (q (q (q (w 0x1bb44494b0f9032 0x2d7e6a088c68ddb 0x118423b8a330a51 0x28ce562801a8a53) (w 0x1efc3e881610f91 0x2f7e0ac87f2958b 0x314e43387871021 0xc52630c3bd00d1)) (q (w 0xcf44364b85970a 0x23360f288cc90db 0x228c3db81511031 0x118438b885e98ef) (w 0x32163168c1098f3 0x325628d8cb90731 0xc404482af0255 0x32e60e68a029933))) (q (q (w 0x1f5a662c48901ad 0x1f9e46a88170fce 0x23844858d19119d 0x1ef2467c5810af6) (w 0x1bbe3d687bb0dde 0x23e23cec79d101d 0x254a66ec81b12ba 0x23924a2cbff128a)) (q (w 0x3312472c81515fe 0xfac4284cc5891e 0x204c0a387f490a3 0xd47004813913a) (w 0x108a689cadb07be 0x11241678061004a 0x50c6f381411a33 0x348e0e68813028a)))))) (q (q (q (q (q (w 0xb3c0a08c570fd9 0x379c6eb87f5022e 0x45e3f687e106c6 0x1fd63fc85eb0ff5) (w 0x2b4a62bc59715c1 0x165c7104ad3834a 0x1f943fc87f715c2 0x1fb42f885eb0bda)) (q (w 0x17bc3f684270bde 0x1f941f584028fcb 0x100e3fd85ef0fda 0x78e2cd81e317a5) (w 0x7961e981e50b65 0x1c5437c858706d9 0x1284536869487a7 0x19c22c3cbd70e16))) (q (q (w 0x171a2cdc3670c16 0x18243aa460b96f2 0x17ac40c47558c06 0x2f0c2598b3c8fcb) (w 0x27464e88bfe96f3 0x21641c281f90491 0x1ed412d88a08493 0x34ce6e283aa870b)) (q (w 0x12626a6c0f1027d 0x11a424cc3a7188a 0x174c3344c4596fe 0x35462b98a9c8ba7) (w 0x13546aac68d1249 0x4cc01f862e9aef 0x61c6fa88a48c5f 0x51c5c341898312)))) (q (q (q (w 0x1c2419d881b0ba2 0x4043fe8bfd01fa 0x7ec190893101ee 0x2c1c0218420970f) (w 0x1c24570881b14ce 0xc8463780fd0052 0x7bc6a28aed1546 0x35bc2bb81fb06c6)) (q (w 0x1a144b3892e83df 0x28fc5c381ad10e6 0xc7412282730486 0x206c0a381fb047e) (w 0x21ca210c7fd114a 0x4cc0468a051c32 0x17bc38588c50d86 0x9dc4b3c8a506d6))) (q (q (w 0x51c21083250636 0x1ff407088a51036 0x31a213bc0f701fa 0x1a14497431b898a) (w 0x2bb60b58b4e8843 0x24a42f683ef1235 0x1ca446c4d8590aa 0xb6c4ad4d87898a)) (q (w 0x21cc6c38689114a 0x17bc46280511b0a 0x17b448d8685125e 0x36862428d859252) (w 0x368e49185eb1251 0x21546d4c0fd0491 0x2d145ec4dab921a 0x252642a81f91292))))) (q (q (q (q (w 0x146421389471189 0x23ac4ca87fd160e 0x2a74014810101ee 0x206c02888551292) (w 0x24a25a2cda31b56 0x2a742bb868f04ee 0x2d1447c88551292 0xb7c15e42779b46)) (q (w 0x380c39487649293 0x2d1642a80af03fa 0x63447c85250aad 0x231420a80430f72) (w 0x2c746698e190fb6 0x21cc38286ab139e 0x9040f481bb062a 0xccc0a08855047e))) (q (q (w 0x2234498835b01c6 0x24a20c6c81b0ffa 0x1bfc189827312ce 0x21541b1836b0e16) (w 0x259e12280e30666 0x307c47c8d2513cd 0x14445fe852512e2 0x115c362827300f6)) (q (w 0x248c4628e19163a 0x21cc49485eb0bde 0x734639837706e2 0x6341ad8967114a) (w 0x24c40a08855121a 0x22343fe881b01c6 0x155c68388a480f7 0x1c543a7818d86d6)))) (q (q (q (w 0x13fc300874b13b2 0x23ac5fe80e715f6 0x50421183d5183e 0x17ac49182450666) (w 0x23aa1b8c9310ffa 0x384073837799e2 0xbc0f64967921a 0x43c18a84ff0412)) (q (w 0xbe35e87011462 0x50438687510319 0x7b607f8cf0831b 0x24340c6802f11d6) (w 0x259c20881410452 0x2ff2017c8551246 0x1643dc802f03da 0x17ac49183710852))) (q (q (w 0x1ff4199890d048a 0x259c491402f9262 0x96c14d81ed8bd6 0x5f40bd88a50f72) (w 0x30dc0c6417b8282 0x1d5437f87010f1a 0x14940f68141062a 0x8fc0f4817b11f2)) (q (w 0xccc42a8929005e 0x1ec498888d0ffa 0x1ee2f78928805f 0x132c141417b918a) (w 0xbe017817a831b 0x4f20f6c3030569 0x13bc6df4209968a 0x14446f9868b0ad6))))))) (q (q (q (q (q (q (w 0x19d448d84490c76 0x180c2f689230f72 0xda448685eb04b6 0x2a0a141c929114a) (w 0xb841288007011e 0x206c3ed87b90266 0xbc0b88183030e 0xc3c48588b5106a)) (q (w 0x23c141817a811f 0x1c2c3c683690396 0xc5438286ff0d56 0x1a3c452829b065a) (w 0x2f04475408f8cd6 0x4ca128c5110a2e 0x2bb410442839c32 0x1b2c141881b02de))) (q (q (w 0x21cc12885570eb2 0x25da141c929039a 0xa0c3fe83330a4a 0x17ac49185ed1236) (w 0x21546378929087a 0xd8c0bd808f11f2 0x17ac67089228507 0x388a141c8550506)) (q (w 0x23ac07c890d19e2 0xb8629285170ffa 0x1ff2141c2831251 0xb843aa425184a2) (w 0x229414d832d1252 0x23c47c817b0506 0x7b604181ec8507 0x388c1418da11261)))) (q (q (q (w 0xbec223429b9252 0x21546268c6e85c3 0x21cc1708ba485f7 0x234049809f0fb6) (w 0x3584638409390aa 0x7ec047888c85c3 0x21ca047c85503d2 0xc0e04f80930dc6)) (q (w 0xdc6098885519ba 0x2e92150c2a11409 0x135421044478146 0x13be01584268843) (w 0x2232210c4210fb5 0x14442a8b9917fe 0x109446246bd85b6 0xdaa217c429085e))) (q (q (w 0x1d3c2ab82fb1496 0x14643a589d90e2a 0xf541f388eb1c26 0x14442a82431a5a) (w 0x5ec082830f048a 0x1d0c59141059b46 0x1b5c4ad42fb9802 0x28fc3428929125e)) (q (w 0xbec498835b0842 0x24a217dc85500a2 0x22940e6816f0412 0xf541f388eb05f6) (w 0x91442a82431a5a 0x4143fe8aed1b46 0x5ec028829b03d2 0x7f408287fc8413))))) (q (q (q (q (w 0x36ac4468da315da 0x6b4570410590aa 0x1ff40b788a513de 0x2314158896710e6) (w 0x23408287db00f6 0x3846d1813f0276 0x9146d5888d0412 0x2154670805110aa)) (q (w 0xf4c39f41059b46 0xa0c6c289308413 0x231467888eb01da 0x2a8c0f4888d00f6) (w 0x14442a890d047e 0x1ee6d181051036 0x1ee03d8acf10a9 0x243466e83711c39))) (q (q (w 0x41440d854d00a2 0x17b448d85ef118a 0x24c4fd42839252 0xe9c3dc88d904c2) (w 0xa0c217843d0736 0x41440d805110aa 0x246c2f788c500f6 0x2a62141c9290bda)) (q (w 0x23643cb82610126 0x153c330829f0f72 0x180421a8439087a 0x14448588b50852) (w 0x24c403d81051036 0xa0c6c3892f0d0a 0x246c42a85ef118a 0x942049c9290bda)))) (q (q (q (w 0x206c02886f50a4a 0x24bc3428931020a 0x17bc46282831b0e 0x24c49485ed1236) (w 0x362c18188d88127 0xa0c25e8093011a 0x17bc2f688c51236 0x41440d88551252)) (q (w 0x23ac1f3867e8127 0x8742ad888d01da 0x1ec082881b10aa 0xb8203dc09301c2) (w 0x7ec2ad83230546 0x1ec04980e110aa 0x2234076837680f7 0x41440d890d00f6))) (q (q (w 0x1ee0bd809301c2 0x1d3c2548c430ab1 0x24e36386c313ee 0x273c29084370ab1) (w 0x3004196871315e2 0x1ee03d8da2820b 0x23120bdc441163d 0x24a446c85ef0e52)) (q (w 0x1212128c9291c46 0x1ec6f7428380f6 0x4e603d81388537 0x1c2c07686c3168d) (w 0x30043dc87db1036 0x6240c3818302e2 0x1ec47c8051005e 0x90a017c931111a)))))) (q (q (q (q (q (w 0x33c458380e1011e 0x14442a890d153e 0x127c60e807b11f2 0x17bc462893104a2) (w 0x4ec40d41879252 0x21520c4c0e101da 0x30e409e429f947e 0x27a44cf881b0486)) (q (w 0x1af416d870b0d86 0x624047829f10e6 0x22940c388eb005e 0x23e402889310272) (w 0x2234128885500f6 0x1a1c494829b125e 0x206a017c07b11f2 0x6b41388b01136a))) (q (q (w 0x2a8c4ca8d61155e 0x1af416d870b13d2 0x23e4439868b125e 0x24c413b825100f6) (w 0x215414181ef114a 0x8f45d24051805e 0x7ec13b80510376 0x215401782831ade)) (q (w 0x2a8c1228b8680a3 0x7bc6b788a500a2 0x368c42a802f0506 0x27f46a4402f86b6) (w 0x1ee230820680a3 0x2c440e683ef107d 0x4e665c808f839a 0x61e2f8808f1359)))) (q (q (q (w 0x6263e585ef0fb1 0x7be24b848b0c4d 0x1f5c3ea87290f95 0x1f642f585ed0bde) (w 0x9466cd87c2847b 0xe6c13bcc8d005d 0x154425084fc8507 0x92e28b824a8537)) (q (w 0xa7e28985151429 0x110c1e6803d1309 0xb864c48a388547 0x35941b18b4f1589) (w 0xc4217dc1410fa2 0x8ae13d8c3d0456 0x942181cb5d005d 0x946156805b04ce))) (q (q (w 0xe944c2844f1379 0x1f7a156c7cb0b3e 0x6b451583330d12 0xbc13d8ac7055a) (w 0x3662156c1cd0f8a 0x15dc16187c30b9e 0x9c0708993055a 0x3f43e3813d011a)) (q (w 0x94609d802104a2 0x1f542fd87650f85 0xab609d8027039a 0x2b1c50589bd0f95) (w 0x9c4c98251055a 0x5043df8d690276 0x9463e882fb0f92 0x23ea156c667005d))))) (q (q (q (q (w 0xd6e40e87bb02a6 0x21c21b8ca690849 0x15521bbc7d9012a 0x3412147caf3051e) (w 0x8921e9c7d1012a 0x89647b83770d42 0xa9a1bbc0910479 0x18a401742a78b12)) (q (w 0xdde1bb87cc8843 0xc7413984d70485 0x73443a8d45157e 0x10be36386a71a3e) (w 0x347a21ac3a715e9 0x23ea217c42f03f6 0x1ffc1ae81490d1e 0x1e419b869c86bb))) (q (q (w 0xdac16b82d308c2 0x1c2c45382bf0956 0x1b0c21786a713ee 0x27c5b089f50d8e) (w 0x109c43a81ad0736 0xd7447687ff0486 0x3dc014831911b6 0x3f421a881d0202)) (q (w 0xc3c0708837121e 0x1e648e823f048a 0xefc1908aaf19fd 0x51203cc0791562) (w 0x224c0a088131a32 0x228c6f381430bde 0xcde5818892861f 0x10be2018147061d)))) (q (q (q (w 0x1443a744358efe 0x1e3c2db4051813e 0xbec3e444399462 0x9946d683b885f7) (w 0xa45c443b984c2 0x201a227c025195e 0x1216404881f1376 0x1e6a250c5f51241)) (q (w 0x1f0226bc79f029a 0x58e26b816302a2 0x135e076832d0625 0x72c13d82d318a1) (w 0x106c20a8b148397 0x15463078c028a43 0xc5a2c4ca2d005d 0x334440e459f9452))) (q (q (w 0x11b6236802e8b6f 0xba142c285005d 0x190c0174287850e 0x1896312802e8beb) (w 0xba311c623005d 0x15cc01746278c4e 0x18a630786488ae7 0x1932321c60f0c95)) (q (w 0x183c2bc46498c1e 0x187e30f802e8af3 0xba310c621005d 0x183c146461d8c3a) (w 0x11ce3078472851b 0xba322c645005d 0x11a4017445b88b6 0x11ae235802e88d3)))))))) (q (q (q (q (q (q (q (w 0x11d2238c60f08e1 0x183c14844758c1e 0x1906320802e8523 0x15da325c60f0e11) (w 0x2ed401745778c1e 0x19863078bb08c9b 0xba333cbbb005d 0x1504017469d92c2)) (q (w 0x1af63c5802e8a83 0xba371c791005d 0x183c5f54709976e 0x1dfe49a802e8e87) (w 0xba3c5cc17005d 0x183c272471f8e3e 0x146e28d802e89cb 0xba3c8c60f1839))) (q (q (w 0x183c0df479b96de 0x1ee63078bf4837f 0xba3e1c987005d 0x183c5f447c59392) (w 0x1f463078b828f9b 0xba3eac60f18f5 0x33bc01747db975a 0x204e3078d208ffb)) (q (w 0xba40dcc13005d 0xbdc0174835967a 0x20fe6af802e85ef 0xba42acbdd005d) (w 0x1b4c017487396ea 0x22365de802e8da7 0xba241c483005d 0x331c01748a59416)))) (q (q (q (w 0x20ae415802e916b 0xba462cb3b005d 0x183c35748d99aea 0x141e283802e8d5f) (w 0xba0dac60f0369 0x183c16648db9b4a 0x23ae3078ac0859b 0xba47cc60f1b75)) (q (w 0x262c017401b8036 0x152630785489217 0x37f2486c60f1bed 0x183c66c491b8c1e) (w 0x24a6647802e9247 0x308a2e4c60f0b91 0x674017492f8c1e 0x24c63078d66833b))) (q (q (w 0x311a49ac60f17b1 0x183c0fa49618c1e 0x9b6307826c83eb 0xba4b3c60f1609) (w 0x21b401749779466 0x261e64a802e90db 0x233a4c5cd51005d 0x2de401748cf8c1e)) (q (w 0x174e2e9802e932b 0x34b24decc45005d 0x183c39849c98c1e 0x7be0f7802e8e63) (w 0xba1e9c60f07a5 0xf640174435886a 0xf663d187a6805f 0x23da307c9a31115))))) (q (q (q (q (w 0xdd442c47a38bde 0x370a1bac0fd0276 0x2914124485985b6 0x3f44db87d108da) (w 0x29545588270940b 0xc841a3816d06ea 0xdd46ce81f901fa 0x3f40fc83210646)) (q (w 0x238c02787d29417 0x92448889c518fe 0x1a1459384031562 0xc945058a1d0692) (w 0xdd419083bf140a 0x288c05280fd03f2 0xccc27c8314809f 0x6aa1a4c0e70a3e))) (q (q (w 0x1caa132c26504c2 0x263c50d437597ce 0x15842a544f9913a 0x143428785cb0916) (w 0x1fac395889707da 0x7f402788791152 0xfb408d850c8a97 0x10c439488928237)) (q (w 0x46c44b8b2d0aae 0x5b40b887a71132 0x7f445481350a96 0x3845c087ea8237) (w 0x1c0408d813b169e 0xafc37b86f3139e 0x22a413d84f9011a 0x2b840d6804f10f2)))) (q (q (q (w 0x4d62b98d628237 0x26b408dcb110236 0x13e641e889e8863 0x4ec0148ac71435) (w 0x10c6218814109f2 0x155227cc1590805 0x2b1a2a5caf10b4e 0x27a46a343cf879e)) (q (w 0x131447645618e16 0x1b42ab45a791be 0x229c3ff8519099e 0x223c487883711f6) (w 0x227650487828fa7 0x1ffa431c86311cd 0x21ea44fc8fb021a 0x52440b48e38bde))) (q (q (w 0x5dc6df49118ff2 0x47402d417d82fa 0x28160668c14938b 0x35aa505c21d06b1) (w 0x641d7803d00a6 0x180e301867080a7 0x2fca50ec3d50f85 0x15cc6b74a239ade)) (q (w 0x1fa40b088809453 0x227c4764a2d90f2 0x184e30988de913f 0x196a519c0e711d9) (w 0x1ffa51cc2db16ee 0x1b9c15c4a339466 0x59c5ef42b98576 0x1b9c67c88988dcf)))))) (q (q (q (q (q (w 0x33840de46e785f6 0x28d423b4a45834a 0x52446f447788c2 0x1a246f34a358fe2) (w 0x339c0d54a4b8d0e 0x4a4152828c9507 0x1154112431f863e 0x2a6604a8d4688ab)) (q (w 0x2a8e61e8a79180d 0x1fea55fcc811909 0x432560c88b099e 0x15541e94ac585c6) (w 0x1d721e9c73d139e 0xb6c1b4475d88c2 0x24ec2f58e2a95f7 0xdac38589fd0952))) (q (q (w 0x1cfc03788469607 0x99c670406f8952 0x2cdc56588a8960b 0x2c1e28f8e0c9597) (w 0x189229fc53f15f5 0x13144ad4b1f84e6 0x33cc4824b2785b6 0x23e423a49059212)) (q (w 0x28f2484c411033a 0x25b465f8a3f03fa 0x2c260768b08965b 0x26f259dc3eb1a9d) (w 0x7d62c581f505d2 0x1da2174cb0912a5 0xac1f58711147e 0xa40934b09884e)))) (q (q (q (w 0xba44404b3d804a 0x60c59e4b4591be 0x26be48289ae968f 0x14164828505174d) (w 0x38407c84351c3d 0x73422c85050a1a 0x141600683e90736 0x2d760078d2f1939)) (q (w 0xfa40468b7d0265 0x2dbc5b58d2296df 0x12ac39f86cb120a 0x141423883910916) (w 0x2cb422c808d001a 0x11c658484b30736 0xb02282c17f1b79 0x4cc0708505033a))) (q (q (w 0x11245a54b6b8822 0x28fc6978d7e9697 0x2cf42828027114a 0x1b2c5b58141086a) (w 0x2dae0e684ab0e7e 0x2daa5b7c1551145 0xe6c22c800d1696 0x11d42478c970dd2)) (q (w 0x2dae2378391075a 0x1ed25bac4ab0019 0x1040474b778bd6 0x1a1c3e18b7702a2) (w 0x50421a8c77167a 0x8c51f4b77839a 0x3840078183024e 0x27e40998b570582))))) (q (q (q (q (w 0x1164484800d16ee 0x123c1c98475192e 0x290c2d0418388de 0xb04684800e8583) (w 0x60c1c88a691486 0x11bc1c883ad16d6 0xe6c596808d08e2 0x60e58484b3015a)) (q (w 0xb065658b3710f1 0x249447a84c51625 0x2b2e6b688e888e3 0x1bd2584c1830161) (w 0x1f3a589cb4501ca 0x2a6a596c80f029e 0x2c2259bcb090966 0x90a4c0c3e91302))) (q (q (w 0x2cdc51e4b4589de 0x3294174886296af 0x30240e14b139626 0x379a3e8c7d10387) (w 0x70c3e88b1315f2 0xf5401580290a0a 0x10942148a69084e 0x60c22c808d0156)) (q (w 0x123c59b857916ae 0x12bc25986610916 0x35ea0e1c9811612 0x70c60284b3168a) (w 0x70e59b85791612 0xf2c27886210645 0x162c21389bd0056 0x12bc3888af5084a)))) (q (q (q (w 0x2c2425981c3166e 0x5fc5b38ad68647 0x24144c489af0062 0x218c17486cc8c43) (w 0xc8c22c842707aa 0x2d5c59b8981011a 0x31ca191cb090966 0x13bc59e823f0106)) (q (w 0x32dc5ae8905084e 0x2d5c59b89891362 0x2c2425981c308d2 0x60c19181410156) (w 0x2c242598425120a 0x18841ef85468fa3 0x1a242a24547935e 0x151c21389b107be))) (q (q (w 0x70c23489810fa2 0x60c0558b090966 0x2a6c3b441c38646 0x1d92191cb090966) (w 0x11a42bc868b0d5e 0x109c212802b13ce 0x12cc0e183231536 0x60e48281831612)) (q (w 0x70e0c184b315bd 0x70c191c97d08e9 0x24140c189e70916 0xa2c2cb87da8387) (w 0x9c48b8ad30486 0x4ec07e8bd1154e 0x1a3c343868b0ad2 0x70c23481830892))))))) (q (q (q (q (q (q (w 0x60a0e1c90513ce 0x1da22a2c56917a2 0x151420e83ad0f86 0x70c22084450d0e) (w 0x70e48289e708d2 0xc8e0c180a50645 0x151605784b317a1 0x60c0e185690646)) (q (w 0x70e48289e70916 0x109409d84b31681 0x70e0e1818315b6 0x11bc1c88a430ed1) (w 0x70c05483fd04f2 0xc643b442798306 0xeb409d84750f86 0x15a45e8897d083a))) (q (q (w 0x122c22084450d0e 0x32191c90513ce 0x33d22a3c1830152 0x9e2310c2410376) (w 0x60c0e180a90646 0x9e6310823e8387 0xc8e4828ba708dd 0xe441c98d8d1485)) (q (w 0xc6409d82790646 0x9e60c180a90386 0x2f6c7158ac111d1 0x22a2310c36b1a2a) (w 0x228445188790b0a 0x9e43b445859132 0x156419588808fa3 0x27f438a874f0c42)))) (q (q (q (w 0x333409c84a50e7e 0x109c3e1839b0d0a 0xfac68084750806 0x116404687d119e2) (w 0x10a413c800f0a8e 0x1b9c22180a91212 0x28c0e681c302da 0x1f4209cc9050306)) (q (w 0xa40138475114a 0x2a409c80ff122e 0x3fc19141398306 0x70c09c8a6908de) (w 0x129209cc1830152 0x1da2191c5591412 0x4e613c813907fa 0x23da13cc503192d))) (q (q (w 0xfac252c8f50bd6 0x4e405745038386 0xf3c6c6813a8a8f 0x13c62788c090796) (w 0x258c28886f10579 0x2245578c6d025a 0x9c40c980130616 0xf3c558813b15a6)) (q (w 0xb8446284690852 0x15e430e8469137a 0x28dc0fa81ad09e2 0x70c04687110b16) (w 0x24140c184af0272 0xa41ef80250056 0x4e4057850307d6 0xb862f588f483eb))))) (q (q (q (q (w 0x2312185c89f111d 0x28dc278837d047e 0xf7c015813b0e22 0x198409c81c30052) (w 0x151c1f484af0966 0xdc21efc18303ea 0xf7c014813b02f2 0x12cc0c181f50386)) (q (w 0x3a0fac3eb0a8e 0xf7e01587651676 0xe6c2cb8b1f13e5 0x4c1b884f1835a) (w 0xac24684590486 0x4ec0b983df0ed2 0x4e400681c3011a 0x294014846f08ea))) (q (q (w 0xfa41f5818303ea 0xdc64828b2f03eb 0x2341cd84b316e9 0x3fc1b843df88b2) (w 0x1a1461a43718306 0x11c647a84710aae 0x24b4431819f11ed 0x131458a419f8d0a)) (q (w 0x2bb46d4830b11ee 0x10a423885eb033e 0x116404687690846 0xe6c0fa81c30306) (w 0x12cc1b880af001a 0x27f43a787391462 0x67e482813907be 0x6f45e986850f85)))) (q (q (q (w 0x1b8c6c9828b034a 0xe4c452857303fa 0xe441d6819f0387 0x4e4259847508de) (w 0x7d4213837103ea 0x50409c8544833f 0x2f420fac183033e 0x13c4121430b8282)) (q (w 0x70c09d80270ed2 0x123418583ad083a 0x23423a846f0722 0x294006814108b2) (w 0x67c31b818303ea 0x50457341c38272 0xc2e0c1819f03eb 0x60c18581c31865))) (q (q (w 0x1c420c1c19f0282 0x367a0cfc18316fe 0x99c120805b03ae 0x7c44e380230302) (w 0x7f40cf41c3920a 0x60c0e68b7f0eca 0x12c426e8990833f 0x67e0cf830b920a)) (q (w 0x2502038c18300e1 0x2ac0c18b7f033e 0x37221b8c1cd0162 0xc2c1b843ad8046) (w 0xdc60e680ab0162 0xd4c6148bd50c4d 0xf7e0e6801b0206 0x10141358bc50205)))))) (q (q (q (q (w 0xe457e805d00b6 0x16e48280f701f2 0x103c1a9834f0bcd 0x15e45b1440f8206) (w 0xf96013840907ca 0x11400781b715c1 0xd4c1a7860b1a3a 0xf94081840f069a)) (q (w 0xa401c83df126e 0x114c07b802701f2 0x138c274818100b6 0x16e482896509ba) (w 0x31ac1318ce11bc1 0xd341a781ab07bf 0x259401c8181024a 0x9ac71243e5920a))) (q (q (w 0xd341a781ab07ca 0xe402d81251c0a 0x30c06580c912ca 0x6040588aef095e) (w 0x24141b881cd0156 0xdc402287768073 0x2ac00b81d703ba 0x241468b405b839a)) (q (w 0x14dc31482b48193 0x6a065c77f0522 0x1f3406543e588e6 0x1a3c6ed40cb839a) (w 0x1a344bb80cb0d12 0x741c883c7004a 0xc40c08129024a 0x49401b80230356)))) (q (q (q (w 0x2c4063805b0192 0xdc40e680ab0302 0x271a01bc9050072 0x60401b80df15ca) (w 0x241401c81cd0156 0x97c57e8c6a806f 0x2baa02dc18106fe 0xdfc02d81ab0316)) (q (w 0x20c06083710302 0x24140e680ab006e 0x3241b883de80b7 0x32408e8ab500b6) (w 0x60401b80bf00b6 0x31aa01bc1cd0156 0x5c0eb81dd0476 0x32408989c701be))) (q (q (w 0x24140138181069e 0x62c575837e80b7 0x40a065c181060a 0x33b4041801d1bb6) (w 0x271c0d5868f0d12 0x24140c0823f04be 0xdc402d80cb18d6 0xdc07c80f7004e)) (w 0xf7e0e680ab0072 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134342),(6,1753174),(7,1425454),(9,12215115830),(10,18611220377559431438428876180721778719),(13,995415378846400626),(23,15235399794),(25,792728652911673489),(27,869281600038453399),(28,977387232615964823),(34,113260302041135),(39,118210050777247),(40,13023797680640209903647),(41,564568665895151981096003018889),(42,66498631664601462463430801),(45,534852363772288911812334936217),(47,62871485216827957417484428),(51,2535548817783202240660741470543901),(52,2028471240184721324206693776793606),(54,58654213782778251633642296189116481565),(55,579410947757369242907366965270),(56,972895730905194647),(57,9298217483321558556817),(58,1013431425616298014),(60,9150517408498885935224),(61,19109802617489906722472713629464903711),(62,129205167079583),(63,37782916774043986778521632),(69,534854176828936409132123234440),(71,127005874454574),(73,86748064946293707244830742),(90,14352026281799475060742),(91,25942769225122153660669548427196984680334556897306),(92,123615100291544634567647238),(100,106115557032093),(101,62266801000135503666978969),(109,65289853522526062416937096),(114,8043618172539943247899),(119,122407096840672632358789126),(121,968376734893449369),(122,106115086680118),(129,544759510679549847462653173908),(130,528139004677211781937263213393462801203217),(132,1040432130981044275),(134,12765583798204147130397),(136,76171071383316655280201876),(139,5829873731719403937820),(140,7674696811760307019912),(141,5111739213405217934749683587407904),(144,8265069192108703334433),(154,1135036314217209970),(155,87971601817750),(156,116012369764503),(161,864778000343957537),(162,864778000343892001),(177,711652313672458273),(178,1008911879848984609),(182,10671595665),(189,1058469621383405766),(190,9150598470542459920441),(193,14161666199),(195,105565398114368),(196,13825671192),(197,869298093518168209),(198,12618117929805699014681),(203,32040223802814887383883816),(204,34456821090472030252523526),(205,14698537161),(206,102816619053134),(207,7933032302932590272663),(208,14905419600110310195234),(211,1121499123834839191),(217,10847144907794660253702),(218,6863017558368448749683),(223,8486340044054076768371),(224,1035927981665935533),(225,7121231436405458280593),(226,1589834447854518322),(229,427413762655321143917864083924467887513646),(230,1581239),(232,125732122414916735919767560),(240,123709487833241),(241,1117019716349010086),(242,16644907145),(243,574473698252265859756737241224),(246,75264635128894884081279129),(247,121510330515570),(250,14698143777),(251,1139539913509134509),(256,1135036313881764010),(259,19109802617489906538005272892369387551),(260,103668599058188042988945439),(262,102816284008621),(263,14020088496554242416693),(264,1135036313882026191),(265,1414190210337841178),(266,1026919682966642856),(269,1058470170803470504),(272,5111711971772808855189187672096916),(274,37222805897928568520630582733133504544),(277,6369444173129812637842476311650351),(278,86742825904327641916506138),(279,401447),(284,1008911880251703329),(286,14429650968),(291,284361177655804617240852458975203837999482091549876258),(292,1026923531123024026),(293,309514329630111447007919161370),(294,927847086018789407),(295,8412701696994047139994),(296,67707778701016043375304728),(298,7121204408760111603852),(299,11806461178465904492561),(302,117269494144196338226946082),(306,1026919682966675601),(310,9334894774494520754291),(311,99517682008208),(314,1117019716348928166),(315,1058472919313989746),(316,121510397894859),(319,10604134430),(320,11806208971389213605905),(321,1058472917166080071),(322,100617462112370),(323,102816485367922),(324,12987052816778924843040),(326,100067639189619),(327,871575679870109442291643645984),(328,102266796662899),(330,1121523315976298665),(333,856683826994317094600625569815),(334,1117019716348993711),(335,117269494288334069109948482),(336,8523229028602338467990),(337,7637875372410832879761),(339,134702188298408),(340,1121499123901980838),(341,7969808679346279465096),(342,1032479775902164654429017956383),(344,8670902060383414247575),(348,767611684168065468537604784168),(352,1135012671697158205),(353,106114617434257),(354,1139531116678127770),(356,8301958157414907936913),(357,1917007),(358,1067473522573025395),(359,8412728721339046895761),(368,128657893761120),(369,12802558334100885135386),(372,27506087995559712257204246),(373,309521584070576445756839034909),(375,1008892085954682913),(376,247616118444883924500303011846),(378,788225053284302993),(379,1049459124130234482),(380,963870386419859479),(381,1008911879848075288),(385,1017933926738837618),(389,977399330532171927),(391,864778000343236641),(396,963884131993116827),(397,106390084357094681826557981),(399,544750443698991235197847158899),(401,240186967199498103152342990870),(410,1139539912234213546),(411,7600923335263932129311),(420,940939013525403961419945697309),(429,9150593953747551846433),(430,1116978477548183583),(432,932341340938920081),(440,113812406780055),(441,869298644481982494),(442,37782326473739374294351901),(443,83566574952471),(445,869293696008462448),(448,10604044318),(449,32040223946947669793529928),(450,8633940996796946661425),(451,3911169165216524156934),(452,1282437145588709876344517400990511179273355296),(454,14794739153262386675778),(458,9150593972440189042721),(459,126456119107681),(462,122407096840658888262115334),(463,12027736546106405347334),(469,8486475169637500305608),(470,138554237337741),(471,1026944424931295389),(476,475423383278404302773246763041),(479,102816485294234),(481,981886980864598043),(482,15637995687),(486,13893214406),(487,1040449725315547311),(488,55616786528941771532173456),(489,583961764442307558823894739001171610361888),(491,8458388797232750554108603306311706),(492,9150449851753615007760),(493,67707963330605609383002145),(495,869281600038428816),(498,8154442783510117376206),(503,129208119910575),(507,8276139231400080858977336694308914),(508,10670530583),(510,15772287183),(512,1058448728715903022),(513,1277980),(515,129206643695786),(518,1139535512979595432),(528,124258908258418),(535,864778000342982687),(536,623986766647005420521886580791),(537,123159127916625),(538,864778000343646241),(539,117269494288329120636485649),(540,126035128862779262621941786),(541,19647258430245742634549270),(543,65288746528717261354746001),(547,8523224525002308313241),(551,4624946529148891009929788924305553),(554,304929226564932314730192919290513839546400),(555,37781108803955435071840278),(557,1139545409791606890),(562,12470512453668838203410),(564,118211795902578),(565,120410819158130),(566,120410953375858),(569,119860996235379),(571,34760011924706101771321366),(572,7084369466306188484638),(576,4612122915974116933661),(577,1017933376915914866),(578,792357794553666578273781809182),(585,1135043461982658740),(588,8523364152535823220838),(589,940872213031940002235445379123),(590,73752592536779443454320793),(592,15704391759),(594,15705309280),(598,1026940026482221263),(608,122408203798455938494070850),(615,29319808829438023770046493),(619,94905288935630121780789279),(624,1121520016703504534),(626,9187460451637516640371),(629,277331515939597768003812868140),(631,13893157035),(634,1008925627905581208),(636,85766269313049),(637,37783396492986988307603485),(642,8117274542246364086417),(643,1099007517198532722),(653,1058472920589443186),(656,3579064714900919287830),(660,284754017687192385712879280150),(665,1139536064883155144),(666,1026942225773822109),(668,4612208486017445355549),(670,7121289988699447361689),(671,299610809352780439751368302624),(672,9335020892325443477618),(673,1139536064882999453),(676,9298276019114752237646),(677,3549661868815204458824508392079386),(680,6936818044912748806259),(685,1058449279075868826),(688,11843327641718031310870),(690,977394931881746576),(691,702645114417717281),(695,194620672491619),(696,11843354666614263267366),(697,129208120270962),(698,15705358563),(699,15436898419),(700,15705333875),(702,206716307021912),(703,118210453299353),(705,127005875363995),(706,5111746643765536790660413816832029),(707,3579439765654531617179110517549393493321203744),(708,1062978720179241074),(711,13651113095330674655303),(714,1540347076943732806),(717,7708107968795989421022639869624376),(718,1040455769877454919),(719,1400651923061030938),(720,1425521),(721,299616551934913580619228512281),(722,13872496542763753201752),(723,9150593986729276547159),(724,106390084321065885076029457),(726,50478224155869445255217178),(727,1117020816129319062),(728,1067478470241149130),(729,136355079848104),(731,9150296712870456139806),(732,14351864157160289329175),(734,7563957791726800871560),(740,8670811987840037240947),(745,616567892599378012461369319538),(747,10884029392041627942946),(749,14020088496555383291949),(750,224307486441571),(751,11843327642267988451354),(754,810742502202245148),(756,138554371571884),(762,136905640812658),(769,14020088509751938744369),(773,1135036313881780394),(774,1008927826459050128),(775,864793393506418749),(776,12987052816778052313120),(777,8265123215508995792923),(780,13651113095329869389874),(783,134705409581170),(785,134155586912370),(786,134155586650226),(787,134154512908402),(788,1135043461982617715),(791,7890565457472423925014783756255249),(795,1490998),(796,213862125977699),(797,129206509478033),(798,931043344219167655751412285492),(799,4125806661722910743014263376384913609589063714),(800,136905641074802),(801,1117027411990839411),(802,139104664330354),(803,136354878382177),(804,1135041810500321395),(805,129757607059571),(806,623996741871657937073956601970),(807,96718677800160054364004384),(809,7121285486749087408281),(810,123617129618052973334986786),(816,8043753311868605218931),(819,1139534964968824946),(822,127005875363883),(823,1058471271926030543),(827,1117027413668823244),(828,126458200187082),(829,129204428841006),(831,129206173704365),(832,130305685299354),(841,1751936541212688390),(842,13651153631026661179442),(843,1769950939722170374),(844,1787965338231652358),(845,14315123789751604543522),(846,1058473471284658290),(847,1823994135250616326),(848,981870488190722141),(849,1842008533760098310),(850,15089887040847405711394),(851,3449143),(852,1040455771153162409),(853,3514655),(854,3547451),(855,9150625516333104226419),(858,1040449725382910154),(860,3514649),(861,3547417),(862,124259646742642),(863,3514653),(864,3547421),(865,3383583),(868,32039412254177977467813894),(869,3547423),(870,15704997946),(871,104576326562183576145059869),(872,3187043),(873,9335110974215340597362),(874,1670883296013762582),(875,1116992773347090489),(876,3186983),(879,103916131229862),(880,106115422855325),(881,124259109585010),(882,15705358442),(883,1008911880117485601),(884,119861331804371),(885,27808651527870649867649046),(886,7600923336368410181665),(887,7505115550092362133623752429551632),(890,29319845686869884500394006),(892,3547447),(893,7600923335263932358715),(895,3383611),(896,3416379),(899,13872496542762679066649),(900,1062978720179503218),(904,1917158),(906,3547457),(907,859166961513258265664530341919),(908,9150404801458388541468),(909,14942313105852063088706),(910,3579060201952221806617),(911,74962071826278523992588402),(912,15052993570294320398402),(913,940940819941210074808477777952),(915,1711502556964552764),(916,129208120172751),(917,11585118278274758623261),(918,579393721486876025016562384936),(919,129204361732241),(920,69823878811473873017741427),(921,936836693960564872),(923,12214460470),(925,284755528881373903497283764246),(926,3514711),(928,103366643802269),(929,8523377665534265466995),(930,1058470172011749578),(931,123314123386405015691821122),(932,3514715),(934,8264852999535111446559),(938,37783101264017565484982304),(939,13825916982),(941,11806208973589243494429),(942,103367400765086945107173401),(945,102815948218414),(946,126456052441258),(947,284753715345052498618726211606),(948,1917102),(949,37783212025555599678210098),(950,3416435),(951,3449203),(954,1008919576833032288),(955,11812519982),(957,1950094376806252576),(960,136354877866097),(961,12618090910408166268998),(963,26296202859679909463449626),(964,29319808829440772280672285),(965,9003029041347177382002),(967,3416445),(968,76170997623370208167714931),(972,299616551565857086562002796569),(973,8338914727845095194738),(974,8043645194136902647841),(976,11812429870),(977,15033172047),(981,1058458625931321514),(984,810742502202146832),(988,837770147146154099),(993,9298217486069330952306),(994,1121520564580032626),(1001,41210611604508805926315721856813498400),(1002,121510196109427),(1005,9298276030114096889970),(1010,10604077086),(1011,708172432527603088907829780506),(1015,7895909108658951888924),(1018,15704752156),(1022,71032952232058840738758770),(1025,1040437628540108969),(1029,8043708259925788049435),(1033,1134973634403524720),(1037,1121511768487010418),(1040,14020088512500852293692),(1045,113260301795358),(1050,1017928976990388338),(1053,124807925784691),(1054,129208052793519),(1055,986406529921523826),(1057,12214255646),(1058,16643981359),(1059,15704965174),(1060,309521584070535900715876286496),(1061,37783396492999085485940824),(1062,12214255663),(1063,8523422703179605336209),(1064,129758144356527),(1065,9298167939323516395550),(1066,1139534963089514610),(1067,15436529718),(1068,309521584070553915114050027549),(1071,12765561280206010277919),(1073,15705260122),(1076,1040455770481967273),(1077,27506309415048039130251290),(1078,869297544567799922),(1081,1121520564311597170),(1086,9150593984536695742522),(1090,837768498281513018),(1091,8486340029205837258813),(1094,1139534962821079154),(1098,1687659),(1102,13023919280029776404550),(1106,1058472919582457970),(1110,309521584070553912365539541018),(1114,76171477238696330990370930),(1115,7018337710537631101633530939990094),(1116,9298140911124588765262),(1119,3579082731498452025370),(1122,15235137650),(1125,8043744286519219970071),(1126,15637545097),(1127,1666451723256750181),(1128,1687726),(1129,3579078226246335963158),(1132,1058472919582482546),(1133,1139528917520367730),(1134,9298122867041077305433),(1137,113262180835386),(1138,4665493998454194643506903682244640),(1141,8523413677836462268531),(1144,1008905284121591904),(1148,986405980031377523),(1152,56825306493165181198278796),(1154,229),(1157,990912328974811250),(1158,6863013051470286495859),(1160,8633787881006215995425),(1162,1135006073687965820),(1165,6936818046562150465651),(1166,16644882552),(1169,37222805907830878543908830464879026208),(1172,1058473471284396146),(1175,8117553798412234236019),(1176,1135043461982658675),(1178,842273197286178931),(1179,1884366),(1180,125359158403281),(1181,8634085150470546735193),(1182,1135036312606572714),(1183,13893189833),(1184,1884334),(1185,1884267),(1186,309512515282083774287235506198),(1187,29319845736435318991872029),(1188,11437526291493953937430),(1189,15436873824),(1190,9150621011629736509529),(1191,11437373169657520209951),(1192,1117015863091658841),(1193,10551947470165694996502),(1194,309514329630138468605683433504),(1195,1589806406348177440),(1196,3449209),(1197,36574175444400737622622240),(1198,29319698112917294823981078),(1199,8264979067335235330075),(1200,119861331779699),(1202,1026940026482163865),(1203,986405979695562867),(1204,36574286124865180886564896),(1205,571996609764109550677930729494),(1206,15436333086),(1207,2892063),(1208,1058466873409683663),(1209,15033172015),(1210,2892091),(1212,1035907085978312785),(1213,711647912471961630),(1215,33853022344527157685223464),(1217,13624402070),(1218,7674741838960152158348),(1219,8671010171516301705330),(1220,1026937277300465809),(1221,129208119681138),(1222,118211594543305),(1223,1040456872678252694),(1224,1026940026280861894),(1225,13624410271),(1226,571996610391591634844800704626),(1227,13893156945),(1228,1135036313881903276),(1229,9298140883638609731611),(1230,126453501796368),(1231,86441553801713007995387935),(1232,708131022280062442320593084447),(1233,864776897878794299),(1234,15033229408),(1235,128655746277440),(1236,15436562490),(1237,8043618171438351753274),(1238,15436611648),(1239,954876934013632657),(1240,1008911880251637793),(1241,123708951281809),(1242,123705729663121),(1243,118209782210714),(1244,11437526296992653131814),(1245,11806479192865622130736),(1247,118211527385238),(1248,102266998014131),(1249,2629947),(1250,57128238951367436309504136),(1251,1026926830329102489),(1252,8670902070828439232627),(1253,118208238706841),(1254,299616551934913576221182001177),(1255,3514721),(1256,13023964301730452537376),(1257,1445708812874547232),(1258,3121473),(1259,23576488659887274332389382),(1260,3383643),(1261,29319845736440270149648410),(1262,2842939),(1263,2580767),(1264,37783211917454912755327005),(1265,29319845686888028321480733),(1266,1139531116141191322),(1267,1026944424327389391),(1268,3383607),(1269,8117414157133615947924),(1270,2629943),(1271,19647073926779507122053142),(1272,14462706763836066160646),(1273,26297162157928486757777430),(1274,16926990787607296603275286),(1275,3449175),(1276,1292580927314640918),(1277,26599578080260235488083990),(1278,3383639),(1279,2547999),(1280,11812593837),(1281,12885426223),(1282,458091013654947857162178830481),(1283,9150593984536427307062),(1285,9298023808194401697969),(1286,9150593972441799458873),(1287,2434136759790973803798492227059736),(1288,12550668447),(1289,284752808613717738307371589654),(1290,14315123807345938333762),(1291,13825720350),(1292,113262583488576),(1293,13825998912),(1294,9298217486069330231371),(1295,12617998514),(1296,1589806406616612896),(1297,623992812752063723985691918504),(1298,1062978718233223343),(1299,118209782218911),(1300,9298217486068189880434),(1301,18136064257745605194104854),(1302,8265006138415385100321),(1303,127005875372078),(1304,3416411),(1305,9150566931048664883227),(1306,8265123215508592926751),(1308,36574286156377732552253472),(1309,106114617491601),(1310,15704768542),(1311,127005875364010),(1312,127007217606831),(1314,1058445980138340519),(1315,6899870500373311791134),(1316,1134992872366907451),(1317,139098825392161),(1318,13825065007),(1319,116560246309013),(1320,37222805922695227471906260298668179487),(1321,1687599),(1322,12550799535),(1323,1917031),(1324,12953313437),(1325,1008925627435761808),(1326,1040428282691272873),(1327,12987016787981905428497),(1328,128657894260832),(1329,1135030266030686301),(1330,41875103907943642026640147687741325342),(1331,138554371612844),(1332,123159598211216),(1333,284755830743754298146871984154),(1334,3383667),(1335,3039553),(1336,7121285482350571135129),(1337,1116998273120780461),(1338,37783211921949166198521888),(1339,8043618185727237677083),(1340,3039543),(1341,100617193595030),(1342,113260301778991),(1343,4685689757393953241241532473016346),(1344,10671595553),(1345,1049464069583921324),(1346,13872496542212319518776),(1347,10671570967),(1348,9298275992726473170974),(1349,1711471770639171692),(1350,37222278560237887510804367992631197832),(1351,1116976274834137143),(1352,19647258443765338347929626),(1353,14020088505352482938909),(1354,129758144454826),(1355,711654512695975969),(1356,93695994163116321169399833),(1357,15772278982),(1358,15772434587),(1359,129207314800838),(1360,11585343440663337033754),(1361,284755831075917288663650066470),(1362,9150449851754554531870),(1363,96768768606367),(1364,9335079442422691348680),(1365,1008893187614048303),(1366,9298140884736309698590),(1367,12685009069),(1368,11745444009),(1369,11585073225236054728730),(1371,11812552750),(1372,1058466323049865370),(1373,79169199677487),(1374,1396207697464320022),(1375,2535600816705977789725482202652727),(1376,460560846853634004508767567904),(1377,1013428127551529110),(1378,2332717292293651395036583345496090),(1379,127008023109834),(1380,1026944424931451080),(1381,15436824666),(1382,8412710711340798935190),(1383,11812593819),(1384,123709890486426),(1385,105565264421008),(1386,1026944424662982860),(1388,123709085180058),(1389,13960339611),(1390,8633941003393546067999),(1392,15772016806),(1393,9150449853955188408377),(1395,14698152095),(1396,1116998272918880313),(1398,10671595673),(1400,29319845722916825407553568),(1401,12987016787981636993041),(1403,37781330205429360616488985),(1405,11806461178467179749408),(1406,869295894763380881),(1407,37782289463144991374442527),(1408,11437373169657520111647),(1409,318541518162692394696279579037572241031190),(1410,129205569708177),(1411,104576695600647841765367834),(1413,1292566082363932698),(1414,14765744338),(1415,711654510548230177),(1416,15705047104),(1418,29319698144468883111936022),(1419,240186664156269352916145717279),(1420,134702725243050),(1421,26599578080272879938953242),(1422,10551803340134145040406),(1424,1040449725517127830),(1425,12765709902292852490266),(1426,117655865139289),(1427,36574175444400187866800160),(1428,100615985504401),(1429,1916975),(1430,8043492068447883051041),(1431,1026941125456904346),(1432,118208171548817),(1433,120410617757883),(1434,103366643785882),(1436,9335079424828693086362),(1438,990903529190432916),(1439,15839617250),(1441,119307683184793),(1443,8302025736698287300756),(1444,67706967192906584519057504),(1445,8302025743848468324497),(1446,11745411227),(1447,10738720925),(1448,106114617524385),(1449,106113543618705),(1450,8523404687681785553040),(1452,1134968685258842203),(1453,100616052662425),(1455,16644685944),(1456,10551929453568162258970),(1457,1117019716349272262),(1458,14631419994),(1459,7674750846159474008204),(1460,2515308503280075497729613917339700),(1462,284753715308100463677694885914),(1463,864752707616120863),(1464,12987070831177367224352),(1465,1121523315976364201),(1469,8670983144970466771151),(1471,1040450275608510671),(1472,309502843506551433487194472470),(1474,37783211921946417352228890),(1477,1058459723630903455),(1478,1008911880117420065),(1479,127000640020519),(1480,9298167906338033598497),(1481,37783396492999085485949016),(1482,16912449583),(1483,1135036313882042570),(1485,940939013525403965817992208413),(1486,113643491624268673533354039),(1487,2398324453952576544793),(1488,12618505302596712546326),(1489,3039579),(1490,1040432681274695830),(1492,8043645193034236928064),(1493,968388282986971311),(1495,11806461196059701379097),(1497,1121523315976626377),(1500,1040450275608436886),(1503,129207382007967),(1504,129207382007965),(1505,1040455772025569454),(1507,37783211944482009621430304),(1508,7121276466353612619912),(1509,65289853522526062886723734),(1510,8634040080387332194393),(1511,14905428604010761609222),(1512,113812742340767),(1513,1117019716348870822),(1515,309519768837001462063827255318),(1520,129205234262173),(1521,1414228699687387195),(1522,9150512907648506642489),(1526,15436341403),(1527,16913318012),(1528,37782916796570231252451357),(1529,8560329705972183711912),(1531,1121521666105204940),(1532,138554371711148),(1533,1121521666105114777),(1535,11806479192865622130720),(1536,11806479192865622065184),(1538,1040455773166624934),(1539,111829881506892948957519927),(1541,1884207),(1542,10551947467966604615705),(1543,130306826453197),(1544,111829918476942290041921591),(1546,6494033124652764766344),(1548,16913121404),(1549,9150625516330956480680),(1551,129207314809039),(1552,8276094665860160089353458796740640),(1554,129204025663563),(1555,1121530463204868153),(1556,103916332564659),(1557,8265006121920630620221),(1558,123616834470152191827386402),(1559,129207314800721),(1560,93696068076206599713513494),(1562,9298212975316300472413),(1565,1026942225639629000),(1566,11437499272096421175334),(1567,864778000343506977),(1568,12987052816778589241376),(1572,287236849089221411937397956634),(1573,1044962121573064870),(1575,1445686270402904102),(1577,4543710409148386094868209466605594),(1578,1135036313882026186),(1579,1058472921260417199),(1580,8265069192108837552161),(1581,123708951314577),(1582,129207784546474),(1583,12617969311018801094687),(1584,16617236411973846406574652797659193350),(1585,62871706577752443885592712),(1586,120406858768467),(1587,837756402579406875),(1588,12987070831177165439005),(1589,113261375897744),(1593,1026926829993599151),(1594,6862891410292029530143),(1595,864777999538323489),(1596,299616249518986732075724759071),(1598,810742502202261534),(1601,309521584107551004197323767858),(1602,916113412467674390415538610231),(1603,37783396492986990186684445),(1604,102816082665626),(1605,138554170458236),(1608,102816753819818),(1609,8375664084311025746090),(1611,121510666354899),(1612,544757696257672149703024877713),(1613,1139539913509036205),(1615,1135026963334570077),(1616,123705729687702),(1617,1884374),(1619,106115355115578),(1620,1135028616763613340),(1621,106115086909494),(1622,7969961829223346978968),(1623,1026944424327389329),(1624,12987016787981905813536),(1625,65289410557456870878118033),(1626,136355079987368),(1627,1008893188419747873),(1629,8523233530552564129959),(1630,10603585566),(1631,11678236702),(1632,1135020366399406204),(1633,74961924229792541808378024),(1634,7859263322892843270280),(1636,6863017556719449718934),(1637,1761327),(1638,1117015863091470423),(1639,1117015867252736089),(1642,11584825526706189361181),(1643,96768767647783),(1645,123707340349593),(1647,7121294485151041167390),(1648,15772025007),(1649,1058472916629209118),(1650,34760233285634986286137366),(1652,8634098642579275219111),(1653,109412682432649),(1654,65288783476248604570755208),(1659,515045625596097268704669745178),(1661,129207314800841),(1662,1414228700761129019),(1664,129208053055695),(1665,846818694760842776950768074774),(1668,86871083188271),(1669,12952928352),(1670,1117015867252408409),(1671,1026926830597660840),(1672,12987016787981636984849),(1673,114363102503057),(1677,8412728729038313152669),(1678,124806650757288),(1679,16644915320),(1681,932345738784112673),(1683,111613048217770),(1684,4462667441651496664702395689869452),(1685,15436890282),(1687,1425515),(1688,9298217480571638349994),(1689,8486475169637500330190),(1690,35063091916325800731099158),(1691,1135030263950303325),(1692,136355146301553),(1693,864774698855833633),(1694,1040432681274720431),(1695,13960339627),(1696,16643981391),(1697,1040418382992457758),(1698,8671010152272834715817),(1699,11437499272096421175318),(1701,1053941280395296874),(1702,10671595670),(1703,15705358383),(1705,702645114417979425),(1706,128655813443690),(1707,11677196305),(1708,963870386016215063),(1709,1008893188151312417),(1710,138554237378735),(1712,129205167055017),(1713,138554237534383),(1719,1135036313881764015),(1720,9150512885652569923662),(1721,9150422813660022513722),(1723,8633945479504779223065),(1724,1134992875521319005),(1726,123315045737123898500644930),(1728,129207784661167),(1729,702645112270495777),(1732,869293695673106552),(1733,1040450275608486038),(1735,626466576730762747728709083290),(1736,8043649714780571410522),(1737,129207784521915),(1738,8523422702080295076047),(1739,66498041368780108440174737),(1747,8486367051903113371681),(1751,7084391984306607366177),(1752,1058470169864003759),(1754,14698143894),(1755,8523382168583667310797),(1756,11585253399457786454071),(1759,1116998272919207993),(1760,15704342607),(1763,116561924391024),(1766,27808651527885493341773846),(1767,8043645194133748531233),(1768,8634085111984552419361),(1769,8634085138376321482785),(1770,8043645194137707954209),(1772,864770298594459679),(1773,1135030266232520905),(1774,8265123235304366096417),(1775,15705161834),(1776,1917134),(1777,16912449615),(1778,7600923336367873310753),(1779,1008911880251736097),(1780,15034073184),(1781,13825949754),(1782,1425487),(1784,15200680102428179562528),(1785,96722588789153246367678496),(1788,1400667868462891030),(1789,12765664862997775466522),(1791,837732760126152755),(1795,11409866798),(1797,7084369463005371957271),(1798,12765664863547799822362),(1799,96722736381093845670412320),(1800,869297543829495962),(1801,12765583798203610259485),(1802,121510397894811),(1803,284755528844462396549617623062),(1808,129207784562863),(1811,8486511167094544711713),(1813,1008923974476628057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2533055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4415a84970c51 0x2fc0d581030036 0x18402e826906f2 0x16c06580210302) (w 0xe401b80f901ee 0x73405880ab06e2 0x2fe48286890d1a 0x2bf402b8ced0355)) (q (w 0x103e482818106fe 0x2fc20780c71791 0x16c06580210302 0x2ac1b88039006e) (w 0xe6201bc3df039a 0x24144b24039920a 0x2fe482853280b7 0x2b52063c90513cd))) (q (q (w 0x24144c840cb920a 0xe66482864c86e3 0x2fda0d5c9050355 0x241449c43df920a) (w 0x10764828534881f 0x1c7a229c90517f5 0x24142a14471920a 0x1236482898e88eb)) (q (w 0x2aa224bc905165d 0x241463944af920a 0x12b648284ac8963 0x30ea278c905195d) (w 0x24146874503920a 0x14d64828acc8a67 0x93a2a1c9051b29 0x241459c424f920a)))) (q (q (q (w 0x151e4828d8e8a8b 0x346a2f3c9051591 0x24141d7461d920a 0xb3e48282ce875f) (w 0x262210ac9050429 0x24143374621920a 0x16c648285b08c53 0x261a326c905109d)) (q (w 0x2414124466f920a 0x1bc648287308493 0x992227c905089d 0x24140294265920a) (w 0x1c7e48289c680a7 0x492398c9051505 0x2544a447398106 0x1f36246800c8eff))) (q (q (w 0xfcc05d8c610179 0x166e2cd865a87e7 0x29b419288090efa 0x3dc30a855b1c22) (w 0x19ac0fd8d6f0ada 0x17c40078a3d0c5a 0x156e3c9870f1032 0x2024242832d0c05)) (q (w 0x201c3c9870f0cd6 0x18b4230855b0d1e 0x1ca440644859032 0x147c42987e1090a) (w 0x28f450b866b09ee 0x121640c85ed102a 0x109c5638c570f21 0x19ac242880f07ce))))) (q (q (q (q (w 0x17b440a8a3d142e 0x121640c85f1001e 0x156e1bf8a5d19bd 0x20c1e8819f0161) (w 0x98c133825f18fa 0x67e0e681810ab6 0x1f0440682f91c2d 0x2dfc0c18d8a8ab7)) (q (w 0x18a23c8c3df0c07 0xf341ef47938ae6 0x21021e6c603074e 0x22ba3e0c8b30be2) (w 0x6aa3e8c8b30bda 0x7ec42a81f710d2 0x38820fbc5731452 0x17ac45841fb8ae6))) (q (q (w 0xfac4e48242901b 0x17ac45887c103fa 0x5ec06548419166 0x213e2f788aa82f7) (w 0x1f02420c8b31082 0x1f4442085731c42 0x22cc40688b3109e 0x1d161f687448f83)) (q (w 0x28fa3e8c5730539 0x21061d3880d89de 0x2ae2427c32b19a9 0x23409c813301c2) (w 0x180c20786b48273 0x180c26c83708d6b 0x1a1c6b14855874e 0xe62434c5731786)))) (q (q (q (w 0x178c34584710722 0x15cc3118421054e 0x162413b869d03b2 0xe443458470854f) (w 0xb1c33b86248843 0x11bc01c84b90b56 0x317433782a70842 0x1a7413b85730b12)) (q (w 0xe3c3e142a790d2 0x21cc44685b30843 0x15cc153802b0436 0x21a413b869d03b2) (w 0x1a1c345839883b3 0x317401c83a508de 0x1ff2153c1d90ae6 0x17a40d185b307d6))) (q (q (w 0x22942c4846908e3 0x15cc153839118ba 0x288c41a45ab8d16 0x12dc5e985b3058e) (w 0x16242f484710346 0xe4462e866f114a 0x1a2c2b982a70dc6 0x1c22153c6870b56)) (q (w 0x1f0a015c2a70056 0xac2e086870726 0xa145f94471854e 0x86a2d5c573034a) (w 0x15cc49485ab1976 0x78c0d28cc88b57 0x15cc2d583c50b66 0x22d40d28cc283c7)))))) (q (q (q (q (q (w 0x358c0ff81e30fb6 0x1a2c1cc83a90966 0x170434381d90ae6 0x76623882a70056) (w 0xac2e086870841 0x16c40ec41e3854e 0xac2e0847103c6 0x25bc5b8402b854e)) (q (w 0x16fc333803883b3 0x2c8447941e38bc2 0x23dc2f785ed1176 0xea65858132854f) (w 0x1f243d3814b1011 0x3264164414b82c6 0x23f43a08c2a82c7 0x25ec53242c9864a))) (q (q (w 0x5a44ab8a5e878b 0x2e4c3578b248843 0x11c62bc87111bc2 0x1f0428a851316d1) (w 0xe43378bb88b57 0x24ac327888a8b7f 0x170649688a310e2 0x19bc2df8469096d)) (q (w 0x4fc2f88a7c8b7f 0x2a740fe848d001e 0x16fe2b985bf18ba 0x342f1c08d0919) (w 0x27a458082bd0c47 0x8dc119836d0e16 0x302c1b18ae910e2 0x19de3a0800e8ccf)))) (q (q (q (w 0x1a762ac8051142d 0x1d0615d89ff0265 0x2d8a3e1c62107f9 0x13a435747fd874e) (w 0x7fc10048698c06 0x52468588a28403 0x22363fd8819161e 0x10de3e0862f086d)) (q (w 0x9cc3c787270c4d 0x27c58e84570d8a 0x17f420047278666 0x155c47b44018596) (w 0x24aa44fc429018e 0x5345eb48ab9026 0x24b2457c2d90122 0x105434e48b18d0e))) (q (q (w 0x15862b0875a8d3b 0x1d6e3b4802b1281 0x3782459c46106e9 0x2ffa45ac9371316) (w 0x182482c51713a6 0x1124167806300a6 0x24dc0158de080a7 0x1f640298c769213)) (q (w 0x222c1e18af6922f 0x252652b81b29273 0x1d024abc76d1821 0x222c1e1896384f6) (w 0x25be21c86c492cb 0x21c4574809f0875 0x55457f49779146 0x2dc414b85aa92fb))))) (q (q (q (q (w 0x25643a7865d0aaa 0x1e1c36386c30762 0x27c5b08b1b12ba 0x228c57481551303) (w 0x261e4958871120e 0x2dc414b83bb0b55 0x1d3c32e865f0aaa 0x1d0436386c312b2)) (q (w 0x13022d5c13312ba 0x1f0434c44c18f82 0x63e080008d33 0x1a8a34fc7c10d3d) (w 0x1f041c646a38f82 0x1c6e3e0871a871b 0x1c824c4c7c11429 0x1f0434947218f82))) (q (q (w 0x1a5e3e086968d27 0xe221cec7c10739 0x1f0405c43898f82 0x13ae3e084ea8173) (w 0x19a4c7c7c11af9 0x1f042dc40678f82 0x91e3e082468b73 0x3ba0ccc7c10331)) (q (w 0x1f0403440ef8f82 0x1d1e3e0874680d3 0x2da4c8c7c113ad 0x1f0461040b78f82) (w 0x18be3e0862e937b 0xa7a082c7c10209 0x1f041f9429f8f82 0x1da446285c487e7)))) (q (q (q (w 0x92607e82488f83 0x271e49b81f71bc1 0x20624e9c15d0ff5 0xbbc69d815501e6) (w 0x61a079c8f71146 0x4c43a64187839a 0x39609880e48e9b 0x325a4ebc1311a45)) (q (w 0x5244a343e587ca 0x1d363a68a50928f 0x2c821e9c49f07a5 0x1c4224fc60312c2) (w 0x165c54f49619a02 0x25840dd87690c52 0x23a447c89618f72 0x36d40c1850e93cf))) (q (q (w 0x2b6a4ffc3e901fe 0x206402087b70c42 0x11ac2f88319001e 0x11b418c800f13fe) (w 0x28261f484968083 0x104586840515b5 0x19fc0194a159412 0x29c0c7893d0c1a)) (q (w 0x1af42ba8d010a6a 0x9c0e68a150072 0x66c2f383e9095e 0x282402080f9161a) (w 0x28fc462418f93fe 0x101401c86bd004e 0x66c1f4818f0846 0x1065048041161a))))))) (q (q (q (q (q (q (w 0x9c51f8d5d0e21 0x2b1c09c89e6831f 0x17ec48c8769045a 0x13dc2f8888b1032) (w 0x3fc070804107d2 0x734160818f001e 0x63e0c388a28273 0x18209cc1cd0272)) (q (w 0x5140a18449059e 0x3fc09c81411bce 0x9c209cc1cd0042 0x28220cdc1cd121a) (w 0x60c0df41398272 0x4e407c8a08837f 0x8b64df841e8273 0x4e609c81011411))) (q (q (w 0x191c3d78d571021 0x29544d784b907be 0x29ec2a386b50a56 0x2794162850d0306) (w 0x23e40808b330a8a 0x4e44ff804107d2 0x2fc2a3822c87bf 0x143c28682c50306)) (q (w 0x4e402083e912ce 0x1f544c680be845b 0xb140df8508858b 0x4e402083e9158e) (w 0x25820dfc22d07be 0xf7c0df85090306 0x2fa0dfc3e90082 0x4e41f481bf127e)))) (q (q (q (w 0x28fc2bb8d2a817f 0x10405f8497004e 0x9c3b2404187d2 0x1041f48ac7017f) (w 0xc8a09cc3e9092e 0x13cc15582f9199a 0x1a341be84b1094a 0x4cc3f241bf801a)) (q (w 0x1b0c06e82f90fce 0xdac38586630cca 0x100c16085850d22 0x27ea116c191196e) (w 0x28f45468d59199a 0x18941168685061a 0x11640df8ad30516 0x32dc00e8509125e))) (q (q (w 0x24fc01c8621080a 0x3421184290736 0x2c408080f901c2 0x914558804101fe) (w 0x90c2cb8629159e 0x4e433c8427004e 0x36fc03741bf87d2 0x12bc66282f9199a)) (q (w 0x2c0a037c00d0d22 0xaaa116c00d05f2 0xb042c2822d08a6 0x99c6f3806f0d0a) (w 0x29a41b0805704ca 0xe6c49f81bf0726 0x2c408084230852 0x3e4201804101fe))))) (q (q (q (q (w 0x18a40d68acf048a 0x109c01382430b2e 0x1be1f481390cf2 0x2c446ac8dbf0875) (w 0xb040a28a3d198a 0x1a3c2b4801d0a12 0x1a2c2f380c70d0e 0x165c314806f18b6)) (q (w 0x24fc2138ab10486 0x3841f486790846 0x2c408080f9004e 0x1be09c804101fe) (w 0x4e604f89f916c1 0x6fe51e809f108d 0x1be1f4806f092d 0x7bc14581a914cd))) (q (q (w 0x15dc2d8890b0a5e 0x18a42e58c1f1a02 0x404013804107d2 0x1bc0078d4f1412) (w 0x8b6344892683df 0x1bc00785f11119 0xb1650480ff01f2 0x282407f806f197d)) (q (w 0x1bc2d887c08647 0x1c9c3fc436187d2 0xdf62fb886f124e 0x14441be85f71111) (w 0xd8423584af161a 0x40407c806f001e 0x104563800d127e 0xfa44528323058a)))) (q (q (q (w 0xd860f78a09004e 0x115a1bec06f0ed1 0x1fcc44088fd04f6 0x25c45bd85110dea) (w 0x27c09c8459095e 0x24fc08080f901c2 0x108c21484270736 0x341b08323058a)) (q (w 0x9c2e585b1158e 0x7bc50483e906fa 0x104037800f109a 0x1be20a85588083) (w 0x26220f7c46d0a15 0xaec542827d0d26 0xb6c618865c84fb 0x87c49e88b4858b))) (q (q (w 0x173c2bb8acf0b96 0x322c0138a3f0052 0x306210fc027147e 0x20f4570898b1392) (w 0x87e10f8029004e 0xc8e49385eb1259 0x12c047421f843e 0xdf62ef836a86c3)) (q (w 0xf7e16c809112c9 0x9ec4b287870c45 0x3882202c3c31116 0x107e48c8a570aee) (w 0x15e438888691bc1 0x1e1c00683df0fb2 0x115e445827b0786 0x116412584e1054d)))))) (q (q (q (q (q (w 0x1064351850107ee 0x234003827b0bf2 0x107a003c133012e 0x81400388c3091a) (w 0x1dbc3a488e91066 0x2d840068afb0e06 0xadc5748133011a 0x1c2c1b482d306c6)) (q (w 0x1aac119800f0dfe 0x222c1be8ab30e0a 0x16e434d40078786 0xda416b82d3000e) (w 0x1bfc355870b0266 0x20cc4838ab30e0a 0x19d2003c3c31116 0x1552102c3310426))) (q (q (w 0x27f44e784a718ca 0x1a2109c70b0e26 0x15641de80030a2a 0x273c05e80bb0aaa) (w 0xaec3a086f70d72 0xfca034c091029e 0x4cc2aa85590006 0x1ae435589cf017a)) (q (w 0x1aca001c091029e 0x1ac24380810d26 0x53c05e80bb000a 0x9f40cc406b852e) (w 0x156400485150776 0x1b0c3ac81330aaa 0xa5c03586b70d76 0x1bdc383865f057a)))) (q (q (q (w 0x24403480030f0a 0x2912034c4d5029e 0x2d3c6a9406b839a 0x100a040c0b30282) (w 0xb0c3f541999502 0x2045a7816702b6 0x2e2c44940818282 0x6ac0358a3c82b7)) (q (w 0x99c05981b705ea 0x1ac1c08e2680d7 0x20411c8d5b1476 0x53c059854d0282) (w 0x2063448b5880d7 0x2cc0a08b4f1b05 0x1ac65f800f0be2 0x17bc3d4406b829e))) (q (q (w 0x2a0450b81530f6e 0x1edc0a9881882cf 0x9f601b83d08497 0x356c0a080830602) (w 0x3c12f8a00852f 0x2a0412585f1054f 0xa5e14b87b0857b 0xaf414b826319c1)) (q (w 0x17ac2a681530f6a 0x2a0412585f1001e 0x67e0fe819e852f 0x20540cf837919c1) (w 0x17b40078297147a 0x356c0b3824b0be2 0x22920b3c54d1502 0xa40138ae11392))))) (q (q (q (q (w 0x1ecc3da87a90276 0x17b42f585ef001e 0x2a5c0a087b70be2 0x57c201419f82ce) (w 0x22820b3c167033e 0x17ac2f7800f02b6 0x26c20adc8a30be2 0x1b520cfcb8d15da)) (q (w 0x15b42b98c0708c2 0x1ac0cf82fa8497 0x4820cfc54d02ce 0x20d2090c2ef0bde) (w 0x2d3c09042978ae6 0x662090c14102b6 0x6660a0815b02c2 0x1e0a15ecb6f1031))) (q (q (w 0x1dc439e87490536 0x173c2b6824b180e 0xb4006863701c2 0xe6c1d38a3f1b9e) (w 0x7f4018804107d6 0x338c52388071536 0xaf42f8800f187e 0x173a14dc19f0332)) (q (w 0xb46d788790496 0x1041f5809f1b9e 0xe9c00681fd0062 0x66461f819f0736) (w 0x61c31b8a9b02aa 0x17c4007829b02aa 0xaf2016c199057a 0xb462c824b8bde)))) (q (q (q (w 0x201a016c1990a9a 0x22a214dc87902aa 0x15217ac81f02aa 0x15661f83b906aa) (w 0xbee184845301bd 0x3832184cd1d0435 0xafa1c0c31513ba 0x7f454a43b9950e)) (q (w 0x1a0433e8bf88777 0x2efc1dd83ed01fe 0x15242f788aa87e7 0x10666ff887087ef) (w 0xcb407688bf1125 0x11b60488740883f 0x2d9428b8de31171 0x11b616f846c890f))) (q (q (w 0x26e2150c2a11749 0x9ec23644979542 0x2acc4e18afa88db 0x13562dc829e8963) (w 0x20e448989cf0c22 0x335c18b44e18a2e 0x13ce37b87051372 0x14260f4859f1879)) (q (w 0x21e2287c72f001d 0x26c2297c89701da 0x201a29ac26104be 0x99c2d0454598ea) (w 0x17ac67087d68a8f 0x356c2f8800f04ce 0x1ac3ec806b0a9a 0x15341288d528aeb)))))))) (q (q (q (q (q (q (q (w 0x94603585751502 0x99c2bacce10949 0x167e4b9800e8b0b 0x1fcc0ab87af0b0a) (w 0x173e128823d1502 0x28422efc68906bd 0x13ec20145e78282 0x173e34785ce8bf3)) (q (w 0x94434785851ab5 0x946128859f0b9e 0x167e1bf8afd1691 0x17ec45d8c4b11e5) (w 0x1a3c12845cf8bfa 0x4941528a1e84a3 0x9da33cc34d0062 0x2fca33ec5bf0966))) (q (q (w 0x16f402d46818ae6 0x271406a45bd802e 0x62c00b8305006e 0x1ace0a0825104d6) (w 0x40c0668c150e3d 0x1ade1a986b586fe 0x1af61a6834f1229 0x94435986b70d6a)) (q (w 0x364435a46b78282 0x23c41a786b48dab 0x1b5428b859f0602 0x504128868f0d6e) (w 0x167e07c85110d66 0xe425c83c100c5 0x21406880cd0182 0x167c0958d97007a)))) (q (q (q (w 0x14440a0825106fe 0x322031c6b30192 0x1c7c1bf40c18d66 0x167e12881410182) (w 0x107406689bf00c9 0xdc07c812b024a 0xdfc128859f0076 0x17a060c1410182)) (q (w 0xf9401c8621007a 0x12dc25c8cb30916 0x103c631405f8206 0x40c02f805b01a6) (w 0xf94310806480bf 0x33425b86b5023e 0xdfc02f808501a2 0x1acc0a08251006e))) (q (q (w 0x22b46c4405f8182 0x1f6a032c0ed04f6 0x221468e80650d1a 0x337c6c88c290d7a) (w 0xc941a9834d069e 0x18dc03180c100be 0x6aa02fc6b3039a 0x17c32983010dc2)) (q (w 0x6aa02fc6b304a2 0x3dc33c406384d2 0x17c359814100c6 0x103c56d801a80c7) (w 0xa4449882b480cb 0x139c07c847500ca 0x364092812f09d2 0xc0404180370062))))) (q (q (q (q (w 0x17c41bd4065839a 0x94403180650183 0x17c133800f0282 0x18c1a680c080c7) (w 0x17e02f8267001e 0x179463e814911e1 0x3c39788f480c7 0x19647b85f10bd6)) (q (w 0x17c0c580630292 0x100a060c68f04a2 0x143a060c0c100be 0x30440c8a3d0be2) (w 0x17c128818b00c6 0x2a2464140c18d1e 0x171c40b40cd903a 0x206406685eb0ada))) (q (q (w 0x1f6a068c27b0d1a 0x34413f40d39852 0x88c5c885450a4a 0x18dc1a8833f042e) (w 0x20440608325039a 0x34602f87e10d1e 0x177a08fc5af03cd 0x30402f80d106e6)) (q (w 0x23cc6a285a081a3 0x23dc2f588f50bda 0x1a241af84030292 0x17c06080d100c6) (w 0x52420140638d1e 0x18c03280d100be 0x5243fd40638d1e 0x1ca032c8f71032)))) (q (q (q (w 0x33450b880f0ada 0x205c40e827b0bf2 0x9fc19985250bd6 0x73431b8811100e) (w 0x2e44346840300ca 0x1ce02f868f0d12 0x3a060c5f100c9 0x1cc0a480c10b0a)) (q (w 0x1ce02f868f0806 0xcf41bf854700c9 0x17c031830100e6 0x17e34782510282) (w 0x18e246830b0c05 0x9f2032c26f06fd 0x5040418301034a 0x1a3c02f8cb704a2))) (q (q (w 0x33610c823e80e7 0x35413181d70481 0x32da068c14107a2 0x79e347805f006e) (w 0x79c02f80d104a1 0x85e4f5812881a3 0x32dc0a080d106de 0x85a10cc68f00be)) (q (w 0x1a3c02f8cb70282 0x88e0cf85ce842f 0x3c46680c903ae 0x17c65b82170432) (w 0xdbc06a40c98d1e 0x50410b81e70192 0xf1c25c40c984a2 0x107427381e701ae)))))) (q (q (q (q (q (w 0x17c65b82510282 0x376a10bc0c90d1e 0x88c00742198d12 0x7418281d701a2) (w 0x17c12888cd0432 0x34610b80c90d1e 0x35c27385030c19 0x17c0f380d10192)) (q (w 0x75e0a082510d1e 0x6ac11381f31bc1 0x6f4111421780e6 0x75c10b81bd801e) (w 0x102c0e68409060a 0xdbc06480d700b6 0x5040f380d101aa 0x32d4128868f00be))) (q (q (w 0x35c06a8307060a 0x9440f3814101a2 0x23dc29a85a08193 0x35418280c911e2) (w 0x9440a081e701a2 0x17c0b3868f00e6 0x3461d280388193 0x23f43de8153103d)) (q (w 0x35e1f1824e81ab 0x17ac4628ce111e9 0x11cc069816711ee 0x29c41bf811301ae) (w 0xf1c01c801d03ba 0x21403984b70972 0x37433581cd0d1a 0x944064814103ce)))) (q (q (q (w 0x76347805f196e 0xd3c1bf85350379 0x7340a081ab0b66 0x139c3468cb700e6) (w 0x1a3c02f8251003a 0x77c0e982228227 0x1142a1811e82a7 0x79c0e681530452)) (q (w 0x17c65b80850d1a 0x94400e80cf0d1e 0x15d200ec1130192 0x44c00e800f04c6) (w 0x17c0b3401d8d1e 0x19ea00ec01d008b 0xc140d580451556 0x944347805f00e6))) (q (q (w 0x23dc170801d06f2 0x35200ec68f008a 0x1a3c02f801d0d12 0x13f45d18694803b) (w 0x9444e5801c808b 0x55c3f5401d8282 0x23ca02fc5670f4e 0xa6c44040739b4e)) (q (w 0x90c0ed82148193 0x1e8c62c40cf8482 0x3164125801d0227 0x54e020811f803a) (w 0x31aa0abc2f511f9 0xd642cc80a70382 0xf2c1e089bf1416 0x13c404184510256))))) (q (q (q (q (w 0x119c5a383ff004a 0x15ac3438b0d0a1a 0x7bc2bc801d09c6 0x14b45e0814101f2) (w 0x2c32012c1530082 0xc40938c99091e 0x14b407c80250296 0x960a9801d0282)) (q (w 0x1042018147142d 0x7d400e8025061e 0x54e3108422804b 0x740a089cb0dcd) (w 0x70625e8602837b 0x7a0e9c16d0379 0x7e02e806103ba 0x5940528141026d))) (q (q (w 0x4de0de81d3003a 0x78400e805f0479 0x10c202fc1371502 0x1a1c31b801d09f2) (w 0x504513816d047a 0x6f609b805f11a2 0x6f40e9c0a51369 0x7a0dec05f026e)) (q (w 0x15ac5688ca90042 0x32c01a801e8043 0x74c0b6802109be 0x6f2010c1410d0e) (w 0x4dc02f80210892 0x2cfc6f04021804a 0x123c08881270c96 0x50c0a08cad08d2)))) (q (q (q (w 0x28f201ac021003a 0x192c2e68b11029a 0x504234848f0222 0x84014801d0286) (w 0x28fc468405f804e 0x17e013805f0756 0xabc1ac8a0b0065 0x50402f812b024e)) (q (w 0x8400e81430062 0x1a1c29d8031006a 0x8400e8143047a 0x112c06584f1089a) (w 0x9c2e58de08067 0x21422785050222 0x112c27881410a76 0xcda019c0330d0e))) (q (q (w 0x2c3c01aca170bde 0x74019830f00bf 0x17bc63b40338042 0x8401981379bca) (w 0x5443da4033803a 0xd540d541bd9a86 0xaf447b41d386ae 0x77662c85ef03af)) (q (w 0xce0108033023d 0x283a08fc23b001d 0x17b415e41df8392 0x269400e860300e6) (w 0x110c02d860300e6 0x8400e82391362 0x5444ce41e18066 0x52c271860318ee))))))) (q (q (q (q (q (q (w 0xcc2248021003a 0x214440b41e783c2 0x79c2f885eb001e 0x11141d7811118ee) (w 0x50406380850d0e 0x11240a581450882 0x7840198021003a 0x52c2718603135a)) (q (w 0x7401981e10892 0x1c456140338042 0x4462b583af00e3 0x52c4d8814509c6) (w 0x10ba0f0c01d0282 0x15ac0388075075e 0x84019801d0282 0x17cc1fe8dd283cf))) (q (q (w 0x840f380730066 0x344c01c4073803a 0xcc0f084e709ba 0x442039c02100e6) (w 0x8e40a182a30196 0x740a081e100e6 0x7a039c0330042 0x7e26f80cb007a)) (q (w 0x24da088cc99024d 0x74348407380e6 0x85e0a3807483cf 0x1d0c378842f00e9) (w 0x740a0856b0036 0x180c0198021004a 0x180c0ee402580e6 0x74010802500e6)))) (q (q (q (w 0x379c0a08d2880e7 0x11d40f340759362 0x138c2748de709ce 0xc40198075003a) (w 0x1cc27189b11bce 0x79a03ac01d0042 0x1d402e801703a6 0x13a46f389b10062)) (q (w 0x740a0807309c6 0x9202ec0330042 0x8e40a1814b003e 0x504010803300ba) (w 0x20fc399401f803a 0x3ec0f7841d0032 0x26c46f382390282 0x4aa00cc01f003a))) (q (q (w 0x3dc3e180310036 0x37b2010c01f0282 0xd0c62c81ab1ac2 0x6401087c3068e) (w 0x7c00e8de71362 0xd1c1f58d308043 0x15041ed81250036 0x5040ff8021010a)) (q (w 0x7c07b80190472 0x744d88de70062 0x20c1a181248033 0x374c2f580f28037) (w 0x7c00e80190043 0x961d080388033 0x7c1a380f71669 0x16f2019c01d1bce))))) (q (q (q (q (w 0x26c40a080a714f6 0x17600e82391bce 0x374c3e1840118b1 0x17414680f30bd6) (w 0x6ac07b801909ba 0x7c4d882390066 0x6202ec01d1bce 0x746f380f7126a)) (q (w 0x29c21f4019803e 0x26c401981ab0032 0x1740a0801d0472 0x8e46f380f70036) (w 0x6600e8141003e 0x7c00c81ff0041 0x379c4d88031003a 0x18740884019803a))) (q (q (w 0x13c200dc03109b2 0x862b58127091e 0x14b429d807107c9 0x2612010c021075e) (w 0x6c01084b50abe 0x7c0a080f70062 0x7405981430296 0xd8437640338032)) (q (w 0xcc2b584491a66 0xc400d8021195a 0x2cc0a1814b01ee 0x202400c801f0282) (w 0x214278401b803a 0xeba010c5050ad6 0xc4010855f16ce 0x138c00f814101ee)))) (q (q (q (w 0xff401a40218032 0x202445185eb15ba 0x7400d823d0042 0x228a019c0190abe) (w 0x840198b4b006a 0x7400d823d09c6 0x37646f240338032 0xd600e80331012)) (q (w 0x49c2f583ad1141 0x31c2af8085167a 0x1a1c63b803503c2 0x8f4019814501ee) (w 0x7c00e81410036 0x2ac42d0401b8032 0xd1c1a180230356 0x31dc0428129024e))) (q (q (w 0x15ac22480c70296 0x2d2a019c141075e 0x50c0a28403042e 0x7c00e80710066) (w 0x52a019c0190036 0x1574065814302c6 0x50401984e309b2 0x512019c019003a)) (q (w 0xcc07b8adb0892 0x6600c801f003a 0xce1ec81511549 0xd600c801d026d) (w 0x8411e814d142d 0x17c00c801b006a 0x179c00e801b0032 0x12b425d4019803e)))))) (q (q (q (q (q (w 0x5b43fc401b8972 0x22846e98dd102c2 0x9546a5401d8a9a 0x50400e834f069a) (w 0x239c61a8abe803f 0xe4244850b0c4e 0x3461481190792 0xc940e6886f0032)) (q (w 0xd4c49383411112 0xd3c1a68d4b04d6 0xbec4928493003a 0x47408a803d01be) (w 0xc1400b801f0246 0xd4c1a6834f1a96 0x230200bc01d0282 0x99c3b4401f884a))) (q (q (w 0x352c180802186fe 0x5c0c581410076 0x5040104035803a 0x189a010c01d002e) (w 0x22244e0809f1a8e 0x21bc07880f7102e 0x256432e862b05a2 0x154c3ac87530df2)) (q (w 0x144470a80610852 0x7340a08901025e 0x249426282d1006a 0x9a400c800d060e) (w 0x62c01083011a96 0x9a4502801d002e 0x50401083011a96 0x5e00e80170316)))) (q (q (q (w 0x67c00b806b0fad 0x862628d54802f 0x1ed401ac2c30ed1 0x1fe400e891102be) (w 0x2f8c3134017802e 0xccc5e3862b0276 0x249449382eb0a4a 0x1ab40ba868d0d12)) (q (w 0x5c4908af30eb2 0x1fe200ec0350f6a 0x760ba801d169e 0x4f201ac02111a9) (w 0x746f080398306 0x15fc01a401d82ea 0x2844444401d803a 0x378200ec175003a))) (q (q (w 0xc8201dc6e500c6 0x12a4070839b09de 0x1d3c36589fd16c2 0xd044938b710eb2) (w 0x234c3fc80170d12 0xec46a809f11ce 0x7440b81cd10de 0x15543448c3480bb)) (q (w 0x22244cf86c30e9e 0xec46a801700ba 0x7440b81cd10de 0xec46a802111ce) (w 0xcbc0ef405d9bc2 0x2acc10282bf0512 0x1c043c786a70e9e 0x1e1c36286c70d86))))) (q (q (q (q (w 0x17e13d809f16c2 0x1bf419885db0719 0x83a030c2ed141e 0x12fc26180610532) (w 0xafc14485550392 0x1e3c353874f1a8e 0x9ec36286c70d86 0x18cc25f8d3480c3)) (q (w 0x10dc4c8406b88ba 0x155c11b8009082a 0x1e5437c89cf057e 0x2434f40718f2e) (w 0xcc437c81a1057e 0xb7416a88210eb2 0x1840388d550512 0xd8c059805f01d2))) (q (q (w 0x9ec344892700d6 0xec46a809f1112 0x734437801d102e 0x17e4188903002e) (w 0x1bdc4e782891aa9 0x9ec00b805f129e 0x205c0e6886f1112 0x17e01d88d5003a)) (q (w 0x153c212839b1425 0x2c17840618852 0x317c035c5590762 0x1cf43c3809f1426) (w 0x9ec4a786f7139e 0x5c48188310042 0x205c0e6886f1112 0x148c01d88d5003a)))) (q (q (q (w 0x1c6344892700be 0x7a01ac03b0069 0x15641cd84130852 0x1b0c4fb874f0952) (w 0x252200fc0170d8e 0x8dc00486970db6 0x1ce37b82bf0392 0x273c62f806b0951)) (q (w 0x2d8407480730e7a 0x27c00b8035003e 0x7440b803b11aa 0x222413d89031062) (w 0x17c29181cd10de 0xd60388689124e 0x1d1c25483b10ab1 0xa2202fc523131e))) (q (q (w 0x3ec492831f0a22 0x5c0c0868d0682 0xd401d88d5039a 0xc6c6aa406b80ba) (w 0x1b0c3a7806b0ff2 0x21bc46a801716c2 0x249c00e8817039a 0xafa035c03b0d12)) (q (w 0x1c604f89e90012 0x249c32884711241 0xc7a039cd550d12 0x14943fc81810682) (w 0x1ac07080730a22 0x73401a8689124e 0xc84011812a806b 0x1ae0c0834101f6))))))))) (q (q (q (q (q (q (q (q (w 0x1ce182826306fd 0x1cc6a5825f0199 0xfa446040738302 0x1d6007804b0a1a) (w 0x4a4095808300e6 0x1fe40c0801d102e 0x1ce02e85110a4a 0x34a03ac51100e9)) (q (w 0x98c346824119d2 0xd3c1a68d4b00ea 0x7440b81cd00e6 0x144429287f900d6) (w 0x3e4335805d006a 0x8b402e85250ff2 0x24942d2892080d7 0x106c1cf40738d1a))) (q (q (w 0x1c943a9895900e6 0x119423d838b0d2e 0x2c41880010e6a 0x2d8403b80350952) (w 0x17427b87590d96 0x15543a789fd094e 0x21bc04f806b002e 0x235400e8817039a)) (q (w 0xec46a80210076 0x46bb87d68003 0x860208dde803b 0xd621380af1305) (w 0x73c14f858d0169 0xa2432f83bd000a 0x1d3c3be80bd0efe 0x1cfc4fe86bb0df2)))) (q (q (q (w 0xb7c04a818d162a 0x351c0768980800b 0x1e2400180690dee 0x141cd8035102e) (w 0x240c4188d5505be 0x844738229002e 0x43eb88d5012a 0x370446081cd10de)) (q (w 0x12540c28b3c8007 0x2b1c1b88a5b0922 0x15343888603074e 0x1c42002c8c10006) (w 0x222470983d5158e 0x27646068817009e 0x15543ac874f0d96 0x230400287f90a32))) (q (q (w 0x1f5c0e6886f002e 0xc01088e70002 0xaea000c01d1b82 0x43b440038df2) (w 0x41c0858ab28003 0x1bcc35c87010176 0xafa002cd470dee 0x120446f401d84f6)) (q (w 0x863f8889711de 0x3a01acd61001d 0x105c09c403b9912 0x231c23080ed05d2) (w 0x1c6c3af404f91da 0x1a6196884880bb 0x15f2035c9d116e1 0x3b436385ab12b2))))) (q (q (q (q (w 0x261c13f407392a6 0x1de0d6828280eb 0x18b41c4858f0f05 0x29b44fe851708c2) (w 0x1ba041cb710e9e 0xb14253405180a2 0x1be4ac86a713ee 0x3732053c1f7001d)) (q (w 0x33a059c4610a2e 0x2d60dd8ba50542 0x2ee0d9869f0db9 0x72a05ec95f11bd) (w 0x32e6a380c786ca 0xdf438580710171 0xcb413d8c2d1802 0x34342628d38819b))) (q (q (w 0x3c64758c1a81a7 0x3b4487829f0dd5 0x1314261809f08c2 0x3ce0068a070b4e) (w 0x300207dcb2711d1 0x1c5437c86ad0196 0x7604f801c8197 0x41e26287811a19)) (q (w 0x2074552895b1031 0x27c3b3410b9012 0x22844d088888223 0x27c208ac8e710de) (w 0xebc2b541198d2e 0x27c027888e823b 0x48e1968c48809f 0x49619682ad0d89)))) (q (q (q (w 0x1d5a093c2ff088d 0x175c15c4129813e 0x4de19584b08257 0x2aca0a5c08d0169) (w 0x229c43a8933065a 0x5860468a7e82bf 0x1c044a2810909ad 0x4aa084c9530d8a)) (q (w 0x1bdc1b68c3d038e 0xca419384e10e26 0x9ec16d84b10e82 0x145c41c891310ee) (w 0x4ae07685fd117e 0x219c0b1c32d0961 0x4ae076812b11fa 0x3b419681610211))) (q (q (w 0x5864d588588213 0x23404f85bf0019 0x36605880d88317 0x23220d9c1c10019) (w 0x21ec46388610c9e 0x1dec3b941c19126 0x16c04887dc838f 0x24625e88fb12ba)) (q (w 0x131413d82db18a5 0x33dc21241cb940e 0x74e2628110839f 0x77657f8109001d) (w 0x1aac4a9899f0c45 0x3b443a815f0e0a 0x3c41f7857882bf 0x378a0f0c8d103bf)))))) (q (q (q (q (q (w 0x426025800f0212 0x12dc239848f0205 0xacc321410382fe 0x178401e8683025e) (w 0x5fc081805b09ba 0x22fc28880430f6e 0xc944d1808d001a 0x115c4b287870fb2)) (q (w 0x2ba420c83df0962 0x3504076813110e2 0x162c6a0812b0bde 0x96c26a8420807b) (w 0x1d0c23a81030f52 0x232425e84d1011a 0x1f2c19286fb001a 0x2c9c0b1895b0e82))) (q (q (w 0x2f9413d846d0962 0x22f441488c710c2 0x3b4098803d1186 0x2d946f481e11bd6) (w 0x10e3438108807b 0x77402dc6871191 0x10e01e8deb0086 0x3b443881631161)) (q (w 0x17bc01e80431bd6 0x58c02d41039a82 0x3b408188c710c2 0xf601e80431bd6) (w 0x2d92021c68711dd 0x180c43e403d807a 0xfbc007405b897a 0x222c2f886cd0207)))) (q (q (q (w 0x4ae2e18a3e8213 0x4be62d80f10af2 0x17ac00783ef1249 0x254a0b1c92b0be2) (w 0xb940e8417f8126 0x6841db83b51462 0xca41938dfb10d6 0x1b2434f86931312)) (q (w 0x144c28a80991522 0x8cc11a8237008e 0x343423083890ece 0x1da46978729001a) (w 0x20cc48381df001e 0x3b4208858b11ee 0x746301800c8133 0x256c0f0c4bd098a))) (q (q (w 0x17c40ef800e83cf 0xf40b1809903bf 0x40c43140998212 0x26604c88e90be2) (w 0x4240ef81dd1161 0xb4432d41638132 0x19c413985ff1a7a 0x29b43c789590c2e)) (q (w 0x3004385870d0e1e 0x23bc12d832d0c5a 0x4bc343856d0f5a 0x23a42f8800f01e2) (w 0x42404c816311da 0x2ba42024099807a 0x42604c803d10e2 0x223c571895b1101))))) (q (q (q (q (w 0x16e44a9412f80b6 0x1a6c31f87730d96 0x188c3a0416384f6 0xc9c0b182d70f0e) (w 0x162c12d837d0652 0x3ca0b1c27b01da 0x118408882070c72 0x21d413d88fb001a)) (q (w 0xe9c4cb809081e7 0x1eec31d80f30c06 0x57c492866b02c6 0x162c487883710ea) (w 0x3b42f885eb0822 0xf404c8109025e 0x7be16d86368123 0x258a0d9c1b312b5))) (q (q (w 0x7de2468637011a 0x72c088895b10cd 0x2440f781f7001a 0x4c4084812f01da) (w 0x6ca048c099007a 0x237c4328b2705b6 0xf404888ed11d2 0xddc3a040918132)) (q (w 0x223c343815e8367 0x180c1d3817a82bf 0x44264811882f7 0x2c0462f80eb0956) (w 0x342308b61013e 0x1b0c4f489fd02f6 0x96c1b686cd0e16 0x4641284110b16)))) (q (q (q (w 0x118404f82090955 0x109442a839b001a 0x2b8c00887a50892 0x244084815f10b6) (w 0x57a008c03d0132 0x9ec0d9410983de 0x466301863709c6 0x3431b827b0f0d)) (q (w 0x4407681090232 0x460488099007a 0x21544658bd70085 0x21fc476886505b6) (w 0xf404c80910022 0x18dc52981028023 0x204c250832d1892 0x23a44958687125a))) (q (q (w 0x23dc461888b0786 0x4400c8155001a 0x4c42f78c58807b 0x166a021c03d0022) (w 0x1c543be878d05a2 0x9cc3b98a6d1a7a 0x23241038615065a 0x3c4343856d0a92)) (q (w 0x17bc44a800f118e 0x3423088e30be2 0x10c01e80110032 0x48c464409196ca) (w 0x3b42f786870a92 0x2d9400c800d11c6 0xf402180910c6e 0xfbc6e9403d8022))))))) (q (q (q (q (q (q (w 0x4c42f885eb001e 0x2e82021c15511ee 0x140437b83d50e7a 0x283404f87171a8e) (w 0x2f423080430c6e 0x4c406483951bba 0x4400c8155001a 0x14c3ec4043807a)) (q (w 0x2660a089168123 0x4263d280530f8d 0x4c44eb81df0131 0x44021803d029a) (w 0x31dc0488b0e8233 0x29e437740918282 0x3401986871a8e 0xce31b827b0032))) (q (q (w 0x109425e83a30239 0x3b40198449039e 0x18dc04f81170212 0x50409884610232) (w 0x5340a38151001a 0xf420880110032 0x14c3e740338086 0x10c0198dd50f3a)) (q (w 0x440a0814d007a 0x18c00640118262 0x217423687c903a6 0x14bc44b8899030e) (w 0x255a019ca1910f2 0x267c3c386c50cae 0x5ec01ec00d0222 0x217413d85eb1142)))) (q (q (q (w 0x225c50c8033030e 0x63a019c8790a5e 0x338445040438022 0x55c04285eb00aa) (w 0x226428b842302a6 0x15628882391362 0x15bc4a786550ec1 0x1dcc19882070df2)) (q (w 0x18b46428c490bd6 0xf5402a86871152 0x31e42f88dfb001e 0x10c31b827b0e2e) (w 0xc3c2308a190822 0x228c0198019001a 0x225c2978879114e 0x4c400888271136))) (q (q (w 0x2d400740118b16 0x3c017829c8067 0x19f202ac04b0087 0x1cc4fa8d0d035a) (w 0x2ba46f0818b052e 0x230c47b805510e2 0xf0c49588e91116 0x15600889090022)) (q (w 0x10a042c7d1001d 0x12c04240438be2 0x45e2f780548213 0x27d425981ad04ed) (w 0xbc0c585bf106a 0x2f94593800d1bc2 0x202c46388bb10c2 0x1540218131022e))))) (q (q (q (q (w 0x1a1c49940558022 0x444848054822f 0x4663fe860280ab 0x79404680db0fb1) (w 0x24a44ae871d0a0e 0x34341cd851b0c8a 0x16c40dc86a9001a 0xc242148ac7084e)) (q (w 0xfac1fe88d90e12 0x36e47b85730da6 0x34341cd814b13f5 0xf0c420880d001a) (w 0x77449680db0ed2 0x168206dc88b0786 0xe6c4fd411d8fa2 0xb445d2808d101a))) (q (q (w 0x3447a80d312b6 0x34e43b488410bd6 0x36c08e86cd01da 0x1b3206dc0550022) (w 0x48e00880db0056 0x48c0ee86870645 0x36e00880db0056 0x44431811d11d1)) (q (w 0x18c05540db81b6 0x4bc445411d891a 0xac06d80550247 0x16fc686412f8022) (w 0x20d40c5818300e6 0x24ac47b887115d2 0x15cc01580db00aa 0x1d1a039c12f0022)))) (q (q (q (w 0x3884007412f8d4a 0x1cc0a8c5f10297 0x1ce008857300aa 0x54e4338a0712b5) (w 0x4720abc0730d99 0x34344c3415f8262 0x4447b815f001a 0x55c07680db00aa)) (q (w 0x23404f87cc82bf 0x6ce03186d6830f 0x12f40d9895b05c1 0xb6c42341b38c06) (w 0x72e59382e08373 0x6cc00681b902a6 0x36c02a815f1a72 0xcb4458415380e6))) (q (q (w 0x15442a800d12ee 0x54c0ab80ed01b6 0x2514343892682bf 0x6e4423809f0bd6) (w 0x57c69c8855001a 0x154039815702a6 0x2c9c006407381b6 0x15cc46f811902a7)) (q (w 0x218c47688e90056 0x15406d807310ca 0x1ce50d80558022 0x5fa06dc055031d) (w 0x226408c800d098a 0x4401585730316 0x1cc4538879112e 0x269c02a80db10ba)))))) (q (q (q (q (q (w 0x1ce202ac0551146 0x9c01880ad0dbe 0x90451f80b504ca 0xac08940278376) (w 0x378402a80110262 0x344a018c05502aa 0x17ac6e940738886 0x2d60aa813111ee)) (q (w 0x23da029c0530fad 0x44015857302a2 0x36e02a803102aa 0x53409880990869) (w 0x17ac02981bc8133 0xc406d80b50132 0x15421a8141029a 0x2262018c0110262))) (q (q (w 0xc4008802b005a 0xc445189a700aa 0x10ac29185568023 0x1d7c024869e8063) (w 0x142c22c861b0ade 0x13aa029c5b50a22 0x155c23f820b085a 0x14c578867300fe)) (q (w 0x1e3c4e783110062 0x38407486ff14da 0xdf4385870d0e26 0xcb413d85b51802) (w 0x15609580f080a7 0x143404cc04b001e 0x4c40708c670a6e 0x14dc5e040b58022)))) (q (q (q (w 0xdac089c9a301b7 0x23409986c30e16 0x12c00781bb0f72 0x2d60088deb016a) (w 0x2d4122804b145d 0x36c63340b58bde 0x44c258412b8262 0x350400888710256)) (q (w 0x2d66f580b50bde 0x1bfc42780db0fd9 0x3e428540db84f6 0x1bcc3b6861b08b2) (w 0x1b4436c856f0572 0xc9c37d869b0a6e 0xdb457d825304b2 0x2f9413d80db0e16))) (q (q (w 0x294c00783ef10c2 0x230c45e8829118e 0x442da858b016a 0x3a05ac6911bd6) (w 0x131429040db81e2 0x42605a810881e3 0x3409480f11a81 0x15cc00881090f36)) (q (w 0xbda078c7a3016a 0xc0c1638929153a 0x230a084c5730b7e 0x10e05a80f10086) (w 0x10c430879b02a5 0x3c446388bb1186 0x10e00880b50ae6 0x10a037c09f00dd))))) (q (q (q (q (w 0x10450d80110082 0x19b45c240438022 0x3c2f783f7125a 0x2d620180e30096) (w 0x23246f989d50ce5 0xb0405a88c30a92 0x44288852d0a56 0x12e0258a4c816b)) (q (w 0x2d42868583001e 0x2d600880431bd6 0x1542d040998132 0x15605a80991186) (w 0xb0407184b10ead 0x44296852b0806 0x38c25887368133 0x445e084030582))) (q (q (w 0x28e42ff8670816b 0x2324386832d0f1e 0x230c43081c10a92 0x37ac04c8687016a) (w 0x15602a8b5f0086 0x149c5cb82790731 0x1a1c3a280998ae6 0x15cc00880430212)) (q (w 0x11ac14b40b580aa 0x17bc633897681e3 0x2645e081310582 0x15cc3cd800d0d0e) (w 0x10c0088055016a 0x2c0403b84aa8133 0x70438589e913fa 0x116404c886117ca)))) (q (q (q (w 0x4a407886870732 0x15cc05a879b001a 0x104008804300aa 0x440208a1b0022) (w 0x31640aa87a28087 0x4402080430262 0x100c2968bc080ab 0x1540088043028e)) (q (w 0x10e00880411436 0x13344de40559bc2 0xc601886110e42 0x1c434f8bcf0039) (w 0x9ec1b5870b13d2 0xfd42ea812e80e3 0x1e5c3ac85570cea 0x44020805480ef))) (q (q (w 0x1560498b608023 0x26657482db1a71 0x10ec36680e30fe9 0x9d400740b58582) (w 0xc5c0d7819681c7 0x3c64f486ff1372 0x8fa084c0111351 0xdb4122822f0a12)) (q (w 0x241c48c80f10e16 0xc9c4a082290b6a 0x3b416d84b10652 0x13ca078c27b1596) (w 0x1bfc24b4113848a 0x1454390412993d2 0xdb43048c2d0aae 0x1344094870b0e9e)))))))) (q (q (q (q (q (q (w 0x256c47f882f099a 0x12c419380f10bda 0xe5c42b827b05b6 0x252c56580ed1282) (w 0x3c60088109123a 0x24da094c25b0841 0x44078812b8082 0x217a078c0110e22)) (q (w 0x27643c784d70936 0xcb4385870d0dfe 0x443438bee825f 0x19ac6ae40f181e2) (w 0x1c444a08153926e 0x26b2078c01101e2 0x3c607881578022 0x31020afc7790c79))) (q (q (w 0x3384007417f985e 0x1a1c1cb894a835f 0x268c2f688868367 0x236c19a80248373) (w 0xc5413981e90036 0x1c2c04686ff0626 0x57a012c3690876 0x20bc48c8c2d0c0e)) (q (w 0xe846e3415f91fe 0x6f6211842507ba 0x1edc268828112fd 0x18842ac85130a2a) (w 0x17b40de8429113e 0x1c2c3a7836d02be 0x24dc36386c312b2 0x44a0afc2db0e22)))) (q (q (q (w 0x1c2c46d836d04e6 0x250436186ab02be 0x11d4341411385b6 0x6c3b283a103c6) (w 0x116c0898133011a 0xc9419383290372 0x250c4a08937004a 0x215c16d80ed0e22)) (q (w 0x41c59380748037 0x4c44a5801b001a 0x4442b80f1123a 0x2b2c343810901da) (w 0x2fbc008891d0366 0x384109401b8022 0x6c008812a804b 0x1d62fd88e48037))) (q (q (w 0x1d400781530e21 0x6c08480110262 0x96012843a8037 0x55c008812b0035) (w 0x640088ca28037 0x309433a401b8036 0x1a1400d407589fe 0x38411080e481e3)) (q (w 0x41e5cb850c81cb 0x6d206bc0f901ad 0x17ac41840f985fa 0x7240ca80ba8213) (w 0x12e423380d08177 0x2ec15f40d1896e 0x2ee13d8d4701d2 0x162c30184db0931))))) (q (q (q (q (w 0x4ae34788de8227 0x1d5a07ac1cd01e9 0x273c6884133839a 0x3a405d89910dee) (w 0x2c6fc82be8177 0x152432c40098012 0x1b1c30289590d12 0x230c05d8b6112ba)) (q (w 0x24098869d1052 0x2d7c04f827b0b16 0x2d7a005c04114a6 0x104099800b098a) (w 0x21f4028400b801a 0x1534005887b10b6 0x2e0068041039a 0x2c028c68f1bd1))) (q (q (w 0x3604007400b8082 0x3784529802f02a7 0x100c2888bc082af 0x230c46482eb1726) (w 0x2d7c0ab86891bc2 0x15bc0e2415f8082 0x1a8c018c7610062 0x17bc4198907125a)) (q (w 0x162c04b809d02be 0x9ec34483f7112a 0x2d7c0ab81cd0eae 0x2e44ae40978082) (w 0x24b40188049082a 0x57c2f78833120e 0x22542c58b5f012e 0x1d5c13d868907ee)))) (q (q (q (w 0xc60208157039a 0xdc068838f01ad 0x2324024c0670806 0x1a2409888bd1052) (w 0x12f40e6875704f6 0x241c024892c812f 0x12f404b85ef1066 0x2c344827b0062)) (q (w 0x1043ab813102ae 0x1440208deb039a 0x20c655400b8082 0x211c50388650b6a) (w 0x15340e6882310ea 0x23a40e9892a8063 0x24c05d8b608093 0x10440888009105a))) (q (q (w 0x3ca004c27b013e 0x17c400485a7098a 0x3401880490bd6 0x26208854d039a) (w 0x24ac23680630fb1 0x18b447640318786 0x1db44a9861711de 0xafc37b86f30d56)) (q (w 0x200c65a8c4b035a 0x12340468ac70b86 0xc42f8800f0d12 0x18dc2b6857904f6) (w 0x73400486030d5e 0x2242004c00b0b16 0x222c018c6891096 0x24447887f00b6)))))) (q (q (q (q (w 0x2872004c54d0016 0x27641cc8b230726 0x2dc44ed874f08b2 0x29dc34488770a2e) (w 0x7344238a0710ca 0x152024c54d0016 0x3c2f883c31a1a 0x156006809f0a9a)) (q (w 0xc8c06981d9133d 0x1a240fd854d10c6 0x2c006804900aa 0x4c40e6811d0012) (w 0x1562b981508093 0x2402486cd1116 0x230c5c988c88013 0x2d7c3448487117e))) (q (q (w 0x2c0048b6501da 0x13e262804e8093 0x116425b80370bf1 0x22fc46388c9008a) (w 0x13c0068689090e 0x3b413d8049097a 0x245b281330262 0xde0048deb0016)) (q (w 0x3c6f0802f1ac5 0x2401b868914a6 0x3c2f88d0b0013 0x17c43ad88f6806f) (w 0x9ec01e4045801e 0x1b3468f80ed0d5e 0x17201ec8630af2 0x15ec2b783f108fa)))) (q (q (w 0x81c1748dcd0766 0x3b423081110272 0x9ec208809f0256 0x124394800c8093) (w 0x16d401b82290b16 0x2c00480f5007a 0x1292005c009194e 0x24005803703f6)) (w 0xb8d1e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,128655813328993),(1,1950089428668399638),(2,19109538921396585914690949577579896854),(3,36225235698085299616916780016313040927),(4,74961924081166051818340383),(5,74961924144220300864913439),(6,1753174),(7,1425454),(8,1117019714067316767),(9,12215115830),(10,18611220377559431438428876180721778719),(11,128649974784033),(12,1761313),(13,136352328269855),(14,93695994163116321102151711),(15,86749061111011032076836886),(16,623989487689375270816709279792),(18,436958948710481234456654919306464085663766),(19,571992982433491618548262609041),(21,1058472921126355058),(22,1058472918910771233),(23,15235399794),(24,3914965603773635856723658018586682),(25,127005875159086),(26,129205167005742),(28,116012369576095),(29,102815948292142),(32,1794255),(33,9150643533478849101855),(34,119858445303904),(37,13824811039),(40,13826007136),(41,1440709695088790153299303112707174539992682265665383694367),(42,1058472919917543537),(45,74961924220789191112073274),(47,67797768039999964398932169738355474454),(48,34396107108227596510252867912024383510),(49,127008023109785),(50,58337607600939421387718800),(51,309515236545769524621889232925),(52,309521584070535900715809177632),(53,309514329630174497402702463008),(54,58654213782778251633642296189116481565),(55,1042382087327481035551121268767),(56,86062534449152447851824828839845156601116689093091346),(57,13893214353),(58,7708172374925484602595248007774234),(59,39461938150166757315176349699717342854711643226144),(60,9150517408498885935224),(61,19109802617489906722472713629464903711),(62,129205167079583),(63,37782916774043986778521632),(64,869256307243982939),(65,170161290366645055612344402610657182367776),(66,9150643533478244532270),(69,534854176828936409132123234440),(71,127005874454574),(72,557135586673847535387002806296),(76,74962034757124693277745207),(83,1058472918575366190),(89,2535585955985303265378411156332566),(90,41875428426497300379224147635151822870),(91,3166841946426044148029137236295895989476368410),(92,15089702383366206349318),(94,8265123232001669980187),(95,126456052441243),(96,1008893188418953249),(99,52174531574135881825906638357912756270),(100,8265006138415519318049),(101,589389831027239135962893374267281216110614),(102,37361029557394780168056576227783341733437218488351),(103,101716906598566),(104,8523382169133892862102),(105,74962034901257475687391319),(106,9298167906337228292129),(108,534854781291855223646099546260),(109,74961924229784845293609006),(113,1117019716348854318),(114,41875144537137545794730024174260314139),(119,14942272559708702466054),(120,139101107339295),(124,9187316318855106994291),(125,539778430713542864487787716640),(129,129208119910446),(130,64470093344386203849759068954793607185),(131,9298217483321558515866),(132,15704399907),(133,614076294640216583453972627486),(134,12765583798204147130397),(136,284753715345052498620269723679),(137,1121523315238363336),(138,47524647472957889377966116950988480543),(139,136354542354552),(140,1117019716349255887),(141,5111739213405217934749683587407904),(143,96768433111086),(144,1008919579114856481),(145,41210753660610542191288864793415860256),(146,710615365687965782955581202463),(147,9187518980838338584729),(148,4169401060404111015953),(151,6510963002542203947807878729392159),(154,1135036314217209970),(155,299616248522718419313334919194),(161,864778000343957537),(162,864778000343892001),(165,129207784562734),(169,129207784661038),(171,14698528882),(173,105563854987328),(176,296757131670325759187838689644500419346461),(177,11601353006101201503134279967886823547722038141069315061047313),(178,1008911879848984609),(179,106112536551457),(182,10671595665),(189,1058472921126330575),(190,9150598470542459920441),(191,871580820129416288927610495008),(193,14161666199),(195,1040445317067300887),(196,13825671192),(197,8671010108833265868823),(198,12618117929805699014681),(199,12886401088),(203,32040223802814887383883816),(204,105563787370529),(205,56221802917644587175641203),(206,102816619053134),(207,9664471073),(208,14905419600110310195234),(211,1121499123834839191),(213,12081004712),(215,15772024878),(223,1053942378966736919),(225,7121231436405458280593),(227,1670871199909281824),(229,579423642696077408315296374816),(230,1581239),(232,127008090218582),(235,1008911880251375649),(240,1040445321497026649),(243,571990864525631769989467275296),(246,75264635128894884081279129),(250,14698143777),(253,1058472919918043250),(256,138554237534395),(259,19109802617489906538005272892369387551),(262,102816284008621),(264,1135036313882026191),(266,98967926169768),(269,1058470170803470504),(271,138550210420860),(274,37222805897928568520630582733133504544),(277,6369444173129812637842476311650351),(284,1008911880251703329),(291,34712057819312087065533747433459632737751801389090),(292,12550791327),(294,927847086018789407),(299,11806461178465904492561),(302,117269494144196338226946082),(306,98967926202513),(310,9334894774494520754291),(319,10604134430),(322,100617462112370),(323,102816485367922),(327,871575679870109442291643645984),(330,1121523315976298665),(331,8671010161618616500338),(334,1117019716348993711),(335,14315123814493904920648),(339,12953428014),(340,1121499123901980838),(341,7969808679346279465096),(344,8670902060383414247575),(348,767611684168065468537604784168),(350,864777997390716961),(352,1135012671697158205),(356,76170591641860604422783037),(357,1917007),(358,1067473522573025395),(359,1013423727491358865),(369,12802558334100885135386),(373,309521584070576445756839034909),(375,1008892085954682913),(380,963870386419859479),(396,963884131993116827),(401,16913350780),(420,940939013525403961419945697309),(429,9150593953747551846433),(430,1116978477548183583),(442,37782326473739374294351901),(446,284745856294081232413839851546),(448,284754017687187867269845041178),(449,32040223946947669793529928),(450,8633940996796946661425),(451,3911169165216524156934),(452,156547503123621811077211596800599508926496),(462,14942272545964605792262),(463,12027736546106405347334),(468,18136064199188913963876374),(476,11437697482706760646694),(477,129758144454831),(479,102816485294234),(481,981886980864598043),(482,5111707020012651614580096152895518),(486,136904701567183),(487,1040449725315547311),(488,55616786528941771532173456),(489,71284395073505132211378290059744043040),(491,8458388797232750554108603306311706),(505,129207314538655),(507,1135043459364593779),(508,10670530583),(510,15772287183),(513,1277980),(515,129206643695786),(518,1139535512979595432),(524,837769593967476787),(527,34231515423619814515075923824446013471),(537,123159127916625),(538,864778000343646241),(540,126035128862779262621941786),(541,19647258430245742634549270),(553,136903761952921),(554,304929226564932314730192919290513839546400),(557,1139545409791606890),(565,120410819158130),(569,119860996235379),(571,34760011924706101771321366),(572,7084369466306188484638),(577,1017933376915914866),(578,1039917390181825225978125156382),(579,1135026966690013277),(590,73752592536779443454320793),(591,8523377664983972364403),(594,15705309280),(599,1139531116342493384),(600,299616248522722925113529073690),(608,14942407690241203429452),(615,29319808829438023770046493),(619,94905288935630121780789279),(626,9187460451637516640371),(634,1008925627905581208),(637,37783396492986988307603485),(643,1099007517198532722),(647,129204227285038),(660,284754017687192385712879280150),(665,106115557187752),(666,8264938578374802260001),(668,4612208486017445355549),(670,7121289988699447361689),(671,299610809352780439751368302624),(677,3549661868815204458824508392079386),(680,6936818044912748806259),(685,35560540677029360042707556189195206686),(688,284745856257174233466464870422),(690,977394931881746576),(695,194620672491619),(696,11843354666614263267366),(697,129208120270962),(699,15436898419),(700,15705333875),(707,3579439765654531617179110517549393493321203744),(708,1062978720179241074),(714,1540347076943732806),(718,1040455769877454919),(721,299616551934913580619228512281),(724,106390084321065885076029457),(726,50478224155869445255217178),(728,130306356666570),(729,136355079848104),(731,9150296712870456139806),(735,1058472920454709362),(736,792357796619728951528634843168),(740,8670811987840037240947),(745,616567892599378012461369319538),(747,10884029392041627942946),(750,224307486441571),(753,127008023109655),(756,138554371571884),(762,136905640812658),(764,47152719195987748139262007),(769,127008090284239),(773,1135036313881780394),(774,1008927826459050128),(775,864793393506418749),(777,8265123215508995792923),(780,13651113095329869389874),(783,134705409581170),(784,116562259992721),(786,134155586650226),(787,134154512908402),(788,129207784661199),(791,963203790936997240536834424849),(795,1490998),(797,129206509478033),(800,136905641074802),(803,136354878382177),(804,1135041810500321395),(805,129757607059571),(806,1040451924674601105),(807,96718677800160054364004384),(816,8043753311868605218931),(819,614080828111832955135581224991),(823,1058472920589369458),(827,103366643654702),(831,129206173704365),(832,71032952232041246404968562),(841,213857293451270),(843,216056316706822),(844,218255339962374),(845,14315123789751604543522),(848,981870488190722141),(849,224852409729030),(854,3547451),(855,9150625516333104226419),(863,3514653),(864,3547421),(865,3383583),(869,3547423),(870,15704997946),(871,104576326562183576145059869),(872,3187043),(881,124259109585010),(883,1008911880117485601),(884,119861331804371),(885,27808651527870649867649046),(890,29319845686869884500394006),(892,3547447),(895,3383611),(904,1917158),(906,3547457),(907,859166961513258265664530341919),(908,9150404801458388541468),(913,940940819941210074808477777952),(916,129208120172751),(917,11585118278274758623261),(918,579393721486876025016562384936),(919,129204361732241),(920,128105185665196),(925,284755528881373903497283764246),(926,3514711),(928,16926990841650492131721238),(932,3514715),(934,4543799551110257259754182165364767),(938,37783101264017565484982304),(939,13825916982),(942,103367400765086945107173401),(945,102815948218414),(948,1917102),(949,37783212025555599678210098),(951,3449203),(954,1008919576833032288),(955,11812519982),(959,11437526309087280939033),(965,9003029041347177382002),(967,3416445),(968,1121523315238363340),(969,1058472920723611762),(972,299616551565857086562002796569),(976,11812429870),(981,1058458625931321514),(994,1121520564580032626),(1001,41210611604508805926315721856813498400),(1015,7895909108658951888924),(1018,15704752156),(1025,1040437628540108969),(1033,1134973634403524720),(1037,1121511768487010418),(1045,113260301795358),(1053,124807925784691),(1054,129208052793519),(1056,1040449725315604655),(1057,12214255646),(1058,16643981359),(1059,15704965174),(1064,129758144356527),(1065,9298167939323516395550),(1066,127008694264015),(1067,15436529718),(1071,12765561280206010277919),(1073,15705260122),(1076,8523413693780991352947),(1078,869297544567799922),(1081,1121520564311597170),(1098,1687659),(1102,13023919280029776404550),(1111,37783174906860529969782809),(1113,309519769833269774274917711901),(1115,7018337710537631101633530939990094),(1122,15235137650),(1125,8043744286519219970071),(1127,1666451723256750181),(1134,9298122867041077305433),(1154,309514329630138468605683499040),(1156,123709689544818),(1165,6936818046562150465651),(1169,37222805907830878543908830464879026208),(1179,1884366),(1180,539798076791228337436114542617),(1181,8634085150470546735193),(1182,1135036312606572714),(1184,1884334),(1185,1884267),(1187,3579082731498452017181),(1189,15436873824),(1190,9150621011629736509529),(1191,11437373169657520209951),(1192,1117015863091658841),(1193,10551947470165694996502),(1194,309514329630138468605683433504),(1196,3449209),(1197,36574175444400737622622240),(1198,29319698112917294823981078),(1203,986405979695562867),(1204,36574286124865180886564896),(1205,571996609764109550677930729494),(1206,15436333086),(1207,86745039725303814443991066),(1209,15033172015),(1210,2892091),(1211,5030513005690957106148773049131034),(1212,1035907085978312785),(1213,711647912471961630),(1214,37782510941170765541007391),(1223,15053106169082507141192),(1225,13624410271),(1226,571996610391591634844800704626),(1228,1135036313881903276),(1229,9298140883638609731611),(1231,86441553801713007995387935),(1236,15436562490),(1240,1008911880251637793),(1241,123708951281809),(1243,118209782210714),(1244,11437526296992653131814),(1245,11806479192865622130736),(1248,102266998014131),(1249,2629947),(1251,113262248452210),(1252,8670902070828439232627),(1254,299616551934913576221182001177),(1255,3514721),(1257,702623118883299345),(1260,3383643),(1261,29319845736440270149648410),(1263,2580767),(1264,37783211917454912755327005),(1265,29319845686888028321480733),(1268,3383607),(1270,2629943),(1271,19647073926779507122053142),(1273,26297162157928486757777430),(1278,3383639),(1281,12885426223),(1285,9298023808194401697969),(1288,12550668447),(1291,13825720350),(1293,13825998912),(1295,12617998514),(1296,1589806406616612896),(1298,1062978718233223343),(1301,18136064257745605194104854),(1302,8265006138415385100321),(1304,3416411),(1305,9150566931048664883227),(1306,8265123215508592926751),(1310,15704768542),(1311,127005875364010),(1312,127007217606831),(1314,1058445980138340519),(1315,6899870500373311791134),(1316,1134992872366907451),(1317,139098825392161),(1319,116560246309013),(1321,1687599),(1324,12953313437),(1327,12987016787981905428497),(1328,128657894260832),(1329,1135030266030686301),(1331,138554371612844),(1332,123159598211216),(1333,284755830743754298146871984154),(1334,3383667),(1335,3039553),(1337,1116998273120780461),(1338,37783211921949166198521888),(1348,9298275992726473170974),(1349,1711471770639171692),(1351,1116976274834137143),(1353,14020088505352482938909),(1355,711654512695975969),(1356,93695994163116321169399833),(1357,15772278982),(1358,15772434587),(1359,129207314800838),(1361,284755831075917288663650066470),(1362,9150449851754554531870),(1363,96768768606367),(1366,9298140884736309698590),(1367,12685009069),(1368,11745444009),(1371,11812552750),(1373,79169199677487),(1374,1396207697464320022),(1375,2535600816705977789725482202652727),(1376,460560846853634004508767567904),(1378,2332717292293651395036583345496090),(1379,127008023109834),(1381,15436824666),(1385,105565264421008),(1388,123709085180058),(1389,13960339611),(1392,15772016806),(1395,14698152095),(1398,10671595673),(1405,11806461178467179749408),(1407,37782289463144991374442527),(1410,129205569708177),(1411,104576695600647841765367834),(1416,15705047104),(1418,29319698144468883111936022),(1419,240186664156269352916145717279),(1420,134702725243050),(1427,36574175444400187866800160),(1428,100615985504401),(1429,1916975),(1430,8043492068447883051041),(1432,118208171548817),(1439,15839617250),(1441,119307683184793),(1445,8302025743848468324497),(1446,11745411227),(1447,10738720925),(1448,106114617524385),(1449,106113543618705),(1450,8523404687681785553040),(1453,100616052662425),(1455,16644685944),(1456,10551929453568162258970),(1458,14631419994),(1462,284753715308100463677694885914),(1465,1121523315976364201),(1472,309502843506551433487194472470),(1477,1058459723630903455),(1478,1008911880117420065),(1479,127000640020519),(1480,9298167906338033598497),(1481,37783396492999085485949016),(1482,16912449583),(1485,940939013525403965817992208413),(1486,113643491624268673533354039),(1487,2398324453952576544793),(1492,8043645193034236928064),(1493,968388282986971311),(1495,11806461196059701379097),(1497,1121523315976626377),(1509,65289853522526062886723734),(1510,8634040080387332194393),(1512,113812742340767),(1515,309519768837001462063827255318),(1520,129205234262173),(1526,15436341403),(1528,37782916796570231252451357),(1535,11806479192865622130720),(1536,11806479192865622065184),(1538,1040455773166624934),(1539,111829881506892948957519927),(1541,1884207),(1543,130306826453197),(1544,111829918476942290041921591),(1548,16913121404),(1555,1121530463204868153),(1556,103916332564659),(1562,9298212975316300472413),(1568,12987052816778589241376),(1575,1445686270402904102),(1578,1135036313882026186),(1581,123708951314577),(1588,12987070831177165439005),(1596,299616249518986732075724759071),(1602,916113412467674390415538610231),(1603,37783396492986990186684445),(1608,102816753819818),(1609,8375664084311025746090),(1613,1139539913509036205),(1615,1135026963334570077),(1616,123705729687702),(1624,12987016787981905813536),(1627,1008893188419747873),(1630,10603585566),(1632,1135020366399406204),(1637,1761327),(1639,1117015867252736089),(1645,123707340349593),(1649,1058472916629209118),(1650,34760233285634986286137366),(1653,109412682432649),(1661,129207314800841),(1662,1414228700761129019),(1664,129208053055695),(1665,846818694760842776950768074774),(1668,86871083188271),(1670,1117015867252408409),(1678,124806650757288),(1679,16644915320),(1683,111613048217770),(1687,1425515),(1691,1135030263950303325),(1693,864774698855833633),(1694,1040432681274720431),(1695,13960339627),(1697,1040418382992457758),(1699,11437499272096421175318),(1702,10671595670),(1710,138554237378735),(1713,138554237534383),(1720,9150512885652569923662),(1721,9150422813660022513722),(1724,1134992875521319005),(1736,8043649714780571410522),(1737,129207784521915),(1752,1058470169864003759),(1755,8523382168583667310797),(1756,11585253399457786454071),(1759,1116998272919207993),(1776,1917134),(1779,1008911880251736097),(1780,15034073184),(1781,13825949754),(1784,15200680102428179562528),(1795,11409866798),(1797,7084369463005371957271),(1799,96722736381093845670412320),(1801,12765583798203610259485),(1803,284755528844462396549617623062),(1813,1008923974476628057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2533055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26005800900a1 0x44a005c9091bd1 0xf6006803789ca 0x23da004c68d0011) (w 0x23a463c868f0102 0x1042f8888b1256 0x6400681cd0c6e 0x126346800f0012)) (q (w 0xdd200ec6f90039 0x16ec672404f8a3e 0x5c06987170a02 0x129468f80ed08c2) (w 0x64006809f10c6 0x1460e6863704f6 0x6dc0d58d910a79 0x2cb4133872f0482))) (q (q (w 0x1760a088df02ce 0x7a42e283d516d9 0x18ec397823f0bd2 0x18dc00c800d04ce) (w 0x340a040c689039a 0x14743b884c10e7a 0x67c06a8c79190a 0x4c4344808106b6)) (q (w 0x81c2bd80ed013e 0x8a402885b508c2 0x9ec00c800d0822 0x15bc3af81cd0c6e) (w 0x4c402e8461040e 0x104400c800d0b16 0x73431b827b0452 0x2e42040c0510b6a)))) (q (q (q (w 0x28d41ae86890bf2 0x73431b81310102 0x222c01888808103 0xc6447887f00b6) (w 0x1ec098805d1469 0x14404085b50ada 0x64006803104f6 0x10440e680090c6e)) (q (w 0x1a3402080490452 0x12602580318d1e 0x37a46f08b0502cd 0x12400780310012) (w 0x5c53040318d1e 0x5c47a40499a5e 0x270415280d8802f 0x1cc33784830516))) (q (q (w 0x17c40a781670fb2 0x3c4628769008a 0x640a08131039a 0x8fa022c0310012) (w 0x1fd413387d90386 0x5240a781670bd6 0x1a2409a84a5002e 0xc40048041008a)) (q (w 0x59c582800e8063 0xc46f48de114a6 0x17c444540098012 0x2634780088063) (w 0x132000c00111e9 0x1ac44c78cb114be 0x1c42022c6990d46 0x1a246ae404b8012))))) (q (q (q (q (w 0x25040258009126e 0xe1c60340098012 0x2fc09d404b8142 0x22442d4888a809b) (w 0x207a028c87f0f4a 0x203c3cf88190b52 0x13140e8881480b7 0x214c5c985ed097a)) (q (w 0x9fc40e8819103e 0x24408868d0d12 0x2d3c201405d8082 0x24b4445892b09f6) (w 0xe9c5e8407391d2 0x1d4419984388103 0x25e41e89408127 0x20ec54d409d839a))) (q (q (w 0xe414b8d6315c2 0x30a45a980648073 0x120c0c189c10516 0x1cc0408573052e) (w 0x27401c800f0be2 0x1a3402e8041039a 0x23458a40658d12 0xe6c214800d1a1a)) (q (w 0x2f4456d8081027a 0x438885eb0276 0x1743468065094a 0x17600481cd1086) (w 0x285a032ca9d0275 0xfcc00740738012 0x3fc1f689668103 0x3845c0821e8177)))) (q (q (q (w 0x4ec04681ad0806 0x3c09e8ae114b2 0x285c6f58a5304f6 0x2fe004805d0d12) (w 0x2fc069c05d1bc1 0x2fc02e882a817f 0xbc03240d58012 0x34c05f80d500ba)) (q (w 0xbe00481cd1086 0x17e45c981810b6d 0x2d54301405d903a 0x6144bd855b017f) (w 0x205440881cd0302 0x1e42069c8190bda 0x273c006805b0c76 0x1cac1ba870508c2))) (q (q (w 0x2ab402e80d30fc2 0x17b440a8689103e 0x206413d8041101e 0xbc00488071022) (w 0x223c2928b9280b7 0x2a6202ec88b1122 0x34e47687cf05be 0x253202ecd7300b9)) (q (w 0x247a06ac4bd0c06 0x1d643568acb1736 0x1d443c7874f13b2 0x35414780bf01af) (w 0x1b3a06ac5ed0806 0x1bdc3a780d313b2 0x3466783d3051e 0x100c02e8c9f01aa)))))) (q (q (q (q (q (w 0x24b427d88e881a7 0x100c02e80d31256 0x10f4491803c80bb 0x155a069c9a90f4a) (w 0x327c4bc87f701ae 0x237445987ce81ab 0x35e64f87ef098e 0x3663f887e30711)) (q (w 0xafc31a81c9032d 0xc4433985d91a8e 0x1f3c1998a93012a 0x364367827b11de) (w 0x1dc43ca89d9119e 0xf4c3a786f70e0a 0xdc00680d7051e 0x17b4069827b01aa))) (q (q (w 0x34e64f84110be2 0x2a4c1fd84d30705 0x1e340878e1318d2 0x1bfc35f8749139e) (w 0x39c395845f0e0a 0x24b4474833306ea 0x241c20c87d90ff6 0x327c02e80d31116)) (q (w 0x10440e680410d12 0x5bc0bc81750b6a 0x252a02ec02f00b6 0xdd447d8461007a) (w 0x1a2447e8a6309f6 0x1fcc13d804111be 0x16c0b7805d1102 0x2451e405b805e)))) (q (q (q (w 0x894006405d80b6 0x32069c9510d5e 0x104069803708aa 0x7342bc89430bd6) (w 0x5bc0ba805b0002 0x16c252802f00ba 0x254202ec07300b7 0x1f7a039cd710bde)) (q (w 0x2d7c4b482eb05be 0x1a341fb840300e6 0x5bc0ba86891bd6 0xbc02e81790866) (w 0x16e02d8de900b6 0x17c402ecd63001d 0x33f431240d38ae6 0x1d6431585890d5a))) (q (q (w 0x2fc463489cd0ba2 0x35e44a8892b0666 0x34c44587d9125a 0x10ca069c4030ae6) (w 0x25c069842907fa 0x9fc0ba817902de 0x16c0178009039a 0x3a04bc68d0d12)) (q (w 0x1546f440d383f6 0x16c04b88f71296 0x39c049855480ab 0x218c4a887f50646) (w 0x5d40b78689193e 0x378413f86cd0082 0x16c01780090bd6 0x129434680550002))))) (q (q (q (q (w 0x1d74477402f80aa 0x6343eb40558fbe 0x99c007405b924a 0x25e0fe800e8127) (w 0x3a06ac1f3001d 0x6ec00740d783f2 0x3ce0db800e81b3 0x3a07ac261001d)) (q (w 0x2abc007410f83e2 0x4ae570800e823b 0x3a098cab1001d 0x2eac0074133944a) (w 0x4e6553800e826b 0x3a0a7ca3f001d 0x324c0074151841a 0x59e14e800e82bf))) (q (q (w 0x3a0b7cb51001d 0xa5400741759aba 0x6066d8800e82f3 0x3a0c2cc9b001d) (w 0x34f4007418d8632 0x65e158800e832b 0x3a0d9ca47001d 0x214400741b59716)) (q (w 0x6e61148994836f 0x3a0ddc249001d 0x1cc4007407980f2 0x7062a5800e837b) (w 0x3a0e1c265001d 0x20f4007411b8236 0x7265a6800e838b 0x3a0e7c3cf001d)))) (q (q (q (w 0x66c00741d18592 0x74e4e3800e8337 0x3a093c127001d 0x200c00740cf819e) (w 0x7761dd800e83b3 0x1a020efc535001d 0x8a402441e38452 0x3e607c800e8093)) (q (w 0x3a0f2ca41001d 0x2104007404d809a 0xe601c800e83df 0x32007c027001d) (w 0x244b640278032 0x7ce5448c1083e3 0xbc0a081cd0099 0x27400085f703e2))) (q (q (w 0x17ac5c98d42809b 0x131450b804110a6 0x204440c881d103e 0x13401780270012) (w 0x55a04ec6890d1a 0xbc00080190176 0x10444a8041013a 0x145c23b829682af)) (q (w 0x24b4070808d0306 0x4ec5a988e91a1a 0x9c00c819f0be2 0x504344803902ae) (w 0x134346809d005e 0x401c8973039a 0x1340178141039a 0x4e201cc689013a))))))) (q (q (q (q (q (q (w 0x17dc026c19f0126 0xe404e802f0282 0xe601c85b5094a 0x4e62b68c070ae5) (w 0xbc0a08a530099 0xe46f48039013a 0x7340048842805f 0x2e3c3bf4009805e)) (q (w 0xe60d68a2a805f 0x218c1cd846113e5 0x22026c08d035a 0x6c4b640098d1e) (w 0x3bc0d0409d8012 0xe6c4fe859481df 0x33ec54f874f095e 0x55e26283e702fe))) (q (q (w 0x5fe60582b70389 0x12c20cfc17315cd 0x2004524856107f2 0x5dc57341f185b6) (w 0x7e63aa837c83ef 0x23437f8db9027d 0xcb45ff8bd70e16 0x5a40b687a483f7)) (q (w 0x244408879145a 0x17c457f88e882d3 0x1f6416c806a83fb 0x2cc44b406b9c56) (w 0x277c26b40b39132 0x27c0594205933e 0x25400140b39012 0x1543ef873f05b2)))) (q (q (q (w 0x20044cd8ac48007 0x11840018aed0582 0x2445488fd11de 0x131c39d400384f6) (w 0x1fac57687c91c16 0xe001889080ab 0x25616c809517ad 0x81e1b489ed129d)) (q (w 0x48e004812310f1 0x207440884c50215 0x382c0308e168217 0x2ea45768dbf0f92) (w 0x226444b84c50712 0x104415b8827114e 0x3ee07d88ec80c3 0x82657680af1a99))) (q (q (w 0x3ec46f420b856e 0xcac304837c81f7 0x34343ff8a330fa6 0x3ec230800903c2) (w 0x2c9c3ff420d801a 0x11841068ac1099e 0x4da07dc00d01f6 0x3ec47d87f30c26)) (q (w 0x42c030820b01f7 0x1042c585b5001a 0xadc0bf80430246 0x1860bf87290012) (w 0x5fc091c043142d 0x1cc6f441378012 0xae419485d680e7 0x1c5437c8257175e))))) (q (q (q (q (w 0x1d6441987b70fb2 0x15644ad85810c62 0x36fc0398b5f12d2 0xadc0b6843315da) (w 0x82e6f4827b0b16 0x100c19580e70961 0x286c5b2820b16be 0x1846f581370102)) (q (w 0x48a030c17f0012 0x48e0bf817b0012 0x306209bc171169d 0x100c5b28b5f09f6) (w 0x2043438deb026e 0x1840bf817b0246 0x7cc537864e8247 0x1044078687103e))) (q (q (w 0x202450b881d001a 0x240bf8043100e 0x182105c12300c2 0x584448420d8d0e) (w 0x4dc3f48041041a 0x223c10580611bd6 0x14a20b0c00910f2 0x1042658897000a)) (q (w 0x224c3e48e0b0fd6 0x17bc0bb817102fa 0x3445388a302b6 0x1a1c0f84005856e) (w 0x4dc0fd811703f6 0x1c640278932822f 0x23b42308aed0d0e 0x2ec08b8a8f05b6)))) (q (q (q (w 0x82c0b0827b000a 0x48c00680610012 0x270c1b34005856e 0x1ddc0f482450622) (w 0xb440840619c0e 0x240bf8043000a 0x2afc3b78484805b 0x207440f81f3065a)) (q (w 0x9c020880f0d0e 0x202415b881d08f2 0x10c403802d142e 0xb6002800902fe) (w 0xa404b89c90255 0x2409040978276 0x140a0802d012e 0xb404b8dea8177))) (q (q (w 0x62208bc0050282 0x25c20181f702b2 0x14e420141238282 0x118434383f71832) (w 0x56c5a7812316ca 0xb404b80bb022e 0x1401381410012 0xb62c38068800b)) (q (w 0x278c2ab8975018d 0x2ee0188004812f 0x45e0048a030009 0x294a05fc0bf14a5) (w 0x5b43fd85610bc6 0x5fc0218cbd017e 0x2ec2f882db0012 0x167205fc005022e)))))) (q (q (q (q (q (w 0x128c09c8b9d035a 0x27f453689591372 0x48e385870f13d2 0x1b442b782311545) (w 0x2bec1b6832704ba 0x162c2da84610246 0x294a091c2db04f6 0x24b409188e902ae)) (q (w 0x2fc0068d0d00d2 0x17c4419890711ee 0x2ec0bf800505b6 0x1a60028845022e) (w 0x170205fc17b14a5 0x34343892d005a 0xadc16d85f1017e 0x9ec004817f000a))) (q (q (w 0x211408b80690176 0x6644b9402d800a 0x10c0028cbd00d3 0x2fe016800902fe) (w 0x1be4356822b1375 0x18a2091c32d0e2a 0x186430b88e90ada 0x24b440981230ee6)) (q (w 0x9ec2f88a530d0e 0x1416d80bf0176 0x211408b802d004e 0x1dcc0254005800a) (w 0xb65eb81230136 0xafa025c2470aad 0x2ba04dc0a10362 0x194138813f02e6)))) (q (q (q (w 0x3cc0d58a45153a 0x1962b9818501c6 0x15cc08c807312d5 0x12cc0528dbf011a) (w 0x240218ce3052e 0x5fc00285bf056e 0x1a1c032811916be 0x15cc004804319c6)) (q (w 0x10e00282b702fe 0x1962b981b90b7d 0xe440d285b303c5 0xa5c241846f0516) (w 0x1942b98a530c52 0x5fc002804300e7 0x15cc02e4043856e 0x5fc00282b700e6))) (q (q (w 0x12c1b540058086 0x10e385874f0f1a 0xc4418981eb01dd 0x12e4f486ff0136) (w 0xaac53981d50355 0x27045e5407381ba 0x26e2b986e3052e 0x2664050c6850009)) (q (w 0x2bc1f08c54815f 0x10452940af8142 0x2842f481dd0177 0x9ec1968a6a817f) (w 0x38460c8deb1436 0x10246db84590a1a 0x7741668a67181e 0x15b4050817f0012))))) (q (q (q (q (w 0x2ec05f83e1015e 0x2ce05988a8815f 0x1ee40f807b11dd 0x17c231875500e1) (w 0x1d643b980cd0c36 0x32c16982d70e7e 0x203c41688cb040e 0xadc00688e911c2)) (q (w 0x71a038c32d04f6 0x145c09c88190eaa 0x162c2da8071040a 0xcb42b6827b001a) (w 0x204410288de8177 0x16d4059807b0176 0x2ee2b6827b001a 0x6da05fc1690191))) (q (q (w 0x7e2064c0a10bd2 0x121c20f800701da 0x37a460c8a1b142e 0x37ac2da800916ca) (w 0x27bc0c440078142 0x6b4122808d014a 0x192c09581af027e 0x2bb420140a5967e)) (q (w 0x37604a804f0312 0x9ec052800d08c2 0x1c60c8a1b16ca 0x17a405780091bd6) (w 0x285a052c0c90142 0x37a450d81550332 0x29600480c9014a 0x61c37a803f0739)))) (q (q (q (w 0xce457681a1100e 0x1c543e3836b0582 0x1d6416982d905ae 0x14421e812904b6) (w 0x224443f87a50a2e 0x220c43c888b1102 0x1460bf8009104a 0x32600483c51021)) (q (w 0x38e002803702fd 0x20b403880cd0bb9 0x23a447088ef11be 0x58c3de4071801a) (w 0x81441c8913125a 0x5e40d5829300e2 0x38c00680bb0166 0x162c2da80090192))) (q (q (w 0x1044002865102fe 0x29431d805104f6 0x8205dc0a1015e 0x3841608a630702) (w 0x12f427a8b4315da 0x2b4c0ed86490cd2 0x165c3bb824504e2 0x101c2e281e90b22)) (q (w 0x108c213863b0012 0xf741c985b1006e 0x14405d8037001a 0x18ec05780a1000a) (w 0x2e3201bc17f014a 0xdc4d8816515da 0xde05280090c76 0x1841b481ad189d)))))))) (q (q (q (q (q (q (q (w 0x186598818905b2 0x1d543568907018d 0x155c48289550eb2 0x121c19680610866) (w 0x46c5b28de91832 0x37460c406184f6 0x3450d8b6508c2 0x37ac003827b00c2)) (q (w 0x2840bf85b50012 0x1860048a1a800f 0x1846f48155142d 0xdc00380a58242) (w 0x10a01bc0af0012 0x130c16982d70096 0x9ec1c484bf005a 0x23a401e8517065a))) (q (q (w 0x20cc48388a3125a 0x244b980310be2 0x140bf858b0b6a 0x75a016c4110142) (w 0x1a4004803d8be2 0x294c016c009005a 0xde05780370097 0x3541f3867f156d)) (q (w 0x2ee07180af806e 0x2cc230804f00a9 0x9ec28b80bb001a 0x21e444c88a9112e) (w 0x2bc05082b70012 0x14407a8ab680ab 0x2bc01b80d50142 0x1bac261829e80a3)))) (q (q (q (w 0x3b4088809f0da2 0x1ec40f84610ade 0x1ee13d891311de 0x81410382d300e1) (w 0x1c6196800d04f6 0x1ec038850f0789 0x15400680370b16 0x2ec20880510b6a)) (q (w 0x240bf80a1015e 0x23f4038881080f7 0x5fc2c585b500f6 0x14402a80af0142) (w 0x27a41dc40718176 0x30041be870b01c2 0x381c1968245035a 0x340388003156e))) (q (q (w 0x154028827b0176 0xdc05080d5015e 0x1460048a028007 0xe00180410059) (w 0x18ac5eb8593184d 0x3443b5808d0eee 0x15b433f87ab0ba2 0x13a40a983ed03ba)) (q (w 0x20450b88af0312 0x286c196827b01aa 0xc6f58c1914a6 0x5fc00280a1006e) (w 0x17c39140558012 0x33439f87590f2e 0x17bc45e88290196 0xcb410382d3013e))))) (q (q (q (q (w 0x54029405f84f6 0x17c41989071186 0x16d410382d305ae 0x2fc200ac32d04f6) (w 0x67c20185d10866 0x5450b8aed03ba 0x3404a82030312 0x286c6f48c1900aa)) (q (w 0xdc001858b1bd6 0x294c004817f0142 0x12c00340158006 0x182001c003002a) (w 0x7d450b40078082 0xc0038de902aa 0x6b400e40078082 0x202442f811f0e96))) (q (q (w 0x6d428b846103be 0x21e444c88a9112e 0x9c0a080a10012 0xdc06a80070006) (w 0x7600480be802b 0x66406a81df156d 0x2f401c811e8097 0x9c0ef8811013e)) (q (w 0x1fcc5a7801d01aa 0x237c1968461009e 0x7413d804b11fa 0xdc0508009002a) (w 0x1c00180270282 0x292003c007005a 0x1a2c00380030012 0x5fc0698003800a)))) (q (q (q (w 0x34a003c88b0be2 0x560bf800300a2 0x34c00a81fd1729 0x15cc3428211000e) (w 0xc2da8d43000a 0x15cc0a9400782fe 0x254a00ac17f0006 0x2c5b28c19024a)) (q (w 0x1a140048a1b002a 0x1c6f5818b000a 0x5fc00185b51a86 0x1fea003c00714a6) (w 0x9cc027809b02d6 0x11640c1846f0dd2 0x23a403582970906 0xc450185f1125a))) (q (q (w 0x844069806512e6 0x142b986850012 0x1c00182b702fe 0x15cc342805c800f) (w 0x294c001817f000a 0x1e002868b000e 0x11bc0d483931331 0x2e14b84830516)) (q (w 0x562b986850422 0x1400380191436 0xc0bf8009056e 0x740aa8de8803b) (w 0x6400a85b51a86 0xadc0bf80050006 0x3fc0834015800e 0x762b9868507da)))))) (q (q (q (q (q (w 0x52005c5730015 0x64005801d0d16 0x5fc0028685000e 0x6a001c003056e) (w 0xc38840058d16 0xc0048b10800f 0x565d981128017 0x1b34020820901f5)) (q (w 0x1abc0048011147a 0x1c0018de10af2 0x460058687056e 0x562bc80151bc1) (w 0x183c08680e705c5 0xc36680090fea 0x463428010803b 0xb600480f11479))) (q (q (w 0x724020804d17a1 0x9ec016813b027a 0x5040138de10d9a 0x12008c0030022) (w 0x104431402d8012 0x540068205006f 0x37840038a3d0036 0x1b3413d80110646)) (q (w 0xe600480031622 0x1d5404b860100fd 0x1f5c57687f50a4a 0xcb42f5890311ea) (w 0x72025c1fb05b2 0x104576886308c2 0xb6402588f70fb2 0x7ec04c8015001a)))) (q (q (q (w 0x446f083230072 0x1c36680091622 0x26434582b70006 0x1b34588803903f6) (w 0xc15b80090646 0x2bb415e40158022 0x17ac47b82ef1a76 0x28f200ecb11002e)) (q (w 0x16004801d000a 0x4f407085ad0391 0xcb413d80050276 0x50419186cd1622) (w 0xc0048011002a 0x722008c0031656 0x1b3200ac08d157a 0x2d3c40c40398006))) (q (q (w 0x79c47a404b85de 0x378468f85eb05b6 0x13600380030016 0x4d45e880590ac9) (w 0x13e1d38603039e 0x82430786a10a7d 0x3784020804f001a 0x23dc4518003056e)) (q (w 0x2400d88191256 0x1c001804d1656 0x1342f58016809b 0x12c45140178006) (w 0x6c0268141002e 0x12e34280178012 0x4ea026c4e90c05 0x11ac24e4015802a))))) (q (q (q (q (w 0x1934320853109da 0xc0258322809f 0x14e1e68de080a3 0x273c3da803f0089) (w 0x2d438980e9009e 0xcb40048bff0876 0x240c02581091bc2 0x17ac029800d013e)) (q (w 0x5c005800700a2 0x11600180110072 0x100c313827300cd 0x1934027864108d6) (w 0x1b0c05c8b60809f 0x1fc385803f131e 0x13c1c287b51802 0x12fc02282d70e5a))) (q (q (w 0x4246f080090986 0x17ac029800d1206 0x5c005800700a2 0xfe00180110072) (w 0x96196802517fd 0x1ed4082801f0c5d 0x7e481804f070a 0x130c01f82d30089)) (q (w 0x4246f08009003e 0x17ac029800d013e 0x5c005800700a2 0x7e00180110072) (w 0x30d436187551be1 0xc15b8009022a 0x9201fc5eb065a 0x7c49d87d705b2)))) (q (q (q (w 0x34025809f007e 0x1c02885eb00a6 0xc01c80170016 0x1fc30089e2803f) (w 0x9619685250eaa 0x350c01282090fe9 0xadc2f58053003e 0x2c00b80390022)) (q (w 0x460018051000e 0x25ba00fc0411bc1 0x218c1e1899f0a2e 0x5c026800d003e) (w 0xe4028832d000e 0x444908de10016 0x10449c401f8006 0x144005801f0fb2))) (q (q (w 0x7e00880031bc2 0xb5c05b86c100ed 0x155c5ff8c0105a6 0x70421c806d0e1a) (w 0xcb43fd8d7901ce 0x1aa012c9071066 0x104431802515da 0x7c40c83cd001a)) (q (w 0x1446f080111242 0x5c001804b0072 0xc25280070016 0x2400e80031656) (w 0x5e34380118006 0x560bb80151941 0x1f5c02d802f0cbd 0xda00fc00d179a))))))) (q (q (q (q (q (q (w 0x1fd400a801f0692 0x27643c78959026e 0x1c3c4f486ff13fa 0x193c42a870b0e1a) (w 0x28f46f083231a3e 0x2400d80070132 0x2c0088039056e 0x443458003002e)) (q (w 0x1fe2003c0031656 0x1a00ac7b502ba 0x316a002c003000a 0x4dc00a80179326) (w 0x440018de10bd6 0x2c00280070282 0x1edc5a789d2802b 0x5c6f0401f8282))) (q (q (w 0xc0058015003e 0x1400381410022 0x4c323894a8007 0x215a002c003013a) (w 0xc00940078006 0xc08188048017 0x4600280090036 0x4400581970065)) (q (w 0x36c4234011800a 0x1400180110af2 0x2140098ce28023 0x6c0028011147a) (w 0x2c008c0030012 0xc442ac88808027 0x1c2c38986ff139e 0x4b4139832506d6)))) (q (q (q (w 0x29a40678089032a 0x1640c9860d15a6 0x4ec1228ccf0852 0x28c0f480231a7e) (w 0x7240f287770152 0x3640478033029e 0x2400280110026 0x143428174800b)) (q (w 0x4e34280048023 0x3002008c0110e21 0xcb428b8755025e 0x104432801310ee) (w 0x216c4388867100a 0x4e001800910ba 0x37a00ac0110206 0x21c02b805909da))) (q (q (w 0x8540cd862105fe 0x1ddc0878d3f015a 0x301407c8033029e 0x4c00a80d90af2) (w 0x2c009c0050022 0x34fc02c819a8017 0x7243bb810f0276 0x4c00580d9029e)) (q (w 0x34c423400b8022 0x4e00180110016 0x39409682c10751 0x187c2e980c3018a) (w 0x6f40bc80c90c1a 0xa140d581c31416 0x8c05682ff032a 0x60c0f4810f031a))))) (q (q (q (q (w 0x53c3bb81e5011a 0x7bc36680090066 0x1a1406c80d30082 0x1400580110026) (w 0x224505812c8017 0x29a4569860d0326 0x4ec69f802300b2 0x724703877703ca)) (q (w 0x364342800b024e 0x2400280110026 0x1400c8d00800b 0x3c6f3400b8e22) (w 0x18dc00c81411362 0x4ea007c0090006 0x2c06c800f0392 0xc00281410c6e))) (q (q (w 0x2e04e868b000b 0x1c0cb8bed027d 0xb400240078016 0x1c42005c0031086) (w 0x40c0054007800e 0x6c51e400f800e 0x14345800f0012 0x72456c8d3e801f)) (q (w 0x2c06c800f1c0e 0x302c002c007000a 0x2e2f88004800f 0x3e004801b1032) (w 0x46001800b10e1 0x63a009c0310009 0x5e00880158012 0x341cd889d1881)))) (q (q (q (w 0x2b1c213842911d2 0x17c41f583fd0082 0x25cc003800503c2 0x2a7409f4019800a) (w 0x1a4422d85070306 0x1c2da80090ae6 0x64422401b801e 0x1200cc01b000a)) (q (w 0x6600c801b9656 0x1e6200fccdb0fb1 0x204c00f832d05ce 0xc400a85f1125a) (w 0x1a1c002817b001a 0x4400780070032 0x1f3c64387be803f 0x1e4c01540238fbe))) (q (q (w 0x6c00c8007003e 0x6442280048033 0x5045ad86e68033 0x8a00fc141169e) (w 0xc400a815916b6 0xac2018027000a 0x1a1c0a08b4f0082 0x6431b800f003e)) (q (w 0x211400480070006 0x1a14007c01b000a 0x24b44be88e88033 0x64002800b11ee) (w 0x32f400980170082 0x2e007868b000a 0xe2455d8b291c55 0x23a4496851712aa)))))) (q (q (q (q (q (w 0x10a400685f11066 0xfac1fe8041158e 0x162c20880150026 0x1a1400289730b6a) (w 0x1c007800b0022 0x2dcc1f5821a8027 0x44009857310e6 0x145958007001e)) (q (w 0x7a002c00f0d16 0x1400186370d16 0x16004800f0016 0xe00280030ead) (w 0xc0028103126d 0x146f0800514a6 0x1617980ce8007 0xc54b81490365))) (q (q (w 0x261438002800f 0xa005c33d0005 0xd0c001400f868a 0x4e0ff80028023) (w 0xa00ac1010005 0x3dc001401781fa 0x6e1a080028033 0xa00fc31d0005)) (q (w 0x35c00140238696 0x9e1a38002804b 0xa015ca1f0005 0x2f84001402d9632) (w 0xc60998002805f 0xa019c7c50005 0x324400140378076 0xee69380028073)))) (q (q (q (w 0xa01fc5330005 0x54400140459036 0x1360af80028097 0xa027c7630005) (w 0x364c00140518cee 0x15648d800280a7 0xa02bc5510005 0x1f400140598302)) (q (w 0xd601a800280b7 0xa02fce0f0005 0x67400140618b92 0x19e206800280cb) (w 0xa035c2a90005 0x34dc001406d834e 0x1de136800280e3 0xa03dc1b30005))) (q (q (w 0x6ec001407d90da 0x2061df800280ff 0xa03cc0790005 0x29c00140859422) (w 0x2260e88002810f 0xa047c2010005 0x4c40d5400383a6 0xde0408037012b)) (q (w 0xdac42e8b611011 0x1c4204bc7150d96 0x3c04a4099838a 0x17e16d805e8137) (w 0x104403285770295 0x26638889370132 0x226447b81cb10cd 0xde0128036813b))))) (q (q (q (q (w 0x29d201fc1d9007d 0x207c54487e10a3e 0x2864048aa5101e 0x2c4403781cb1a19) (w 0x344238b610d8e 0x218c5188b0680df 0x211c5b086c50646 0x42a051c403147a)) (q (w 0x347c344868700de 0x1c252406f801a 0x10d4003c4030d1e 0x381c41d8426814b) (w 0x26a02cc0590076 0x1de012805900ee 0x24f204dc03f0d21 0x9c2053cab7043a))) (q (q (w 0x20ec0d7811d1366 0x26c01f8e0701e6 0x26402c80770c16 0x5401b4077804a) (w 0x286c2b8805e8137 0x6b402fc75716be 0x19c00f82730256 0x1dc01a8a9d0d12)) (q (w 0x3472033c037004a 0x2aa005c2a70016 0x11cc33084bb09c6 0x87432585e90726) (w 0x1a44703883b156e 0x9454e80350016 0x2a6033809b006e 0x25c3a585ef116d)))) (q (q (q (w 0x344bb81af048a 0xc9400580a10152 0x6404d8a9d01c2 0x19c01b8077006a) (w 0x28637a8de8812f 0x23425d83d105f1 0x10cc5318a170142 0x17c049868f02de)) (q (w 0x20ec2f4839308e6 0x9cc0958031035a 0x15401d81a9054a 0x25c0d78057003e) (w 0x38400c803500ce 0x1dc04d8a9d004a 0x1abc0374031806e 0xdc07080310af2))) (q (q (w 0x3400c80a30132 0xdc07080990d5e 0x378404d80310af2 0x9455b40318062) (w 0x112441d8424806b 0xfc6f381451c0e 0x64525805900ba 0x64003403b8132)) (q (w 0xdc01880250076 0x5141678ab6800f 0x1c00c8de70286 0x1e0188025006e) (w 0x24c3478019196d 0x174026800b06fe 0x26434481d9054e 0x51c50d400b8282))))))))) (q (q (q (q (q (q (w 0x640a2807b0806 0xc401280370016 0x1e0038de1000e 0x76403e82a70355) (w 0x26cc348400b8132 0x7c312800f0b2e 0x381c04a8009005a 0xbe44ae400f809e)) (q (w 0x293c04e83d1098a 0x29a400680b10096 0x2b1c04a830d0852 0x384014813115b6) (w 0x2b4c0c88a3d00f2 0x3c00c8687156e 0x1c04380250016 0x1d0200fc0370132))) (q (q (w 0x9cc42381bf1b7e 0x34058804b00e6 0x2542b4856319d6 0x2b6c2138ac71c0e) (w 0x28f407080290262 0x7c01a8ad30d22 0x940058037001e 0xc04c8007010e)) (q (w 0x640524003800e 0x26401b80870006 0x4ac2bc4003800e 0x264001816701b2) (w 0x15cc1658064800f 0x2640018167000e 0x127c43480aa8007 0x1a140538058800f)))) (q (q (q (w 0x32005c0250006 0x2c2bc80070146 0xc3428019002a 0x1e01b80e10132) (w 0x1c344ec878f00e9 0x230c3aa836b0e16 0x30646f489470676 0x38450d8a1716ca)) (q (w 0x1a34345840314c6 0x5400c8de10d0a 0x940018037000e 0x2e0278094800f) (w 0x64345868d1bcd 0x1e0018007006e 0x1d32007c02700a1 0x22c17c86f50112))) (q (q (w 0x33ac3c586630cca 0x109c2148a690b2e 0xa456d8071147a 0x6441e68e07002a) (w 0x2c04a81a3001e 0xc346868b0d0a 0x38404c8007010e 0x2882005c025006e)) (q (w 0x330412685570676 0x10cc0388a3d0eea 0xc342824501ea 0x642018095156e) (w 0x21c001868d0d16 0x2c01280370132 0x1a34345801d000e 0x26400380870006))))) (q (q (q (q (w 0x2c01280808017 0x276c1b58898801f 0xf5c25e870d0042 0x165c2c984270cd2) (w 0xe47038245064a 0xa43d0802b00e2 0x1a1400c8025002a 0xcc04c868d0d16)) (q (w 0x38422c85f50012 0xc005800f008a 0x3e04c8007010e 0x29411c801103d9) (w 0x2c00485f5001e 0x1c345868d010e 0x1aa003c0030132 0xc00380d9000a))) (q (q (w 0x302c001c07f0132 0x1e65e8002800b 0x199a004ca530005 0x280c001400b8be2) (w 0x2c001400f8d12 0x3c3428009000e 0x3e5ca80028017 0xce425589fd0085)) (q (w 0x130c25f869b073e 0x2c5c1c482d705a6 0x1a5c47b87250a2e 0x11c075868b0d26) (w 0x27c41989070006 0x23da008c8e908c2 0x1bac28885171696 0x10447484610022)))) (q (q (q (w 0xf34229800d013e 0x2e7c333863b0fb2 0x8dc11988a31a12 0x162c00185b50be2) (w 0x2c004800f0822 0x460018b2b000a 0x18c25e85a30fb1 0x343404140158c06)) (q (w 0x23dc28b8015001a 0x104474868f1026 0x1a342f888331256 0x3c20880030b6a) (w 0x1400580090022 0x18dc00380031656 0x361e680088017 0xfac0478597084d))) (q (q (w 0xe2471582ff00d6 0x23dc02088e90a2e 0x24b4006868b11ae 0x242088b2b1066) (w 0xc2f885f70bf6 0xc605800b0d0a 0x3e1f58052801b 0xba008cccb0005)) (q (w 0x1a441c486a10046 0x20cc0e688f71a1a 0x2a2a00ac8e911ae 0x1fec536802f0f1a) (w 0x15b44f085d10c2a 0x23c49688130b96 0x5434383eb0026 0x235c02088e908c2)))))) (q (q (q (w 0x2cac451892b0022 0x2c0048411039a 0x17c42fb85fb001a 0xa005c0070006) (w 0x122006c00b007a 0x34060801b005e 0x242006c00b0006 0xc2f888a3029a)) (q (w 0x1a3c006800b0012 0x182003c007001a 0x1b402d400b802e 0x2cac0058017027e) (w 0x1a005c0070006 0x26dc00a400d80c2 0x5c00680070082 0x17c452985fd1656))) (q (q (w 0x1c00185fb0bee 0x1c00180690016 0xc2fb80008017 0x2c0e6800c8003) (w 0x1c00b800b0002 0x2142b483fc8003 0x2cac00080070012 0x15cc00740018006)) (w 0x600480050002 0x8b2b0005 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h55 h59 h61 h67 h69 h95 h120 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2533055 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3960,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R Z1071 u81 81),(R u98 Z1936 98),(R u55 Z2862 55)⟩,⟨⟨(R Z484 u2 2),Z4056,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1260,(R u34 Z2132 34),Z3222⟩,⟨⟨(R u69 Z664 69),Z4142,(R u69 Z664 69),(R u69 Z664 69)⟩,Z1432,(R (R Z2302 u47 47) u61 61),Z3591⟩,⟨Z815,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2561 18) 34),Z3860⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z3981,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R u82 Z1119 82),(R (R Z2006 u71 71) u111 111),Z2958⟩,⟨⟨Z532,Z4074,Z532,Z532⟩,(R u82 Z1316 82),Z2174,Z3326⟩,⟨⟨Z716,(R Z4158 u120 120),Z716,Z716⟩,(R (R Z1497 u95 95) u125 125),Z2341,Z3641⟩,⟨(R u18 (R Z900 u2 2) 18),Z1777,(R (R Z2646 u119 119) u123 123),Z3900⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4020,(R u7 Z308 7),(R u7 Z308 7)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2039,Z2994⟩,⟨⟨Z594,Z4109,Z594,Z594⟩,Z1369,Z2226,Z3458⟩,⟨Z777,Z1529,Z2374,Z3732⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1826 98),Z2736,Z3919⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4038,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1211,Z2076,(R u128 Z3108 128)⟩,⟨⟨Z618,Z4125,Z618,Z618⟩,Z1406,Z2255,Z3509⟩,⟨Z793,Z1552,(R u128 Z2477 128),Z3774⟩,⟨(R u82 Z1010 82),Z1886,Z2787,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3966,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u18 Z1082 18),(R u98 Z1948 98),(R u55 Z2869 55)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4060,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1274,(R u98 Z2145 98),(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z685,(R Z4146 u120 120),Z685,Z685⟩,Z1440,(R (R Z2323 u111 111) u125 125),Z3613⟩,⟨Z819,(R u34 Z1719 34),(R u98 (R u82 Z2587 82) 98),Z3866⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z3993,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,Z1129,Z2011,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z557,Z4078,Z557,Z557⟩,(R u82 Z1325 82),(R (R Z2195 u47 47) u59 59),Z3335⟩,⟨⟨Z720,(R Z4162 u120 120),Z720,Z720⟩,Z1502,Z2357,Z3651⟩,⟨(R u82 Z910 82),(R (R Z1794 u67 67) u97 97),Z2665,Z3906⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4025,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1187,Z2046,Z3012⟩,⟨⟨Z600,Z4113,Z600,Z600⟩,(R (R Z1389 u95 95) u123 123),Z2231,Z3465⟩,⟨Z781,Z1535,Z2380,Z3739⟩,⟨(R u18 Z972 18),(R u98 Z1836 98),(R Z2749 u119 119),Z3925⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4042,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1222,Z2093,(R Z3121 u123 123)⟩,⟨⟨Z630,(R Z4129 u120 120),Z630,Z630⟩,Z1414,Z2259,Z3546⟩,⟨Z797,(R (R Z1629 u31 31) u64 64),(R u128 Z2481 128),Z3829⟩,⟨Z1023,(R u69 Z1893 69),(R Z2805 u120 120),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3972,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1089 18),Z1958,Z2921⟩,⟨⟨Z518,Z4064,Z518,Z518⟩,(R (R Z1287 u73 73) u81 81),(R u98 Z2154 98),(R u128 (R Z3316 u120 120) 128)⟩,⟨⟨Z702,Z4150,Z702,Z702⟩,(R (R Z1469 u31 31) u61 61),Z2329,Z3617⟩,⟨Z827,(R u98 Z1736 98),Z2623,Z3875⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4007,(R u69 Z275 69),(R u69 Z275 69)⟩,(R u55 Z1136 55),Z2020,Z2969⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4093,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R u82 Z1332 82),Z2205,Z3385⟩,⟨⟨Z724,Z4166,Z724,Z724⟩,Z1509,Z2362,Z3671⟩,⟨Z934,(R u34 Z1800 34),(R Z2696 u120 120),Z3911⟩⟩,⟨⟨⟨Z391,Z4029,Z391,Z391⟩,Z1196,(R Z2060 u120 120),Z3071⟩,⟨⟨Z607,Z4117,Z607,Z607⟩,Z1394,Z2240,Z3491⟩,⟨Z785,Z1541,Z2448,Z3759⟩,⟨Z995,(R u98 Z1840 98),Z2753,Z3931⟩⟩,⟨⟨⟨(R u1 Z420 1),(R Z4046 u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1234 u120 120),(R (R Z2114 u73 73) u97 97),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u69 Z646 69),Z4134,(R u69 Z646 69),(R u69 Z646 69)⟩,Z1423,Z2269,Z3572⟩,⟨Z807,Z1646,Z2513,Z3840⟩,⟨(R u69 Z1052 69),(R u34 Z1910 34),(R u63 (R u55 Z2815 55) 63),Z3951⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z3977 u120 120),Z185,Z185⟩,(R u82 Z1108 82),(R u55 (R u7 Z1974 7) 55),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z525,Z4070,Z525,Z525⟩,(R u18 Z1299 18),(R u98 Z2161 98),Z3321⟩,⟨⟨Z711,(R Z4154 u120 120),Z711,Z711⟩,Z1478,Z2333,Z3632⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2641 u119 119) u123 123),Z3881⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4015,(R u69 Z282 69),(R u69 Z282 69)⟩,Z1156,Z2028,Z2978⟩,⟨⟨Z587,Z4104,Z587,Z587⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2221 u111 111) u123 123),Z3437⟩,⟨(R (R Z773 u95 95) u111 111),Z1515,Z2367,Z3718⟩,⟨Z952,(R u34 Z1810 34),Z2710,Z3915⟩⟩,⟨⟨⟨Z399,Z4033,Z399,Z399⟩,Z1200,Z2064,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z614,Z4121,Z614,Z614⟩,Z1400,Z2250,Z3498⟩,⟨Z789,Z1548,(R (R Z2460 u47 47) u64 64),Z3764⟩,⟨(R u82 Z1000 82),(R Z1875 u5 5),Z2768,(R Z3936 u120 120)⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4050,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1242,(R u34 Z2122 34),(R u128 Z3215 128)⟩,⟨⟨(R u69 Z653 69),Z4138,(R u69 Z653 69),(R u69 Z653 69)⟩,Z1427,Z2283,Z3579⟩,⟨Z811,(R u128 Z1650 128),(R (R Z2539 u81 81) u97 97),Z3849⟩,⟨(R u69 Z1063 69),(R u34 Z1922 34),(R u63 (R u55 Z2823 55) 63),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3963,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1076,(R u98 Z1937 98),(R u55 Z2863 55)⟩,⟨⟨Z497,Z4057,Z497,Z497⟩,Z1262,(R u34 Z2134 34),(R Z3228 u125 125)⟩,⟨⟨(R Z667 u73 73),Z4143,(R Z667 u73 73),(R Z667 u73 73)⟩,Z1436,Z2307,Z3593⟩,⟨Z816,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2577 82) 98),Z3861⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z3983,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R u82 Z1120 82),(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z544,(R Z4075 u120 120),Z544,Z544⟩,(R u82 Z1319 82),(R (R Z2191 u47 47) u59 59),Z3327⟩,⟨⟨Z717,Z4159,Z717,Z717⟩,(R (R Z1499 u95 95) u125 125),Z2343,Z3642⟩,⟨(R u82 Z906 82),Z1778,Z2647,Z3901⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4022,(R u7 Z309 7),(R u7 Z309 7)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2041,Z2995⟩,⟨⟨Z595,(R Z4110 u120 120),Z595,Z595⟩,Z1370,Z2228,Z3460⟩,⟨Z778,Z1532,Z2375,Z3733⟩,⟨(R (R Z969 u67 67) u81 81),(R u98 Z1827 98),Z2745,Z3922⟩⟩,⟨⟨⟨(R Z404 u71 71),Z4039,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1213,Z2080,(R u128 Z3109 128)⟩,⟨⟨Z621,Z4126,Z621,Z621⟩,Z1407,Z2256,Z3521⟩,⟨Z794,Z1606,(R u128 Z2478 128),Z3816⟩,⟨(R u82 Z1011 82),(R u69 Z1887 69),Z2788,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3969,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u18 Z1083 18),(R u98 Z1949 98),Z2872⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z4061 u120 120),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R (R Z1282 u73 73) u81 81),(R u98 Z2148 98),(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z690,Z4147,Z690,Z690⟩,Z1441,(R (R Z2325 u111 111) u125 125),Z3614⟩,⟨Z820,(R u34 Z1720 34),Z2594,Z3868⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z3995,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,Z1130,Z2013,Z2965⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4079,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R u82 Z1328 82),(R (R Z2196 u47 47) u59 59),Z3337⟩,⟨⟨Z721,(R Z4163 u120 120),Z721,Z721⟩,Z1503,Z2358,Z3654⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z1795 u67 67) u97 97),Z2681,Z3907⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4026,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1190,Z2052,Z3015⟩,⟨⟨Z601,Z4114,Z601,Z601⟩,(R (R Z1390 u95 95) u123 123),Z2233,Z3467⟩,⟨Z782,Z1536,Z2381,Z3741⟩,⟨(R u18 Z981 18),(R u98 Z1837 98),(R (R Z2750 u119 119) u125 125),Z3928⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4043,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1225,Z2096,Z3177⟩,⟨⟨Z631,Z4130,Z631,Z631⟩,Z1415,Z2262,Z3559⟩,⟨Z804,(R (R Z1630 u31 31) u64 64),(R Z2483 u111 111),Z3833⟩,⟨Z1025,(R u69 Z1894 69),(R u63 (R u55 Z2808 55) 63),Z3946⟩⟩⟩,⟨⟨⟨⟨Z158,Z3974,Z158,Z158⟩,(R u18 Z1094 18),(R u7 Z1965 7),Z2922⟩,⟨⟨Z519,Z4067,Z519,Z519⟩,Z1288,(R u98 Z2157 98),Z3317⟩,⟨⟨Z703,Z4151,Z703,Z703⟩,(R (R Z1470 u31 31) u61 61),Z2330,Z3618⟩,⟨Z829,(R u98 Z1739 98),Z2624,Z3876⟩⟩,⟨⟨⟨(R u69 Z276 69),(R Z4009 u120 120),(R u69 Z276 69),(R u69 Z276 69)⟩,(R u55 (R u7 Z1139 7) 55),Z2021,Z2971⟩,⟨⟨Z565,(R Z4095 u120 120),Z565,Z565⟩,(R u82 Z1334 82),Z2211,Z3412⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4167,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1510,Z2363,Z3691⟩,⟨Z940,(R u34 Z1801 34),(R Z2699 u120 120),Z3912⟩⟩,⟨⟨⟨Z392,(R Z4030 u120 120),Z392,Z392⟩,Z1197,(R Z2061 u120 120),Z3085⟩,⟨⟨Z611,Z4118,Z611,Z611⟩,Z1395,Z2241,Z3493⟩,⟨Z786,Z1542,(R (R Z2456 u47 47) u64 64),Z3760⟩,⟨(R u82 Z997 82),(R u98 Z1841 98),Z2755,Z3933⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4047,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1235,(R (R Z2115 u73 73) u97 97),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z647,Z4135,Z647,Z647⟩,Z1424,Z2270,Z3574⟩,⟨Z808,(R u128 Z1647 128),Z2525,Z3841⟩,⟨Z1053,(R u34 Z1916 34),(R u63 (R u55 Z2817 55) 63),Z3952⟩⟩⟩,⟨⟨⟨⟨Z187,Z3978,Z187,Z187⟩,(R u82 Z1109 82),(R u55 (R u7 Z1977 7) 55),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z528,Z4071,Z528,Z528⟩,(R u18 Z1302 18),(R u98 Z2163 98),Z3323⟩,⟨⟨Z712,Z4155,Z712,Z712⟩,Z1479,Z2335,Z3635⟩,⟨(R u18 (R u1 Z840 1) 18),Z1746,(R (R Z2642 u119 119) u123 123),Z3895⟩⟩,⟨⟨⟨Z287,Z4017,Z287,Z287⟩,(R (R Z1176 u71 71) u95 95),Z2029,Z2989⟩,⟨⟨Z588,Z4105,Z588,Z588⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2222 u111 111) u123 123),Z3439⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1516,Z2368,Z3719⟩,⟨Z961,(R u34 Z1811 34),(R u55 Z2712 55),Z3916⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4034,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1202,Z2065,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z615,Z4122,Z615,Z615⟩,Z1401,Z2252,Z3500⟩,⟨Z790,Z1549,(R Z2461 u64 64),Z3765⟩,⟨(R u82 Z1007 82),Z1880,Z2773,Z3937⟩⟩,⟨⟨⟨Z459,Z4053,Z459,Z459⟩,Z1248,(R u34 Z2125 34),(R u128 Z3216 128)⟩,⟨⟨Z654,Z4139,Z654,Z654⟩,Z1428,(R (R Z2297 u47 47) u61 61),Z3582⟩,⟨Z812,(R u128 Z1651 128),(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨Z1064,(R u34 Z1924 34),(R u63 (R u55 Z2824 55) 63),(R Z3957 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z3964,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1077 18),(R u98 Z1942 98),(R u55 Z2865 55)⟩,⟨⟨Z498,Z4058,Z498,Z498⟩,Z1265,(R u34 Z2135 34),(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z671,Z4144,Z671,Z671⟩,Z1437,Z2309,Z3595⟩,⟨Z817,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2583 82) 98),Z3863⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z3985,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R u82 Z1121 82),(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z545,Z4076,Z545,Z545⟩,(R u82 Z1322 82),(R Z2192 u47 47),Z3328⟩,⟨⟨Z718,Z4160,Z718,Z718⟩,Z1500,Z2345,Z3644⟩,⟨(R u82 Z907 82),Z1780,Z2652,Z3902⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4023,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1182,Z2042,Z2997⟩,⟨⟨Z598,Z4111,Z598,Z598⟩,Z1375,Z2229,Z3462⟩,⟨Z779,Z1533,Z2376,Z3735⟩,⟨Z970,(R u98 Z1828 98),(R (R Z2747 u119 119) u125 125),Z3923⟩⟩,⟨⟨⟨Z405,Z4040,Z405,Z405⟩,Z1214,Z2089,(R u128 Z3110 128)⟩,⟨⟨Z622,Z4127,Z622,Z622⟩,Z1412,Z2257,Z3524⟩,⟨Z795,Z1617,Z2479,Z3823⟩,⟨(R u82 Z1012 82),(R u69 Z1888 69),Z2789,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3970,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1087 18),(R u98 Z1950 98),(R Z2885 u64 64)⟩,⟨⟨Z512,Z4062,Z512,Z512⟩,(R (R Z1285 u73 73) u81 81),(R u98 Z2151 98),(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z694,Z4148,Z694,Z694⟩,Z1442,(R (R Z2326 u111 111) u125 125),Z3615⟩,⟨Z821,(R u34 (R Z1729 u2 2) 34),(R u55 Z2601 55),Z3873⟩⟩,⟨⟨⟨(R (R u69 Z244 69) u71 71),Z3997,(R (R u69 Z244 69) u71 71),(R (R u69 Z244 69) u71 71)⟩,(R u55 Z1133 55),Z2016,Z2966⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4081,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R u82 Z1329 82),Z2198,Z3339⟩,⟨⟨Z722,(R Z4164 u120 120),Z722,Z722⟩,Z1504,Z2359,Z3661⟩,⟨Z917,(R (R Z1796 u67 67) u97 97),Z2682,Z3908⟩⟩,⟨⟨⟨(R u7 (R Z323 u5 5) 7),Z4027,(R u7 (R Z323 u5 5) 7),(R u7 (R Z323 u5 5) 7)⟩,Z1191,Z2055,Z3016⟩,⟨⟨Z605,Z4115,Z605,Z605⟩,(R (R Z1392 u95 95) u123 123),Z2235,Z3488⟩,⟨Z783,Z1538,Z2435,Z3756⟩,⟨(R u18 Z985 18),(R u98 Z1838 98),(R Z2751 u125 125),Z3929⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4044,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1230 u120 120),Z2102,Z3194⟩,⟨⟨Z634,Z4131,Z634,Z634⟩,Z1420,Z2265,Z3560⟩,⟨Z805,(R (R Z1631 u31 31) u64 64),Z2488,Z3835⟩,⟨(R Z1046 u5 5),(R u69 Z1898 69),(R u63 (R u55 Z2811 55) 63),Z3949⟩⟩⟩,⟨⟨⟨⟨Z159,Z3975,Z159,Z159⟩,(R u82 Z1103 82),(R u55 (R u7 Z1968 7) 55),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z522,Z4068,Z522,Z522⟩,(R u18 Z1290 18),(R u98 Z2158 98),Z3318⟩,⟨⟨Z705,Z4152,Z705,Z705⟩,(R (R Z1471 u31 31) u61 61),Z2331,Z3619⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1740 98),Z2630,Z3878⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4011,(R u69 Z277 69),(R u69 Z277 69)⟩,(R u55 (R u7 Z1145 7) 55),Z2025,Z2972⟩,⟨⟨Z572,Z4097,Z572,Z572⟩,Z1337,(R (R Z2217 u111 111) u123 123),Z3417⟩,⟨Z751,Z1513,Z2364,Z3703⟩,⟨Z948,(R u34 Z1802 34),Z2700,Z3913⟩⟩,⟨⟨⟨Z395,Z4031,Z395,Z395⟩,Z1198,(R Z2062 u120 120),Z3086⟩,⟨⟨Z612,Z4119,Z612,Z612⟩,Z1398,Z2242,Z3495⟩,⟨Z787,Z1545,(R (R Z2458 u47 47) u64 64),Z3762⟩,⟨(R u82 Z998 82),Z1852,Z2762,Z3934⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4048,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1236,(R (R Z2116 u73 73) u97 97),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z648,Z4136,Z648,Z648⟩,Z1425,Z2271,Z3575⟩,⟨Z809,(R u128 Z1648 128),(R (R Z2537 u81 81) u97 97),Z3847⟩,⟨(R u69 Z1057 69),(R u34 Z1917 34),(R u63 (R u55 Z2820 55) 63),Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3979,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u82 Z1113 82),Z1985,Z2946⟩,⟨⟨Z529,Z4072,Z529,Z529⟩,(R u18 Z1303 18),Z2166,Z3324⟩,⟨⟨Z714,Z4156,Z714,Z714⟩,(R (R Z1495 u95 95) u125 125),Z2337,Z3637⟩,⟨(R u18 Z890 18),Z1756,(R Z2643 u119 119),Z3896⟩⟩,⟨⟨⟨Z288,Z4018,Z288,Z288⟩,(R (R Z1177 u95 95) u119 119),Z2031,Z2990⟩,⟨⟨Z590,Z4106,Z590,Z590⟩,(R (R Z1366 u31 31) u59 59),Z2223,Z3452⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1527,Z2369,Z3722⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1812 34),(R u55 Z2716 55),Z3917⟩⟩,⟨⟨⟨(R Z401 u71 71),Z4035,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1205,Z2067,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z616,Z4123,Z616,Z616⟩,Z1403,Z2253,Z3505⟩,⟨Z791,Z1550,(R u128 Z2473 128),Z3771⟩,⟨(R u82 Z1008 82),Z1881,Z2776,Z3938⟩⟩,⟨⟨⟨Z460,Z4054,Z460,Z460⟩,Z1251,(R u34 Z2128 34),(R u128 Z3217 128)⟩,⟨⟨(R u69 Z658 69),Z4140,(R u69 Z658 69),(R u69 Z658 69)⟩,Z1429,(R (R Z2299 u47 47) u61 61),Z3585⟩,⟨Z813,(R u128 Z1652 128),(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨(R u69 Z1065 69),Z1929,(R u63 (R u55 Z2826 55) 63),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3965,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u18 Z1081 18),(R u98 Z1943 98),(R u55 Z2866 55)⟩,⟨⟨Z501,Z4059,Z501,Z501⟩,Z1268,(R u34 Z2137 34),(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z678,(R Z4145 u120 120),Z678,Z678⟩,Z1439,Z2320,Z3596⟩,⟨Z818,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2586 82) 98),Z3864⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z3987,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,Z1126,(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z548,Z4077,Z548,Z548⟩,(R u82 Z1323 82),(R (R Z2193 u47 47) u59 59),Z3333⟩,⟨⟨Z719,Z4161,Z719,Z719⟩,Z1501,Z2356,Z3649⟩,⟨(R u82 Z909 82),Z1789,Z2664,Z3903⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4024,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1184,Z2044,Z2998⟩,⟨⟨Z599,Z4112,Z599,Z599⟩,Z1381,Z2230,Z3463⟩,⟨Z780,Z1534,Z2377,Z3737⟩,⟨(R u18 Z971 18),(R u98 Z1829 98),(R (R Z2748 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4041,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1216,Z2091,(R u128 Z3115 128)⟩,⟨⟨Z628,Z4128,Z628,Z628⟩,Z1413,Z2258,Z3525⟩,⟨Z796,(R (R Z1628 u31 31) u64 64),(R u128 Z2480 128),Z3826⟩,⟨Z1021,Z1892,(R Z2801 u120 120),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3971,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1088 18),Z1955,Z2912⟩,⟨⟨Z513,Z4063,Z513,Z513⟩,(R (R Z1286 u73 73) u81 81),(R u98 Z2152 98),(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z695,Z4149,Z695,Z695⟩,Z1447,(R (R Z2328 u111 111) u125 125),Z3616⟩,⟨Z826,(R u98 Z1735 98),(R u55 Z2606 55),Z3874⟩⟩,⟨⟨⟨Z262,Z4005,Z262,Z262⟩,(R u7 Z1135 7),Z2019,Z2968⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4091,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R u82 Z1331 82),Z2200,Z3341⟩,⟨⟨Z723,Z4165,Z723,Z723⟩,Z1507,Z2361,Z3670⟩,⟨Z926,Z1799,(R Z2694 u120 120),Z3909⟩⟩,⟨⟨⟨Z353,Z4028,Z353,Z353⟩,Z1192,(R Z2058 u120 120),Z3017⟩,⟨⟨Z606,Z4116,Z606,Z606⟩,(R (R Z1393 u95 95) u123 123),Z2236,Z3489⟩,⟨Z784,Z1540,Z2446,Z3758⟩,⟨(R u18 Z986 18),(R u98 Z1839 98),(R (R Z2752 u119 119) u125 125),Z3930⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4045,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1231 u120 120),(R (R Z2112 u73 73) u97 97),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z637,Z4132,Z637,Z637⟩,Z1421,Z2267,Z3561⟩,⟨Z806,(R u128 Z1645 128),Z2511,Z3837⟩,⟨Z1051,Z1905,(R u63 (R u55 Z2814 55) 63),Z3950⟩⟩⟩,⟨⟨⟨⟨Z184,Z3976,Z184,Z184⟩,(R u82 Z1107 82),(R u55 Z1970 55),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z524,Z4069,Z524,Z524⟩,(R u18 Z1297 18),(R u98 Z2160 98),Z3319⟩,⟨⟨Z707,Z4153,Z707,Z707⟩,(R (R Z1473 u31 31) u61 61),Z2332,Z3620⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1742 98),Z2636,Z3879⟩⟩,⟨⟨⟨(R u69 Z281 69),Z4013,(R u69 Z281 69),(R u69 Z281 69)⟩,(R u55 (R u7 Z1148 7) 55),Z2026,Z2977⟩,⟨⟨Z581,Z4103,Z581,Z581⟩,Z1341,(R (R Z2219 u111 111) u123 123),Z3432⟩,⟨(R (R Z772 u71 71) u111 111),Z1514,Z2365,Z3716⟩,⟨Z950,(R u34 Z1803 34),(R u55 Z2703 55),(R Z3914 u120 120)⟩⟩,⟨⟨⟨Z398,Z4032,Z398,Z398⟩,Z1199,(R Z2063 u120 120),Z3087⟩,⟨⟨Z613,(R Z4120 u120 120),Z613,Z613⟩,Z1399,Z2245,Z3496⟩,⟨Z788,Z1546,(R (R Z2459 u47 47) u64 64),Z3763⟩,⟨(R u82 Z999 82),Z1866,Z2767,Z3935⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4049,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1239,Z2117,(R u128 Z3214 128)⟩,⟨⟨(R u69 Z652 69),(R Z4137 u120 120),(R u69 Z652 69),(R u69 Z652 69)⟩,Z1426,Z2276,Z3578⟩,⟨Z810,Z1649,(R (R Z2538 u81 81) u97 97),Z3848⟩,⟨Z1058,(R u34 Z1918 34),(R u63 (R u55 Z2821 55) 63),Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3980,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u82 Z1115 82),(R (R Z2005 u111 111) u119 119),Z2947⟩,⟨⟨Z531,Z4073,Z531,Z531⟩,(R u18 Z1306 18),Z2170,Z3325⟩,⟨⟨Z715,Z4157,Z715,Z715⟩,(R (R Z1496 u95 95) u125 125),Z2339,Z3639⟩,⟨(R u18 Z894 18),Z1769,(R (R Z2645 u119 119) u123 123),Z3897⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4019,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2034,Z2991⟩,⟨⟨Z593,Z4108,Z593,Z593⟩,(R (R Z1367 u31 31) u59 59),Z2224,Z3456⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1528,Z2370,Z3724⟩,⟨(R (R Z966 u67 67) u81 81),Z1824,Z2733,Z3918⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4036,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1210,Z2070,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z617,Z4124,Z617,Z617⟩,Z1404,Z2254,Z3506⟩,⟨Z792,Z1551,(R u128 Z2475 128),Z3773⟩,⟨(R u82 Z1009 82),(R u69 Z1882 69),Z2778,Z3939⟩⟩,⟨⟨⟨(R Z483 u2 2),Z4055,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1256,(R u34 Z2131 34),(R u128 Z3218 128)⟩,⟨⟨(R u69 Z659 69),Z4141,(R u69 Z659 69),(R u69 Z659 69)⟩,Z1430,(R (R Z2300 u47 47) u61 61),Z3589⟩,⟨Z814,(R Z1653 u95 95),(R u34 (R u18 Z2560 18) 34),Z3859⟩,⟨(R u69 Z1069 69),(R u98 Z1932 98),(R u55 Z2860 55),Z3959⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
