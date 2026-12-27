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
private def s2084754 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 136351925076026) (lf 286739) (lf 286739)) (lf 100617059360903) (lf 1744981) (lf 16980484317)) (node (node (lf 97317584773261) (lf 138553498501216) (lf 97317584773261) (lf 97317584773261)) (lf 133053390676114) (lf 9150593986187843240136) (lf 3227973)) (node (lf 7895918115861830975622) (lf 811075) (lf 827491) (lf 83572547584016)) (node (lf 1302559) (lf 7315529805) (lf 1657386792259289136) (lf 113260301500446))) (node (node (node (lf 4765048839) (lf 13826023502) (lf 4765048839) (lf 4765048839)) (lf 1400875) (lf 14832803989) (lf 3244303)) (node (node (lf 5570453523) (lf 136355683172466) (lf 5570453523) (lf 5570453523)) (lf 100617260679318) (lf 51133398229021) (lf 3424599)) (node (lf 119309428072601) (lf 47834058006599) (lf 1908841) (lf 128652524994576)) (node (lf 18143888220177) (lf 14027448523) (lf 134156727894194) (lf 14362001443))) (node (node (node (lf 221195) (lf 117661569302606) (lf 221195) (lf 221195)) (lf 96768768688294) (lf 14430134423) (lf 3178789)) (node (lf 117108525703317) (lf 136901614297241) (lf 1008927826794610844) (lf 3342691)) (node (lf 50031738724379) (lf 8486430125394151096454) (lf 1117024664621465800) (lf 123155503644696)) (node (lf 88521223381137) (lf 62128917192721) (lf 1693419988130267224) (lf 126455514972206))) (node (node (node (lf 2080514055) (lf 133055269191766) (lf 2080514055) (lf 2080514055)) (lf 132503030849681) (lf 66526963769369) (lf 3359031)) (node (lf 47832446984199) (lf 16980123805) (lf 1585320401323098144) (lf 3506545)) (node (lf 837756402579759242) (lf 15638143177) (lf 68727060930605) (lf 117658213859356)) (node (lf 811043) (lf 8855446076609906966728) (lf 1024059) (lf 128655075131446)))) (node (node (node (node (lf 1597575) (lf 113262583201856) (lf 1597575) (lf 1597575)) (lf 1035927981531652230) (lf 6241853525) (lf 3195139)) (node (node (lf 936836693155217544) (lf 16912449637) (lf 936836693155217544) (lf 936836693155217544)) (lf 7852204085) (lf 6241869907) (lf 3490121)) (node (lf 7896026205551422750854) (lf 1859779) (lf 1892455) (lf 95667175669776)) (node (lf 87971601793174) (lf 15906480331) (lf 132506990543024) (lf 10604027934))) (node (node (node (lf 13356032135) (lf 1597530) (lf 13356032135) (lf 13356032135)) (lf 129205167055019) (lf 48934106587207) (lf 3522841)) (node (lf 14161191059) (lf 35737953558553) (lf 68725987057741) (lf 3211609)) (node (lf 7969822186296669536392) (lf 56630151012359) (lf 66528037642313) (lf 138548129792016)) (node (lf 53328528777233) (lf 1712209) (lf 68727597867123) (lf 16643981347))) (node (node (node (lf 11476770955) (lf 126457662455886) (lf 11476770955) (lf 11476770955)) (lf 1450033) (lf 1777753) (lf 3326245)) (node (lf 17044108140563) (lf 16711622809) (lf 1843415) (lf 3506535)) (node (lf 50029859659787) (lf 5436416071) (lf 130307900334283) (lf 133051108442136)) (node (lf 123705863938193) (lf 114912858316945) (lf 136905641238745) (lf 136351119769646))) (node (node (node (lf 3154370571) (lf 827482) (lf 3154370571) (lf 3154370571)) (lf 132504104607889) (lf 119311441764505) (lf 3522871)) (node (lf 87421443301511) (lf 16913006748) (lf 15101305041) (lf 3252619)) (node (lf 10805813403) (lf 1663051) (lf 132507057873101) (lf 126454307012636)) (node (lf 30239724199943) (lf 1728595) (lf 876635) (lf 105565599039546)))) (node (node (node (node (lf 106662426919046) (lf 12885729344) (lf 106662426919046) (lf 106662426919046)) (lf 1908903) (lf 14564368595) (lf 3293443)) (node (node (lf 7674638256168252833928) (lf 138553901154406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1396146674501828630) (lf 6107586635) (lf 3440975)) (node (lf 84628054252200188107210772) (lf 1646787) (lf 1612345848116068390) (lf 9664225296)) (node (lf 35736342749213) (lf 14027432077) (lf 7852679219) (lf 133051511095326))) (node (node (node (lf 84122371432583) (lf 15704342595) (lf 84122371432583) (lf 84122371432583)) (lf 128654538793098) (lf 1540278906820018198) (lf 3391773)) (node (lf 12013756563) (lf 66524816023605) (lf 139103322218709) (lf 3375457)) (node (lf 17044376608787) (lf 127008023060679) (lf 16175145191) (lf 100065759117336)) (node (lf 53330676293657) (lf 62127843434569) (lf 139104933028083) (lf 105564793733166))) (node (node (node (lf 13624500363) (lf 136353267253326) (lf 13624500363) (lf 13624500363)) (lf 62125695688721) (lf 66526963769431) (lf 3326247)) (node (lf 47830433718279) (lf 1414162721943142426) (lf 1761439) (lf 3244397)) (node (lf 87421711769739) (lf 7047159881) (lf 129758144512202) (lf 10469269532)) (node (lf 123708011454617) (lf 132505178595473) (lf 136905574121688) (lf 12214362166))) (node (node (node (lf 5301854215) (lf 16241279066) (lf 5301854215) (lf 5301854215)) (lf 63225878470707) (lf 136903762043033) (lf 3408193)) (node (lf 118207768879239) (lf 175926222913568) (lf 15101206689) (lf 3506553)) (node (lf 121506572230797) (lf 129206509478091) (lf 138554371817676) (lf 136349911810076)) (node (lf 10847144907794593103878) (lf 63228026216531) (lf 8389566573) (lf 117660227125306)))) (node (node (node (node (lf 319495) (lf 133053792796736) (lf 319495) (lf 319495)) (lf 1515657) (lf 14832836821) (lf 3482023)) (node (node (lf 3422740499) (lf 138554169589866) (lf 3422740499) (lf 3422740499)) (lf 100617327796375) (lf 53332555817045) (lf 3244369)) (node (lf 101715631349911) (lf 1745097) (lf 127558852821190) (lf 9664413712)) (node (lf 53328528793625) (lf 1695823) (lf 134706483716275) (lf 12214255651))) (node (node (node (lf 110511187435657) (lf 16643981379) (lf 110511187435657) (lf 110511187435657)) (lf 26941189349415) (lf 14564384967) (lf 3440927)) (node (lf 1220629) (lf 106115288719513) (lf 139103322218653) (lf 3514795)) (node (lf 32437539397651) (lf 127007486173319) (lf 136905372803273) (lf 13087473688)) (node (lf 88521357598865) (lf 62128917192781) (lf 138554908754132) (lf 117659421818926))) (node (node (node (lf 112709673787531) (lf 14362124374) (lf 112709673787531) (lf 112709673787531)) (lf 12953460911) (lf 66526963769429) (lf 3227955)) (node (lf 47832446984211) (lf 102816283967642) (lf 53332555800657) (lf 3375473)) (node (lf 102815008776339) (lf 15638012103) (lf 129207784521898) (lf 105563585773596)) (node (lf 8265006124671624773776) (lf 132506252353737) (lf 1121530463204868280) (lf 12214550582))) (node (node (node (lf 1187857) (lf 128657893703776) (lf 1187857) (lf 1187857)) (lf 133602945163411) (lf 136904298930377) (lf 3522881)) (node (lf 100615985488007) (lf 1597507) (lf 133606435250403) (lf 3375485)) (node (lf 121506572181645) (lf 1053954476615417994) (lf 62129454063665) (lf 102265185058846)) (node (lf 15503581351) (lf 133605092925651) (lf 1711436585663037532) (lf 126456320278586))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138550948364346) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875364007) (lf 5973385299) (lf 139104597410012)) (node (node (lf 114909770817677) (lf 15704342629) (lf 114909770817677) (lf 114909770817677)) (lf 3825639475) (lf 8265118743802991411352) (lf 3293509)) (node (lf 7896026205551489900690) (lf 1630403) (lf 860261) (lf 85771570872336)) (node (lf 2080595991) (lf 7315628109) (lf 132507057660081) (lf 117658348077086))) (node (node (node (lf 13355786375) (lf 14362001475) (lf 13355786375) (lf 13355786375)) (lf 58827831894059) (lf 16443416725) (lf 3375385)) (node (node (lf 10134659219) (lf 138554706460786) (lf 10134659219) (lf 10134659219)) (lf 1515577) (lf 68725718605853) (lf 3473751)) (node (lf 6789122479188201341064) (lf 56630151028807) (lf 66528037642343) (lf 131951059927056)) (node (lf 35736342732825) (lf 14027448519) (lf 134156727763122) (lf 737315))) (node (node (node (lf 352267) (lf 13825163342) (lf 352267) (lf 352267)) (lf 11812593834) (lf 118211661586583) (lf 3227941)) (node (lf 116558702747794) (lf 12953526425) (lf 1135030266232471708) (lf 3359079)) (node (lf 32437673615379) (lf 8486466154191170060422) (lf 1925227) (lf 126454038577176)) (node (lf 106113677893785) (lf 101553310987325458780586000) (lf 1693419988130267192) (lf 128654538260526))) (node (node (node (lf 3154370577) (lf 136353804124246) (lf 3154370577) (lf 3154370577)) (lf 12953460881) (lf 66526426767385) (lf 3424567)) (node (lf 87421443301523) (lf 12886425756) (lf 1585320401323032608) (lf 3539313)) (node (lf 1286173) (lf 14564270217) (lf 110016382146554406048989228) (lf 10469720092)) (node (lf 434221) (lf 8265082710607389065360) (lf 942187) (lf 131953610063926)))) (node (node (node (node (lf 1204363) (lf 117660629778496) (lf 1204363) (lf 1204363)) (lf 1450151) (lf 7852499029) (lf 3227907)) (node (node (lf 936845489248239752) (lf 128658296356966) (lf 936845489248239752) (lf 936845489248239752)) (lf 7852171285) (lf 51133398278171) (lf 3162443)) (node (lf 1253401) (lf 696393) (lf 57731273252903) (lf 100065222246416)) (node (lf 1318945) (lf 13758980237) (lf 132506722107568) (lf 126454441230366))) (node (node (node (lf 891803995751907463) (lf 15033172035) (lf 891803995751907463) (lf 891803995751907463)) (lf 129204361715851) (lf 1540279456911474758) (lf 3244315)) (node (lf 10403111059) (lf 66524816023607) (lf 53332555702301) (lf 3359067)) (node (lf 7969822190145161576584) (lf 56630687883271) (lf 13282196226605860028488) (lf 85772107743256)) (node (lf 53330676293661) (lf 53331750412365) (lf 68727597867093) (lf 16912449571))) (node (node (node (lf 13624254603) (lf 128656685744206) (lf 13624254603) (lf 13624254603)) (lf 35737416622125) (lf 53332287348821) (lf 3162407)) (node (lf 17044108140551) (lf 1116998273120780440) (lf 1843407) (lf 3539303)) (node (lf 50031738740763) (lf 5973352521) (lf 130307900334251) (lf 136349643374616)) (node (lf 123708011454621) (lf 132505178595529) (lf 136905641238713) (lf 138550143057966))) (node (node (node (lf 5301854219) (lf 15435874394) (lf 5301854219) (lf 5301854219)) (lf 1466419) (lf 123709622509769) (lf 3391803)) (node (lf 100615985504407) (lf 1581121) (lf 15101304993) (lf 3375481)) (node (lf 86322065875085) (lf 50033081294923) (lf 139104127639757) (lf 128653330300956)) (node (lf 56628540203047) (lf 50033618231379) (lf 876603) (lf 12482797626)))) (node (node (node (node (lf 1105927) (lf 126456722931776) (lf 1105927) (lf 1105927)) (lf 1515697) (lf 14832804051) (lf 3326211)) (node (node (lf 1204243) (lf 131957099724906) (lf 1204243) (lf 1204243)) (lf 1396146674501730326) (lf 6107586587) (lf 3457359)) (node (lf 84628054252200188107210760) (lf 1679555) (lf 1612345298024710182) (lf 13087408144)) (node (lf 53328528793629) (lf 15906611405) (lf 7718330419) (lf 136350046027806))) (node (node (node (lf 9731907719) (lf 15705071722) (lf 9731907719) (lf 9731907719)) (lf 128655344099466) (lf 14564384979) (lf 3522845)) (node (lf 14161240211) (lf 66524279119897) (lf 123709890928797) (lf 3440993)) (node (lf 17044376608779) (lf 118210990497927) (lf 136904835915977) (lf 102264782405656)) (node (lf 53330676293649) (lf 62128917192783) (lf 136905641320661) (lf 11677491246))) (node (node (node (lf 909820593553113227) (lf 138552290541646) (lf 909820593553113227) (lf 909820593553113227)) (lf 35737416605713) (lf 53332287348761) (lf 3309867)) (node (lf 47832447000599) (lf 12550824107) (lf 1695903) (lf 3309933)) (node (lf 102815008792731) (lf 99135754527527676485877768) (lf 129758144512170) (lf 95667980976156)) (node (lf 123708011454609) (lf 132506252353741) (lf 136905574121656) (lf 13087719478))) (node (node (node (lf 5301985311) (lf 16643981402) (lf 5301985311) (lf 5301985311)) (lf 92487031319405306755432466) (lf 136904298930389) (lf 3440961)) (node (lf 118209782161559) (lf 1441187618644951072) (lf 1013430876934635680) (lf 3539321)) (node (lf 10805813397) (lf 129206375243915) (lf 138554573168844) (lf 138548935098396)) (node (lf 10847144912192639614982) (lf 50033618214931) (lf 8389566557) (lf 12482986042)))) (node (node (node (node (lf 581639) (lf 136352327729216) (lf 581639) (lf 581639)) (lf 1908921) (lf 16443449557) (lf 3514795)) (node (node (lf 5570224147) (lf 133057014022256) (lf 5570224147) (lf 5570224147)) (lf 101167352135846) (lf 53332555817037) (lf 3162451)) (node (lf 119307817394327) (lf 1745101) (lf 127558852821158) (lf 123154966773776)) (node (lf 35736342749201) (lf 5436465223) (lf 134706483585203) (lf 12482723875))) (node (node (node (lf 13490069641) (lf 16644595832) (lf 13490069641) (lf 13490069641)) (lf 3288719399) (lf 14564384919) (lf 3473695)) (node (lf 15944596496403) (lf 136902151184567) (lf 139103053717661) (lf 3539297)) (node (lf 50029725442067) (lf 127008023044231) (lf 16712081641) (lf 113259898847256)) (node (lf 106113677910169) (lf 53331750395921) (lf 138555110105300) (lf 11677679662))) (node (node (node (lf 112710479126669) (lf 126458199326806) (lf 112710479126669) (lf 112710479126669)) (lf 11879702673) (lf 53332287332377) (lf 3277107)) (node (lf 30238650327047) (lf 12953542813) (lf 53332555800609) (lf 3441009)) (node (lf 102815008776331) (lf 13490512009) (lf 1941613) (lf 10469531676)) (node (lf 319523) (lf 123709085524113) (lf 1024115) (lf 123157516910646))) (node (node (node (lf 2214731785) (lf 131956428636256) (lf 2214731785) (lf 2214731785)) (lf 133603213598867) (lf 123709622395033) (lf 3547567)) (node (lf 118209782210711) (lf 581699) (lf 128658297348290) (lf 3391869)) (node (lf 14832345237) (lf 1679437) (lf 1657386792527921232) (lf 105563719991326)) (node (lf 12282290311) (lf 133604958691475) (lf 139104664527069) (lf 128655343566906))))) (node (node (node (node (node (lf 1138823) (lf 12885450816) (lf 1138823) (lf 1138823)) (lf 127005338427527) (lf 6241820755) (lf 3162371)) (node (node (lf 114910844559497) (lf 16107044965) (lf 114910844559497) (lf 114910844559497)) (lf 3557187605) (lf 9150562459341049888920) (lf 3342661)) (node (lf 7896026202252887867526) (lf 1663171) (lf 893029) (lf 86871082516496)) (node (lf 1288047087694594070) (lf 14027432139) (lf 132506990739664) (lf 10603937822))) (node (node (node (lf 11208417415) (lf 14362894422) (lf 11208417415) (lf 11208417415)) (lf 90068884532266470469812234) (lf 9003002018649834406036) (lf 3424537)) (node (node (lf 10403094675) (lf 138555109113976) (lf 10403094675) (lf 10403094675)) (lf 35737953558581) (lf 68725987057749) (lf 3490135)) (node (lf 7969714099905612644488) (lf 56630687899719) (lf 62129454243913) (lf 133050571571216)) (node (lf 53328528777241) (lf 13893198023) (lf 133605831098546) (lf 15704342563))) (node (node (node (lf 614411) (lf 123159127523406) (lf 614411) (lf 614411)) (lf 11812593830) (lf 14430036119) (lf 3260709)) (node (lf 116558702772373) (lf 16711688377) (lf 1135030266232406172) (lf 3424615)) (node (lf 50029859659795) (lf 8486466157489704943750) (lf 7315742819) (lf 128653061865496)) (node (lf 123705863938201) (lf 101553901283135817486237712) (lf 1693419988130136120) (lf 131953073193006))) (node (node (node (lf 5301854225) (lf 138552827412566) (lf 5301854225) (lf 5301854225)) (lf 16174817457) (lf 103972048106303450790821912) (lf 3473719)) (node (lf 100615582834835) (lf 16913006778) (lf 1585320401054597152) (lf 3309941)) (node (lf 10478164982626875818004) (lf 15638012041) (lf 110016824868412175078228012) (lf 123155772080156)) (node (lf 1315106070263595042) (lf 8855378520966094717072) (lf 942171) (lf 136351656640566)))) (node (node (node (node (lf 1597579) (lf 12885639232) (lf 1597579) (lf 1597579)) (lf 1515687) (lf 6241820693) (lf 3260675)) (node (node (lf 936845490254913676) (lf 131956831289446) (lf 936845490254913676) (lf 936845490254913676)) (lf 1499191) (lf 6241869899) (lf 3342667)) (node (lf 48930482233367) (lf 696397) (lf 1612345848116297798) (lf 102264245534736)) (node (lf 18144022470681) (lf 14832771277) (lf 1085497268139327664) (lf 128653464518686))) (node (node (node (lf 1122313) (lf 15033983072) (lf 1122313) (lf 1122313)) (lf 129205167022219) (lf 1540279456911474710) (lf 3326235)) (node (lf 12013723795) (lf 66524279136281) (lf 68725987057693) (lf 3244381)) (node (lf 7969822190145161560200) (lf 127007486189767) (lf 136905372803303) (lf 86871619387416)) (node (lf 35736342700049) (lf 62127843434573) (lf 68727597867061) (lf 100067235512366))) (node (node (node (lf 11476885643) (lf 131955220676686) (lf 11476885643) (lf 11476885643)) (lf 35737416622097) (lf 66526426882133) (lf 3211559)) (node (lf 30238650343447) (lf 1531963) (lf 1843359) (lf 3309929)) (node (lf 85232590957988797898440714) (lf 7047094345) (lf 130307900137643) (lf 138548666662936)) (node (lf 106113677861009) (lf 114912858284177) (lf 136905641107641) (lf 102266795671606))) (node (node (node (lf 5301985291) (lf 15704342618) (lf 5301985291) (lf 5301985291)) (lf 30240126951443) (lf 136904298930391) (lf 3350935)) (node (lf 118208171548823) (lf 175926222979120) (lf 15101272273) (lf 3424633)) (node (lf 10537361557) (lf 50033081278475) (lf 139104396091597) (lf 131951865233436)) (node (lf 56628540137479) (lf 63227757764691) (lf 745531) (lf 13087752250)))) (node (node (node (node (lf 73735) (lf 128655746220096) (lf 73735) (lf 73735)) (lf 1450121) (lf 16443416787) (lf 3350935)) (node (node (lf 1812111379) (lf 133056611369066) (lf 1812111379) (lf 1812111379)) (lf 1396146124410372118) (lf 12765561280206010400794) (lf 3490127)) (node (lf 119307280507029) (lf 1745091) (lf 128108608413863) (lf 113259361976336)) (node (lf 18144022437905) (lf 14832738445) (lf 7718199347) (lf 138549069316126))) (node (node (node (lf 10268778631) (lf 16107044931) (lf 10268778631) (lf 10268778631)) (lf 7315267629) (lf 119311441748167) (lf 3359007)) (node (lf 14161436819) (lf 66524816023577) (lf 139103322218701) (lf 3473761)) (node (lf 32437673631771) (lf 127007083520135) (lf 16712016103) (lf 105563317338136)) (node (lf 88521357631641) (lf 53331750412305) (lf 139104664576213) (lf 13087653934))) (node (node (node (lf 1155085) (lf 14362034262) (lf 1155085) (lf 1155085)) (lf 62126769446957) (lf 66526426882121) (lf 3359023)) (node (lf 30238650327059) (lf 12550824091) (lf 123159665295518) (lf 3342701)) (node (lf 102814874558611) (lf 14027399367) (lf 129758144315562) (lf 100066027552796)) (node (lf 8264866511433774596240) (lf 123709085556881) (lf 136905573990584) (lf 113261912113206))) (node (node (node (lf 9961593097067841011718) (lf 16912449626) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 102816619585683) (lf 123709622493337) (lf 3473729)) (node (lf 100615985488019) (lf 12953460897) (lf 1859683) (lf 3187075)) (node (lf 10805813389) (lf 129206509461643) (lf 1974385) (lf 95668115193886)) (node (lf 12282355879) (lf 63227757748243) (lf 8389501021) (lf 123157785346106)))) (node (node (node (node (lf 2617434119) (lf 138551351017536) (lf 2617434119) (lf 2617434119)) (lf 1908873) (lf 14564368533) (lf 3547567)) (node (node (lf 3422773267) (lf 136355548954736) (lf 3422773267) (lf 3422773267)) (lf 101167352135830) (lf 68725987057755) (lf 3342675)) (node (lf 119307280507017) (lf 116561924391106) (lf 127558852591782) (lf 9664503824)) (node (lf 53328528793617) (lf 5302214727) (lf 133605898215603) (lf 12885426211))) (node (node (node (lf 13490135177) (lf 16912449603) (lf 13490135177) (lf 13490135177)) (lf 1360113478899417126) (lf 119311441649815) (lf 3490079)) (node (lf 29139004497941) (lf 12416639129) (lf 139103053652125) (lf 3162467)) (node (lf 32437539397643) (lf 8486466157489772093634) (lf 16175145161) (lf 117657945423896)) (node (lf 106113677910161) (lf 62128917192777) (lf 2039929) (lf 123156980039726))) (node (node (node (lf 112160656171146) (lf 128657222615126) (lf 112160656171146) (lf 112160656171146)) (lf 16174686383) (lf 66526426865689) (lf 3309875)) (node (lf 47830836371463) (lf 16980123835) (lf 53332555735073) (lf 3457393)) (node (lf 711654513434574986) (lf 14564335817) (lf 68727060930667) (lf 13087506460)) (node (lf 352291) (lf 132505178546321) (lf 1024107) (lf 12214640694))) (node (node (node (lf 5436219409) (lf 133055940280416) (lf 5436219409) (lf 5436219409)) (lf 102266796662930) (lf 136904298930329) (lf 3178821)) (node (lf 118209782145159) (lf 614467) (lf 133056343859394) (lf 3416479)) (node (lf 14832345229) (lf 7315497035) (lf 1657386792527921200) (lf 10603749406)) (node (lf 15503646887) (lf 133605092909203) (lf 16980549869) (lf 131953878499386))))) (node (node (node (node (node (lf 1204359) (lf 13087801408) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 5704933397) (lf 3187075)) (node (node (lf 792721505079361672) (lf 16643981413) (lf 792721505079361672) (lf 792721505079361672)) (lf 7852171315) (lf 9150593986187708924056) (lf 3375433)) (node (lf 7896026205551489900678) (lf 1728707) (lf 958565) (lf 9663963152)) (node (lf 10805829783) (lf 14832738507) (lf 132506990739632) (lf 123155906297886))) (node (node (node (lf 13355901063) (lf 737347) (lf 13355901063) (lf 13355901063)) (lf 102816082649227) (lf 1761367) (lf 3490073)) (node (lf 12013707411) (lf 66524279136309) (lf 53332555767837) (lf 3539287)) (node (lf 7969822190145161576596) (lf 56630687948871) (lf 66527500755017) (lf 136349106503696)) (node (lf 35736342732817) (lf 114363102478534) (lf 2007157) (lf 16107044899))) (node (node (node (lf 10403029131) (lf 13825253454) (lf 10403029131) (lf 10403029131)) (lf 11745444006) (lf 972895731106496662) (lf 3309861)) (node (lf 1237015) (lf 136902151184537) (lf 1135028616360984732) (lf 3457383)) (node (lf 32437673615371) (lf 1646665) (lf 7315742795) (lf 131951596797976)) (node (lf 106113677893777) (lf 132505178595533) (lf 1693419987324829752) (lf 133052584837166))) (node (node (node (lf 5301985297) (lf 15033172058) (lf 5301985297) (lf 5301985297)) (lf 16174686353) (lf 136903762043093) (lf 3506487)) (node (lf 118207768879251) (lf 16912957596) (lf 15101305049) (lf 3342709)) (node (lf 10478164982626875817996) (lf 8560262142083443769480) (lf 139104396091627) (lf 10469810204)) (node (lf 1368103) (lf 8855446076609772716176) (lf 942139) (lf 138550679928886)))) (node (node (node (node (lf 1597587) (lf 123158187999296) (lf 1597587) (lf 1597587)) (lf 1368201) (lf 7852433429) (lf 3285391)) (node (node (lf 936845490254913672) (lf 136354877866086) (lf 936845490254913672) (lf 936845490254913672)) (lf 1396146674501828646) (lf 6241869851) (lf 3359055)) (node (lf 84628054144109948558278664) (lf 11953940565911115726914) (lf 1612345848116297766) (lf 105562780467216)) (node (lf 18144022470673) (lf 15906513101) (lf 1990771) (lf 131951999451166))) (node (node (node (lf 1188989885118226438) (lf 15435874371) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 102266259726474) (lf 1540279456911376406) (lf 3375389)) (node (lf 14161207443) (lf 35737953542169) (lf 105181121517887267174711324) (lf 3318163)) (node (lf 1269787) (lf 113812943986823) (lf 132506789404873) (lf 95667712540696)) (node (lf 53328528744465) (lf 53331750412361) (lf 112434676543674628493180980) (lf 102266258800686))) (node (node (node (lf 13624369291) (lf 133054732320846) (lf 13624369291) (lf 13624369291)) (lf 62126769446959) (lf 53332287348809) (lf 3309863)) (node (lf 47830836387863) (lf 3959840795) (lf 1761487) (lf 3178861)) (node (lf 87421711769747) (lf 5436416009) (lf 129207851638955) (lf 86871887822876)) (node (lf 123705863905425) (lf 123709085573265) (lf 136904835801273) (lf 105565330604086))) (node (node (node (lf 3154370567) (lf 16107044954) (lf 3154370567) (lf 3154370567)) (lf 32439284424723) (lf 136903762043081) (lf 3375425)) (node (lf 100615582834823) (lf 175926222979104) (lf 15101272225) (lf 3449251)) (node (lf 10537361549) (lf 99740291233316286277107722) (lf 131957302051020) (lf 133051376877596)) (node (lf 10846928735012479320070) (lf 47834460741651) (lf 2072701) (lf 113262180548666)))) (node (node (node (node (lf 188423) (lf 131954281152576) (lf 188423) (lf 188423)) (lf 1908913) (lf 14295916693) (lf 3449251)) (node (node (lf 3422724115) (lf 136355146301546) (lf 3422724115) (lf 3422724115)) (lf 101717107859607) (lf 1810525) (lf 3539279)) (node (lf 88520954929289) (lf 1679561) (lf 127008828350631) (lf 117657408552976)) (node (lf 35736342749209) (lf 15906480269) (lf 134706483716307) (lf 11677319203))) (node (node (node (lf 10268844169) (lf 16241942642) (lf 10268844169) (lf 10268844169)) (lf 1433647) (lf 119311441748119) (lf 3408159)) (node (lf 7748434236364146507923) (lf 12953526455) (lf 123709890863261) (lf 3490145)) (node (lf 50029859676187) (lf 127008023109831) (lf 15638257865) (lf 10201096216)) (node (lf 106113677910173) (lf 62127843434513) (lf 139104933028053) (lf 113261375242286))) (node (node (node (lf 86321394720907) (lf 123159664394326) (lf 86321394720907) (lf 86321394720907)) (lf 62126769446929) (lf 66526426882073) (lf 3522863)) (node (lf 47830836371475) (lf 12550758555) (lf 1843297) (lf 3285391)) (node (lf 102814874558603) (lf 14564270279) (lf 1062978719843958954) (lf 102265050841116)) (node (lf 8265006124671624773784) (lf 132505178579089) (lf 136904768684216) (lf 117659958689846))) (node (node (node (lf 9961593105863934033926) (lf 126458870415456) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 133603213631667) (lf 136903762026649) (lf 3506497)) (node (lf 118209782145171) (lf 106115221553312) (lf 106994141370980030466244642) (lf 3219847)) (node (lf 14832378013) (lf 927853687049044106) (lf 62129722499121) (lf 100066161770526)) (node (lf 11745419399) (lf 102158438020455122562727954) (lf 68727329366109) (lf 12483076154)))) (node (node (node (node (lf 4764917767) (lf 13825065027) (lf 4764917767) (lf 4764917767)) (lf 1044936280432230536) (lf 16443482325) (lf 3211529)) (node (node (lf 5570256915) (lf 138554572243056) (lf 5570256915) (lf 5570256915)) (lf 101167352037526) (lf 53332555816989) (lf 3359063)) (node (lf 119309428007063) (lf 1630279) (lf 127008761233574) (lf 126453501706256)) (node (lf 53330676293663) (lf 1504246261309063238) (lf 134156727894226) (lf 13825064995))) (node (node (node (lf 1138699) (lf 16913031292) (lf 1138699) (lf 1138699)) (lf 96768768688294) (lf 14430134471) (lf 3522847)) (node (lf 86321931657363) (lf 16711622839) (lf 1135030266232471756) (lf 3309923)) (node (lf 50029725442059) (lf 7896134315035445444742) (lf 16712016073) (lf 10201284632)) (node (lf 123708011454623) (lf 53331750363153) (lf 66527500640313) (lf 11677769774))) (node (node (node (lf 2080514059) (lf 131955757547606) (lf 2080514059) (lf 2080514059)) (lf 132504104607919) (lf 66526963769417) (lf 3326259)) (node (lf 47832447049751) (lf 16980074653) (lf 1585320401323098192) (lf 3482023)) (node (lf 837756402579759250) (lf 15638077641) (lf 68727060930637) (lf 113260167282716)) (node (lf 417827) (lf 132506252353681) (lf 1024091) (lf 126456051843126))) (node (node (node (lf 114908697043081) (lf 136354475212896) (lf 114908697043081) (lf 114908697043081)) (lf 133053122240658) (lf 136903761928345) (lf 3195205)) (node (lf 6715326495144419672198) (lf 680003) (lf 133056612294850) (lf 3383707)) (node (lf 8117288054694580748428) (lf 6241787981) (lf 1657386792527724592) (lf 13087522846)) (node (lf 15503515783) (lf 963886882651390098) (lf 16980549853) (lf 133053390143546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec2453c5050ac9 0x1c3a454c25104ae 0x22a64548709049e 0xc72455c3b3073d) (w 0x22a42c048ad86ba 0x22c6031871e915f 0x19bc459c6ff0d85 0x22de37f8634916b)) (q (w 0x22ee0c288b98cde 0x22f643b852310fd 0xbc245fc6ff0cdd 0x11843a348c19172) (w 0x612461c89d10f6 0x20040cf88c58296 0x19e2463c8730f26 0x232617986798c3a))) (q (q (w 0x19cc465c6ef0dd9 0xbcc467c5c3119b 0x1bb437786da91a3 0x121a46ac58111a7) (w 0x13e428c48d786ba 0x236e37f865491b3 0x1bb446ec6ef0d65 0x1714470c4e511bf)) (q (w 0x23960cf84e491c7 0x1ac2473c5230b81 0x1bfc37548e9916e 0x23b637f86b091d7) (w 0x1434477c8b30dd5 0x191a478c52311ce 0xc3c0f286830d5e 0x23d630c86c691e7)))) (q (q (q (w 0xa8447bc20d0539 0x22c6458878a91f3 0x198232ac8bf0ca9 0xc242a848bf91d6) (w 0xe1445648eb860a 0x23f637f86d891f7 0x23fe1e483cd0639 0x1b42480c61d0c7d)) (q (w 0x159432189038dd2 0x240c340490583ca 0x91a481c30f0aca 0x7ac11e49078452) (w 0xf0446a88e69213 0xa7246ac52304ae 0x80414f490b84ee 0x93c179490d81de))) (q (q (w 0x21bc24f876c921f 0x244e063829c9223 0x24562f485eb0fe5 0x1c6a457c523115d) (w 0x1d8248bc19f0336 0x215439e849f036a 0x1394271845108c2 0x9ec00849198316)) (q (w 0x215419b886a9237 0x247e155828e923b 0x15ec490c8fd0d85 0xd041e3831c9247) (w 0x159c2c2492586aa 0x24a63748680924f 0x168a495c4710bad 0xb6c401492d8b62))))) (q (q (q (q (w 0xb7c3f4492f903a 0x42497c92f05c2 0xaf40914931904a 0x24d635c86b69267) (w 0x24e627189378cee 0xbda349c6df0d25 0x1ae434a46df84ca 0x198e30b86629277)) (q (w 0x4249ec8e909c5 0x1aaa49fc15502ae 0x177c40146ab8dfe 0x19aa4a1c7f31283) (w 0xb7c440466b8dfa 0x424a3c7f5128b 0x5540ab89499052 0x24e4178494b8fe6))) (q (q (w 0x253641f80109273 0x424a7c8070021 0x1fb40084951905a 0x12d4258831c92a7) (w 0x255e265884292ab 0x57e0b0800b02bd 0xa4a0b0c6ff0cc1 0x23342e24959917e)) (q (w 0x25760b0866e92b7 0x186c333495f8526 0x258e31e829312c3 0x18e44b2c6ef0d41) (w 0x1a7a4b4c42f12cf 0x25b6375896b8dfe 0x424b7c6630c71 0x187432b47d38fa6)))) (q (q (q (w 0x195e4b286908c3b 0x202c3eb82ab10c5 0x1f5c22887e492e3 0x25ac35849738fb6) (w 0x1bee37e86fa92eb 0x21fa4bbc61b0c79 0x25e63ed880f0556 0x186e30d86b709c5)) (q (w 0x1914139860f0cb5 0x191633e830e8c1f 0x18560f286150c91 0x1752324c227048d) (w 0x160440b497b8b62 0x25fe10885d692fb 0x25224c0c93705e1 0x8fa4c1c15b02b2))) (q (q (w 0x8a42aa49858452 0x26262d885a0930f 0x154a4c5c6eb0b89 0x80c122498d89f2) (w 0x264637f868e931f 0x1b1428849938d62 0x265e2d885d0932b 0x26524ccc6930c75)) (q (w 0x15b42c446178c2e 0x7e4298851c932b 0x10840bd80c29337 0x2676181834282f7) (w 0x24543fd85ed10d9 0x26863778690933f 0x268e18183090a3d 0x424d2c5230a21)))))) (q (q (q (q (q (w 0x208400849a78f6a 0x1d9409b88669353 0x26b611382429357 0x162a492c9250b15) (w 0x96412249af8422 0xa724d9c1f51363 0x162a4dac0e504ea 0x1b724dbc35d06c2)) (q (w 0x11443e449b98c32 0x128c43349bb8f72 0x15ca251c7651102 0xc6c1f349bd871e) (w 0x12404349bf8632 0x1f640f5886a9383 0x271637a86049387 0x19060f280030c82))) (q (q (w 0x17124e3c5210b85 0x107406149c988c2 0x273633782f09397 0x181630386050005) (w 0x181e07c80f50021 0x22fe14988bf0b8d 0x273e15482ab0e95 0x27463d682ab0f61)) (q (w 0x17121e5c3cb0639 0xab44e449d3855a 0x27560f585129393 0xbca4ebc6190cc9) (w 0x159c2a949d98556 0x23f647e868e93b7 0x180a30cc6190ce9 0x8a412149dd8b4e)))) (q (q (q (w 0x186630c86dc93bf 0x159c30146dd85e6 0x278e155877a93c3 0xbbc4f2c95d0521) (w 0x27a62ad89dc93cf 0x1e1c4f5c0630e35 0x27be105824293db 0x912363c9d70d8d)) (q (w 0x1bd434d49d784b6 0x1a2e37a868a8d37 0x1c8a4f8c58b102d 0x93c4f9c7c5049a) (w 0x22a44f949f5846e 0x27de4b586d893e7 0x1b124fcc2ad1035 0x25642e149fb8dde))) (q (q (w 0x27f620c831c92b3 0x16224ffc0671011 0xc72500c585042e 0x104c18e4a0388f2) (w 0x281e22b85c4940b 0x282628886c70525 0x282e2e8821b0ba9 0x1602506c2170bad)) (q (w 0x271433e4a0f8db6 0x16ea4e2c30f0006 0xb6c2634a118bfe 0xf6418e4a1385ba) (w 0x285e27a85a0942b 0xb6250cc2770541 0x106c3014a1b84ee 0x1eb4154872e943b))))) (q (q (q (q (w 0x28860f58742943f 0xcfa511c03b0639 0x26042704a2586ae 0x130c18d84c4944f) (w 0x13161e084e48987 0x1ebc514c5ed0f75 0x1b82516c15b1457 0x9dc47c4a2f8d72)) (q (w 0x28ce20f859e9463 0x174251ac45309c1 0x1c2a51bc53f08de 0x79251cc7ad00c6) (w 0x183e14385910c1e 0x21ba51dc5ed10dd 0x259c2164a3d8bd2 0x3f40084967830a))) (q (q (w 0x23a42704a3f81ee 0x612521c1851483 0x9dc2d24a45819e 0xdac1b689c4948f) (w 0x292e27c859e9493 0x17024adc95b05dd 0x14642cf85210b4e 0x10bc4ba84e4949b)) (q (w 0xc3c4948698949f 0xfac4e243c38786 0x11d418e492987e6 0x14842c54a5188f6) (w 0x280e2398a0294a7 0x139250ac3d31429 0x4d40c24a5591d2 0x118447085c694af)))) (q (q (q (w 0x114c4b448e18a46 0x1caa52cca45019e 0x91a52dc701031e 0x28bc35b49ef93de) (w 0x297e13b85a094bb 0x298629283bd0af5 0xbbc12a82b103c9 0x177c3dd4a6385e2)) (q (w 0x162c2fe857294cb 0xffc28d859f0416 0xcfc18c835906aa 0x1eba533c4f90aa6) (w 0x29ae5188a698bda 0x1464536c2110a3d 0x1f2a538c4f914df 0x29d62da8a738bbe))) (q (q (w 0x10fc198859f063a 0xdcc3dd8a7114ce 0x13e43da855906ea 0x8b413e4a678016) (w 0x2c27c8a670b4a 0x111c234872e94ef 0xa4253cc0c7019a 0x168c35c826b0cce)) (q (w 0x111c089841b0c4e 0x1cbc07f8461055a 0x29ee3d6877514f2 0x1c2253ec26b0b45) (w 0x2a060328a7f806e 0xb43db800b14f6 0x1ed453b83410eea 0x1c2401b872e94f7))))))) (q (q (q (q (q (q (w 0x135453d819d0332 0x44a53dc7bd0eea 0x1a7c0c586ff0c46 0xab4069842f0312) (w 0x1eb4005872f020a 0x2a0e26887b9005a 0xe7a542c1b90311 0x29fa4c9c4e51326)) (q (w 0x16f44dd8993076a 0x1f0426887b9064e 0x25864b086a494ff 0x2a262178a878522) (w 0x854545c2f70f61 0x62c01b87090366 0x26ec1938a8314fe 0x1ef453d84d10f72))) (q (q (w 0x16f43db8a770f82 0x62c0cb8a8a94ff 0x1a7c37f86230226 0x115c1568215085e) (w 0x188e06f802d0e5e 0x188a541c0650e11 0x1dd43dc83271502 0x1f0453f84cd0992)) (q (w 0x8643d687b714ee 0x138424f87528c47 0x14c38486b100ae 0xa4433080650dfe) (w 0x167c2d1854b04d6 0x1ef4224841b0332 0x29fe06684c9088e 0x29f614885a714f9)))) (q (q (q (w 0x1ae437586670b8a 0x10bc34f86a50dfe 0x29fc3dc832708ae 0x2c3ba80ff019a) (w 0x1cbc1568a770f82 0x2040294a7f8f5a 0x624384858b0a96 0xea41da87c50b3e)) (q (w 0xe7c45585a70a42 0x1bac34889c90b8e 0x1a7c35086ff0dde 0xc9c22b80d3085e) (w 0x13343dc81050f7a 0x1cbc1568a7f09a2 0x1eb453b87c10016 0x1bfc31781648103))) (q (q (w 0x4dc24f81850c6a 0x2e605c80c10ea6 0x64c09680c10ea5 0x19bc17741058316) (w 0x2a2e31a86ff0c5f 0x1d4c09b8a8d830a 0x7043d889d1151f 0x41405c812d039a)) (q (w 0x2242c183e08173 0xc6c02b8583810e 0xb0c3d8819f151e 0x1ef405c82a30232) (w 0x11a422380b99506 0x1eb43db84c914f2 0xe7c4cc81848233 0x1d4c1d481370322))))) (q (q (q (q (w 0x108406087b109e6 0x11d409581250586 0x26660e78a828843 0x42406f83270842) (w 0x1dd408c87b909aa 0x188c3e087ad0016 0x29dc1a087bb0102 0x48a08cc7b70f6a)) (q (w 0x1ec43a982c30182 0x264c0c581b30352 0x1ef45428709076a 0x6ac2704421899a) (w 0x9a424e87530f62 0x160c04787cb00ae 0xed43e287090ace 0x1a441cf88ab0752))) (q (q (w 0x1a8437f86ef0d62 0x31c0c3842f0d3e 0x1ef419389bb0842 0x46426884cd0f72) (w 0xd0418d86230102 0x1edc53b87c10f6a 0xa42040c5bd0f76 0x29f44e4411984d6)) (q (w 0x1bfc35c86eb0cce 0x34c217869f0d4a 0x1ee43de832708ae 0x29fc15684d1099a) (w 0x1eb453b87c10e5e 0x13242688a7a8843 0x1dd42238a790172 0x1eb426884c908d2)))) (q (q (q (w 0x29dc1a087bb0842 0x1f1205cc7b70f6a 0x188e1d483b70b16 0x29ee3ba8a810f6d) (w 0x6144b7c96f0521 0x168c09b819104d6 0x30421187b10ea6 0x4ac09282a30586)) (q (w 0x29fe2b387ca94fb 0x11d453d899914f9 0x1dd426a810901be 0x1eec21087ad0016) (w 0x2e43dc87b50682 0x298223aca770f6e 0x1a243e286b90dc2 0x87410a83530b16))) (q (q (w 0x29241f18527075e 0x31c06c80e1150a 0xc6c3df87970f66 0x1ef43db83270802) (w 0x1ec2016c02d099a 0x293c48c82f70366 0x1c241da8219042a 0x1a7c37f86b1006e)) (q (w 0x1eb42ad802d085e 0xd043dd84210102 0x1edc3dc83270f6a 0x1ef44dd8a770f82) (w 0x16f405c8475099a 0x23c13487b0805b 0x148c1d481ab0f8a 0x1b2428684df09c2)))))) (q (q (q (q (q (w 0x1ae427a849f0d62 0x1a942ac87530dfe 0x10bc02480570d3e 0x6e454280c70b06) (w 0x13343de87b7064e 0xd4c03d84e48d13 0x1b0c37f86870d62 0x1abc35f84f70a1a)) (q (w 0xc52486110a4e 0xed419380d901c2 0xb8424e87ca80f7 0x1ec43a986b109be) (w 0x1a7c0d981a90dfe 0xed403d842f149e 0x26ec01686890e12 0xc9c23a84cd0f7a))) (q (q (w 0x20421080b90f72 0x1efc3cb87b30b7a 0x100418d85430b1e 0x1edc3e087ad007e) (w 0x1eec3da8a770682 0x174c1518290805b 0x199c364850d0a42 0x1ee21786a50d72)) (q (w 0x1cba040c26b0f5a 0xc9c040847701a6 0x282c22484670f72 0x16cc2cf85a309ea) (w 0x1f12040c7c10f5a 0x237427040b994fe 0xb43e440d98d42 0xb653b87b70102)))) (q (q (q (w 0x29121a9c3a9074d 0x139409b86bb1202 0xe9c02b83a90ea6 0x1eec26787b900a6) (w 0x1dd426587bd0332 0x124c216442189a6 0x1bfc31f869f030a 0x11d635d86b10cf6)) (q (w 0x127405c468781be 0x1c2434384e1098a 0x11dc39781990842 0x167c2a58a0b0892) (w 0x132c3de87bb0b66 0x133c3dc84d30eea 0x1a2634384e48843 0x1eec0cc835386a6))) (q (q (w 0x134c3ba84cb0f7a 0x15ea350c4cf0f72 0x1f1435b8523145e 0xe9c1d483d109ca) (w 0x237626587bd0f82 0x132c3de83530f75 0x133c3dc84d30eea 0xe9c042812286a7)) (q (w 0x1d4c16182f70182 0x67c0c987090f62 0x1cbc1a9818b033a 0x133c21089bb0d42) (w 0x132c3de84d30eea 0x133c26983430212 0x1eb400587b5005a 0x664344402d94ee))))) (q (q (q (q (w 0x282c22484770e5e 0x29540c240858b66 0xf4417089bc86a7 0x64c38487b10ea6) (w 0xd4c210c19d033e 0x1ef43dd80851376 0x134c3ba80df0996 0xe9c1d484cf0f72)) (q (w 0x1eb43da84cf0686 0x216016812f14ee 0x1a262d984671415 0x148c350c3b30af5) (w 0x177c3e585670f8a 0x156c31a86ff0db2 0x1cbc01b8582945f 0x62c0ce81990e12))) (q (q (w 0x1a243e48a2f030a 0x1dd43dd87bd14f2 0x1f0418d84d10992 0x34c03d45838f6e) (w 0x282c22484770e5e 0x1f042d985a304d6 0x25a40c2407b8f5a 0x1d4a52ac0df12d3)) (q (w 0x6640d2877502a2 0x135c0c084d494f3 0x29ec516877494f7 0x177c29180b8945b) (w 0x29ca05cc6c90a1a 0xe7c1d484f30962 0x112422a83f31492 0x10bc21880710316)))) (q (q (q (w 0x18f434a86a5030a 0x1dd406f80b90d72 0x28b43de84cd0f76 0x1ee4193807b0f92) (w 0x1efc3cb87b30b06 0x11c09787ad0802 0xb4026855909ea 0x2143db87b50682)) (q (w 0x1eea016ca770f82 0x8b450d407b94d6 0x614063807a810b 0x28bc3ba87af0296) (w 0x13243de84d1010a 0x1ee26787b70f76 0x1cbc0798469088d 0xd0403d81990b07))) (q (q (w 0x133c01687b50f82 0x13243de84d10eea 0x146a03dc6890f92 0x29de0fe863d8a62) (w 0x13e42cf85b50ae6 0xebc2724a7b8636 0x29fe13b8a6894fb 0x111c20d8a818b46)) (q (w 0x612542c7bb018e 0x11842704a2f945e 0x1dd45428a2e951f 0x13243de87bb09a2) (w 0x28be09784cf0f6e 0x1ec5178a790b05 0x1ef434487c90682 0x1f043da84cf0992)))))))) (q (q (q (q (q (q (q (w 0xbda03dc02d14f6 0x64c3a9458384c6 0x1afc27b850c945f 0xb40428a2a950b) (w 0x29e406783529523 0x282c22484770e5e 0x29e63ba812f0b66 0x23741f3856714e5)) (q (w 0x132c3dd831b0ab6 0x29e43e489bb0842 0xe9c3ba87bd0752 0x10863dc84d30996) (w 0x23762d182771455 0xbdc14e81d10201 0xba42b98265056e 0x24fc13b85a30b6a))) (q (q (w 0x1eec53484cd0636 0x2c3da8a2d0f7a 0x1ec1a18a910842 0xb60168a7b0f6a) (w 0x1eec03dca750b3d 0xb62016c02d0a92 0x28ac48d85a50a96 0x29943e544218f6a)) (q (w 0x168c515c5b5127f 0xb400884210162 0xb7c3a9402d8f6a 0x127424f87cb0163) (w 0x1eb434384e10843 0x1dd40cc8a6904ee 0x202516c4d30f76 0x1cbc51687b711ba)))) (q (q (q (w 0x112450184770f7a 0x1a242d187b91416 0x20618d87b50b66 0xa6c0cf82a312b5) (w 0x57416d81fb0f62 0x152c2d182d90b4e 0x1c0028a4704ee 0xaf414f48dd8eea)) (q (w 0x23745344a2d83f6 0x1a1c27048dd8f76 0x1ec416d87528d0f 0x1084343819f0326) (w 0x23743d68a290f5e 0x1eec3ba87bd1376 0x133c26984cb0f72 0x28b43974a298f92))) (q (q (w 0x1ed451f88dd08c2 0x1ef4268802d000a 0x29742bd48dd8992 0x108429183b309c2) (w 0x177c3e585670f8a 0xb0c0824a3f8ab6 0x1c243d884690062 0x6640ce819f0e5e)) (q (w 0x13243de84d10eea 0x17b451f87ae820b 0x23c0e0805c88d3 0x1f1438482670116) (w 0x138c1d483b3076a 0x1ae435b827d0842 0x167c2d184f50172 0x111c18f802314ea))))) (q (q (q (q (w 0x1124230872f01e2 0x1ef446e810508d2 0x1418d84c90f76 0x4163db802d000e) (w 0xc3a46ec1fb1431 0x49c39746858d0a 0x181c46e8a68947f 0x143da87bb09aa)) (q (w 0x23a46ec7ad09ae 0x1c240188a7984ce 0xecc1da872f0f8a 0x10bc26f80d30752) (w 0x62c35c86a50d6e 0x108419384690172 0x167c2d184f504fa 0x1ee400387bb14ea))) (q (q (w 0x1382234c28d0f6e 0x11a446e4a2f945e 0x168a234c7c91376 0x1eec534827714ea) (w 0x2e427a807a91bb 0x13cc259805c80f7 0x1c240e780310112 0x29241cf83a900ca)) (q (w 0x115422b83f30e5e 0x1a9421784310892 0x37c03d86b90d2a 0x1eec3ba88dd0f5a) (w 0xc9c23487bd099a 0x28a43db81050f72 0x1e5c3d980810f92 0x14200831b0f7e)))) (q (q (q (w 0x1ee3e0802d0026 0x2062b981ff0c79 0x202082c0290a35 0xc6c27c859f0b6a) (w 0x1cba016c02d00f6 0x23bc2e3407b81e6 0x1f043e285230a1a 0x18f6476866088d3)) (q (w 0x248c286466189c2 0x34c0d88a4e8d2b 0x148c1d9869491bb 0x248e35c86a491db) (w 0x1dd2514c22d1235 0xb0c17b4a7b80ca 0x23a647481849523 0x148c47388d30af5))) (q (q (w 0xbba549c7c10f8a 0x2a5e35d8a958cf2 0x2a4a334c67b0cd1 0x137a549c7c50766) (w 0xa5254cc57b14ba 0xafc2eb4a9b8cd2 0x2a7e1d9857e953b 0xd0e2678343074d)) (q (w 0x2a8618e856b14e5 0x2a82016c7b5005a 0x9dc3d64aa18f6a 0xb601687ba9547) (w 0x10aa552c4151415 0xecc193857b13ee 0x2a9e06f818493ef 0x2a92554c56b127d)))))) (q (q (q (q (q (w 0x19f2552c31d1406 0x19f618786bd0dea 0x1ed41fc8aa90639 0x1abc3724aab805a) (w 0x2ab618785af0d06 0x17042e383b90512 0x1b643758a610af6 0x29ac3d64a618a46)) (q (w 0x1a7c21680c701be 0x1dd42ef8a610dfe 0x148c4fb87b709a6 0x1eec50587c91376) (w 0xc742008411082a 0x1ecc55587b91552 0x156c2c787b50f7e 0x1f143e0802d07d2))) (q (q (w 0x2986291850c93ef 0x188c27981cf0e11 0x188e26587b70752 0x13dc1d683b10cf9) (w 0x1ae436c80b90af6 0x1ecc34f86a50dfe 0x156c2a187bf0f2e 0x92431140b98a46)) (q (w 0xa7a352c57b0afa 0x188c0f38a6b8426 0x1a3c361839f0a22 0x1eb435286d90dfe) (w 0x35c06f872f1492 0x115422b80c701ba 0x148c05c842b0862 0x104420987c90a82)))) (q (q (q (w 0x2aa418e8aa50802 0x1ed43df87970f66 0xb41f4855b0b1e 0x13343ba87bb0f8a) (w 0x1ee426587b7064e 0x1f044fb87bd0992 0x1cbc1348a908173 0x6740cc87b10e12)) (q (w 0x10b2311c18b033e 0xadc14d49f792ca 0x2aa62b3893e954b 0x8342eb40b98172) (w 0x146a555c5350a36 0x2ac629a8aaf83fa 0x16c418e84111415 0x1a041874ab38ad6))) (q (q (w 0xb45598a728d03 0xcfa559c7bb0f6a 0x2ad628c851b0052 0x29a255bc3390a3d) (w 0xe9419c85591452 0x15ea55cc4f90f6a 0x1edc55a83b30a42 0x2a8420a85a11572)) (q (w 0x10ac34f86ff0db2 0x1ed421f87b91376 0x1f1401683e90ab6 0x13e45598a6f063e) (w 0xb2550c7bb0172 0xb4c13e4ab3887e 0xddc2d085591573 0xa7c1ff831b082a))))) (q (q (q (q (w 0x86c0028007004e 0x132c55a833f0422 0x29bc01687b51566 0x2a843de80b909f2) (w 0x16c4301402d9552 0x1cbc06683528173 0x11242388193026e 0x2e425e8a0b0ea6)) (q (w 0x2a862ef87cb0b62 0x177c3e585b11501 0x1eec1d98aa10f5a 0x133c3de87750f6e) (w 0xc7401684c909a2 0x2a12540c7c50f6a 0x24a430885250d5e 0xdb41f980170006))) (q (q (w 0x1a7c455842b085e 0x1ae437f86c90d1e 0xc9c26f86b70d62 0x33c397436d8766) (w 0x25d426f4525885e 0x141a14a85885e 0xb4c1b6822f0f6e 0x11242aa87bb0f7a)) (q (w 0x125c1c3838d096a 0x16c405c85a31416 0x2a043dc8a650f96 0x163c3df87970f66) (w 0xdec3e0802d0a86 0xdb63e287b5063a 0xc8c532c683061d 0x13d4323850d0d5e)))) (q (q (q (w 0x16ac2d6859f03ca 0x1bc436488e70b4e 0x137c2b086b70d72 0xc8e1d985231532) (w 0x16ae2d384f50b3d 0x283a540c5bb0b3d 0x15943778a0f846a 0x170454986cf0dda)) (q (w 0x167c35e85a70dea 0x1e5c3d984f509ee 0x148c2a1858f0f7e 0x15963e283b30f82) (w 0x1ac426f84970c05 0x23c436185a70dfe 0xecc3e085230a1a 0x125c4ee46bd8f8a))) (q (q (w 0x1ac437584df11ce 0xc9c2b286bc93bb 0x8d44814aa18f6e 0x160422f84591207) (w 0x1ecc36c89dd0af6 0x27763e585230f7e 0xbba554c8df0b81 0x19dc50c8ab393a2)) (q (w 0x1adc0c286b9018e 0x1ec426f81370326 0xb7c16e84210ea6 0x148c2b2850f03ce) (w 0x1ebc36186350f96 0xecc4ee86ff0bda 0x15963e287c10a86 0x441b9822d0aa9))))))) (q (q (q (q (q (q (w 0xc7c22380f101ce 0x1abc35f84f70a1a 0x1164397830f0d06 0x1594224846108be) (w 0x1e5c3d985ed0f5e 0x148c2c787b50f7e 0xecc4ee86ff0d86 0x150c3e0837b0f8a)) (q (w 0x1dd43db87bb0bbe 0x132426884cf0f7a 0xb4c2d145658f92 0xb7c2108a2e8c6b) (w 0x170437686ef0d66 0x155453486350b4e 0x148c26983710eea 0x26ec2ef87cb1542))) (q (q (w 0x1f243e2837b0f82 0x1eba31ac5650f72 0x17b42d2855305a6 0x298a376c8f109ea) (w 0xb743a987b10322 0x19bc2f687af05be 0x13dc28686c30dfe 0x1a0c35786470d7e)) (q (w 0x1bb422a844d061e 0x1f2c4aa86030b4e 0x1edc3ba83270bbe 0x18d43de84cb099a) (w 0x163c3df87970f66 0x1f24291837b0a86 0x15943dc87c10f8a 0xb43da831d06da)))) (q (q (q (w 0xf5c2c4436d8f76 0xe3429d85848acb 0xb0448546358172 0xb431a8a728d07) (w 0x18d61b687b5063a 0x52c09b80b10f5d 0x1bb62688a7a8d87 0x741f983eb1491)) (q (w 0x144c1cf842b0a4e 0x1b24347869f0a1a 0x1adc35886b90dfe 0x7619384df150a) (w 0x293c151891313a1 0x16643d881b312b6 0x1d4c30182e10b4e 0x7424e849f0f96))) (q (q (w 0x1bb43dc89bb064e 0x15443de870909ea 0x28541c683d70f6e 0x28041d483c7070a) (w 0x1e5c3d986350f92 0xc743e0802d0f7e 0xdb63dd836d0f6a 0x2e41f9c4191415)) (q (w 0x16cc01685df0f96 0x37c148452786da 0x149e29387ba8c6b 0x2a62347cab30f61) (w 0x2a5c270469f8abe 0x154402883768ddb 0x29843e246ff8aa6 0xecc34f49138f82))))) (q (q (q (q (w 0x1ea191c5230646 0x1ee3d889d1056a 0xc8c47685f711e1 0x26843624323864e) (w 0x17de3e289131156 0x16d434fc4b10c05 0x1eec34f8a728d8b 0xc8c35e87ca9343)) (q (w 0x1efc3cb87b30f8a 0x1f04193859f09ea 0x127430187ca8647 0x1e5c3d9801d092e) (w 0xea43dd86bd8f7e 0x1ef44dd83231402 0x1f243e087b71342 0xc8e2cf84f50f72))) (q (q (w 0x64c3438a7f0f59 0x180c24b84bb0ea6 0x1ef44dd85df0f96 0x134c26587bb0eea) (w 0xdb429385a30646 0xdb451587b9005a 0xc7c06384468647 0x1b2431f8913030a)) (q (w 0x1adc35d86b90cf6 0x10643a9819309c6 0x180c25d86c3092e 0x1f141d985df0f96) (w 0xb7413b868e8c7f 0x1ae433b85ed0f5e 0x180c24b84e30d6e 0xea431185df0f96)))) (q (q (q (w 0x1f242d1863f1402 0x1bfc27a8a750eea 0x133c3de87b70f76 0x149c19184c909a2) (w 0xb43da836d0636 0xdb624b84de8647 0x24fc293c9550c05 0x18fe19388aa8c47)) (q (w 0x1392347c2d3045d 0x14434746b78752 0x13e42a8898d0b4a 0x143a191c323005a) (w 0x25b421549a183ce 0x28be15a895a9457 0xbca524c52714e5 0x9414d4a638552))) (q (q (w 0xaec2ea4a73853a 0x13f618484fc94eb 0xffa53dc0a70185 0xc0c1a243ff860e) (w 0xcf6181833c868b 0xdda19fc303067d 0xc0c1a04377860a 0xde618283788683)) (q (w 0x27ca47dc30511f5 0xc0c51249f385d6 0x284620f8a10944b 0xdba2d7c5070b5d) (w 0x774112436f85fa 0x896281852a83bb 0x7ba139c1df04e5 0x14142b141ef83b6)))))) (q (q (q (q (q (w 0xfde17f83f68a57 0x7c20f9c1db03e5 0x78427b41f183b6 0x13de0778a2c83c3) (w 0x24a22b1c5070c1d 0xc0c492460f85fe 0x237622988dc924b 0xa00ec4510039)) (q (w 0x184c00146118c22 0x182630480028c27 0xa305c60b0005 0x190c0f240038c1a) (w 0x79632381e48c1b 0x18c2187c67f061d 0x1bbc31246318dfa 0x189e35c86268c4b))) (q (q (w 0x18ca314c67b0c51 0x1bd432546338cf6 0x182637b86088c87 0x1962187c6f7061d) (w 0x1ba430546478dd2 0x1836374860c8c17 0xa325c6e90d01 0x1abc30840038dae)) (q (w 0x19663578a648c23 0x1942316c66d0c59 0x19b432f46518cda 0x184e33686128cbf) (w 0x786280830103c1 0x4227dc30909f5 0x1dfc00845018612 0x19ee41b80108cdb)))) (q (q (q (w 0x4233fc75d0021 0x20cc00846819076 0x1ae638980108d5f 0x29622b1c1df0ac5) (w 0x105431146d78332 0xc8c01687b5063a 0xb43da8a488c47 0x115422686588dd3)) (q (w 0xe7c2bb86a4889b 0x24ec36d872f05e2 0x1b244fd84570cf2 0xc9c48988f10d96) (w 0x13243dc84cb0f6e 0x1a963e087c50a46 0x782377ca2b11cd 0x112422686a50d7e))) (q (q (w 0x1efc3e285410dde 0x132c3db83270f66 0x1f243e084c90f72 0x1d4c3d881911402) (w 0x1f2c2d882df05ba 0xe1c2f685df0f5e 0x165c2a88369070a 0x150c2c786e90b4e)) (q (w 0x1eec1bd83e9005a 0xc8c31184cd0eea 0x4419d83fe86d3 0xcfc5364541816a) (w 0xddc18d83ff000e 0x14426484cb156a 0xda427c898d0aa2 0xda63da802d0646))))) (q (q (q (q (w 0xda43e185e90f75 0x188e2f487c286d3 0xbca352c3930b11 0x2bc47c46e9856a) (w 0x1bde11882d88deb 0x15fa37ec67905e1 0x197241bc2f10c32 0x25b421649298c22)) (q (w 0x232c2e3496d8b8a 0x28b633482909457 0x28ca524c137154d 0x10542d24a338826) (w 0x15bc34f4a598b42 0x3e407a85008d3f 0x29b605783fe94cb 0x1b0253fc0b507fd))) (q (q (w 0x9241784aa18c26 0x2aee46685c69567 0x9242908abd85e6 0x168a55fc5890b0a) (w 0x2b0e1358ac187d2 0x285a562c1371489 0x3d414e4a1784d6 0x115c4fb4ac784f2)) (q (w 0xfa421649f78c72 0x2b2e19d89a69593 0x25b2566c0cf12cd 0x17943dd496d81a6) (w 0xe7a568c7c7159f 0x1dd247ec57b11fa 0xad451f4ad3830a 0x1ee3d882a300f6)))) (q (q (q (w 0x1d4a51fca6f0f81 0x33c4fb4ad5826e 0x2b5e069842c93ef 0x1a9a4b6c2ad12d9) (w 0x19643694ad9952a 0xc9c51f452b8a56 0x6545224a3f863e 0x15842af88f295b7)) (q (w 0x23ce2b786028ac3 0xbcc56ec6190b01 0x2b7656e82f095bf 0x1cba37ac0b50de9) (w 0x7143d888a90dd2 0x72e0e4818b0396 0x1af2374c2150111 0x165c3e08a010752))) (q (q (w 0xb43e484f509f2 0x6ac51346bd8646 0x28041c689e095c3 0x13e451f4ae38b2e) (w 0x10ac51fc3270f82 0x29ba572c32307d2 0x263427c822d1596 0x2b2e19183fd005a)) (q (w 0x180c16e817b00f5 0x239c29185a70b8e 0x1ee41fe8acb0f82 0x1acc4b588cb15ca) (w 0x1f141d984df0d62 0x1ee191802d0f92 0x2b9e2a883851401 0x2ba601687b50dfe))))))))) (q (q (q (q (q (q (q (q (w 0x165c5718a0513c1 0xc8c210807b15d2 0x17a43d787c3005a 0x1eec3db87b50bda) (w 0x146a03dc7c70f96 0x137a502c52103ce 0x179403d4aeb926a 0xc7203dc7bb0f7a)) (q (w 0x1252576c4bb097a 0x244c1cec39d0d56 0x1dd44ee86c31166 0x2b2c1d987c109a2) (w 0x1f2c3db87c90f8a 0xc741bd83e9005a 0x1ed43e1832307f2 0x12545718ae8892b))) (q (q (w 0xdec32c86bf03c2 0xb419183f9063a 0x17b42f487af0f86 0x1eec3d987bf0f6a) (w 0x1f2422c845f1376 0x12563e58acf0f8e 0x29a2355c02d0c45 0x1ec24a8a698842)) (q (w 0x241203dc7bb0f7a 0x171c2c082350512 0x125647385231532 0x12041bd8acb0f82) (w 0x1f0c1918411063a 0x1f1c2f685e90f5e 0x1acc4dc88cb0bca 0x1efc3da84df0d6a)))) (q (q (q (w 0xecc22487c90f2e 0x1ef453487bd0f8a 0x106450e49058f6e 0x2ba45718322943b) (w 0x287418e85e90f86 0x1ed42f287c70d56 0x1eec03d89050f96 0x1aae0d882ee80f7)) (q (w 0x2416198852f0a31 0x1bfa567c2e10f61 0x13e44824aef862e 0xd641aa858495e3) (w 0x16241af858695e7 0x2bde27c8a8095eb 0x16ba57cc4f90aa1 0x167a57dc5c70512))) (q (q (w 0x170257ec5b507f2 0x1ac3094afb95f6 0x184a57fc3ab0d0a 0x2c061cf8045002e) (w 0x10ac217809b07ed 0xfdc580869c9607 0x26e215842f0136 0x1c22582c31f11b1)) (q (w 0x6ac0d487b10b06 0x1ab42574b078316 0x1141b744af8c96 0xe2c04446ad873e) (w 0x1ec4161872e9613 0x2c1e0d581a5160e 0x3b606380ed15a5 0x15ec2c083831205))))) (q (q (q (q (w 0x24dc27043838a46 0x1ab4580868c9207 0x2c0615e829c95a7 0x146a585c5a70b41) (w 0x279a586c51f06b2 0x17fc2d14b0f81be 0x2c4e29e89269623 0x2c561d483b30f8a)) (q (w 0x1f0258bc53d0b09 0x1af45744b19803a 0xe7c24684de8d7b 0x1a8c4b286930d66) (w 0x13e458c4b1b8856 0x1ed437f842109ea 0xe643cb87b30f7e 0x28a45334b198f76))) (q (q (w 0x2c3413d81ff134e 0xc8c3da84f90b4a 0x148c2d58694934f 0x269c3e08a93064e) (w 0x2c642ad85670f8a 0x16ae1918317162a 0x27842cb8aef15d1 0x2c6a34ac7b50ace)) (q (w 0x1a543e283b3147e 0x1f241cc85ab07d2 0x17b43d789bb0f72 0x177c3e585e50f8e) (w 0x16ae3dd85e90f86 0x13e457c83870dfd 0x28fe16f84c0934f 0x1af4533c3170632)))) (q (q (q (w 0x1af63dd84d70732 0x1ac44b58a6715c9 0x1af43e283b309be 0x1f2c3e185ab092e) (w 0x177c2f487af0f8e 0x26ec3dd85ed0bca 0x2bea2d5c4d70f72 0x1b5437388a7061a)) (q (w 0x171c11a82890c2a 0x26e4465858111ce 0x137c54c86b50d66 0x24f40c242898a46) (w 0xd741b089268d7b 0x24f615682908dab 0x2a4e13582770f5a 0x2a642a385450bed))) (q (q (w 0xecc3cb87bf0512 0x15163e287c10a46 0x1b6c37288cb15f5 0x126c24c83830cb2) (w 0x19f2144c5230512 0x23b447e81e106d6 0xbba1b5c3b30a46 0x27440c98383919e)) (q (w 0xb7c16e87530f62 0x283a2a3c6030b4e 0x17de48988a713f6 0xcc429bc53711b1) (w 0x123c26d80ec8db7 0x138c58380b081db 0x1b84480893501da 0x1ebc2ad857b0dc6)))))) (q (q (q (q (q (w 0x151c2ef87cb0bda 0x2bd41338a828163 0xe642b386950646 0x151c58081d681db) (w 0x148c2cd82df05ba 0x1ec22087c10c06 0x1f241918acb005a 0x13443ba87cb09ae)) (q (w 0x3cc058407b8f8a 0x177c3e585ed0f5e 0x1d4a058c4610e5e 0x138c583819f125e) (w 0x15ec37089350842 0x177c2f687af0ab6 0x165c37f44218766 0x1ed422384210c06))) (q (q (w 0x1f0c18b84d10eea 0x1f1c2ef87cb0bd2 0x10861cc87bb0bca 0x166426dc8f71431) (w 0x156c30186ff0a8e 0x2c4210831f06d6 0x148c144844908b2 0xc5c1a386db0f82)) (q (w 0x3b43e283b300f6 0x1efc3da84d10eea 0x1f241cc87970f66 0x177c3e585ed0f5e) (w 0x17943e385e90f86 0xc7203dc5ab0f76 0xc8c57483f915c6 0x17da058c5670f6a)))) (q (q (q (w 0x196435f86d303c2 0x117c22c837b06d6 0x1f042a2831d0a46 0x1ed41918acb07f2) (w 0x177c3e487b30f7e 0x17a43e185ed0f5e 0x1f141d985e50f8e 0xdec1ce89dc81db)) (q (w 0x1f1418e87c10766 0x1b0c1f483f9134e 0xc8c01680b101da 0x1f1c3e483990f6a) (w 0x1f0c2ef87cb0bca 0x1ec24b87bb0bd2 0x299c2d584d10eea 0x177c3d787cb00f6))) (q (q (w 0x1ee26b87bb0bda 0x2c6224847b0a49 0x2a0a076c3270855 0x15cc2a8428987b6) (w 0xe762af857a86d7 0x79c210c2770535 0xbcc28882a313a2 0x1b8c36c86791166)) (q (w 0x1ec445788a9034e 0x7ba292c5230e12 0x144432880d301a2 0x25ac45986c1085e) (w 0x171c23486eb03c2 0x1f143e08523056a 0x7be50987b081a3 0x31c234c2a31215))))) (q (q (q (q (w 0x29240c282f30f5a 0x24040f781370322 0xc9c28686cb0cf2 0x92427a87c10ea6) (w 0x1bfc4d385210972 0x159c49384f30b12 0x17a43d787c30daa 0xe643da83d90bda)) (q (w 0xda418c8317127e 0x1dd426487b915a2 0x1ec3de87bb099a 0xa26144836883df) (w 0x143447384f51615 0x19a447a86eb1526 0x2c435386a312d6 0x33c3e08523064e))) (q (q (w 0xd5c1b0872f11b2 0x2c61b4844908f6 0xffa144c28909e5 0x17ec2cf85a104f6) (w 0x30a23dc9a709f2 0x1516095812d0146 0x346397845701a1 0x85c17b87b10a8a)) (q (w 0xc643e483650436 0x1c241db852486cb 0x49453d8b108a4b 0xd14003802707fe) (w 0x151e18c803906ce 0x13a43d8852501a2 0x1f0419383650ea6 0x1ed41cc831908f6)))) (q (q (q (w 0x1f0c05882890972 0x13343ba85ed0f5e 0x1f143dd85e90f92 0xda426487b903de) (w 0x1ef449f8ad10b1e 0x2c41448a1300f6 0x17b42f487af0f86 0x1dd43dd81ef0f8a)) (q (w 0x1f2426484cd0f72 0x2b441b48319062e 0x1f0a058c07b0f7a 0x24fc3dd85e91626) (w 0x1ef4568836907b2 0x26643de40d180f6 0x29320f7c0b100f6 0x1f0431c84f91196))) (q (q (w 0x124c18f8327148a 0x2b44216842f07d2 0x17a43e180b10316 0xa2606787c908ae) (w 0x24040e58ad50309 0x33c14486a70cf2 0x13343ba81ef0e5e 0x1ec3de87c90f76)) (q (w 0x3443e280b10316 0x2c426487b88163 0x191203dc07b0f7a 0xc72058c6ad0d16) (w 0x1462068c46f08ce 0xd5c55a41cb8a66 0x11dc18e41ef8a32 0xb1c17b428988fe))))))) (q (q (q (q (q (q (w 0x10641c688ac86cb 0x11ee2b5831c88cf 0x1a32292c2c70bad 0x9d4150455f8c26) (w 0x16ae29a8a9c8b2f 0x161c2fbc2130bad 0x4aa328c5670a76 0x1484493468d806e)) (q (w 0x1b0606987ac8d2b 0x186a361ca15124d 0x62c044461b8752 0xecc49387c48da7) (w 0xea42c546e18752 0x1e5e0138a248dff 0xc8a3dfc4390a31 0x13e41ab81ef086a))) (q (q (w 0x2e23e1c7b511b2 0x1ed4299802d134e 0x14ce49b84e4805b 0x1392456ca5d09c5) (w 0x242c50f48af926a 0xb743d882ef0546 0x1aec33c85ed0f5e 0x12f43a981a509c2)) (q (w 0x2e43dd8437092e 0x11c42b583230e5e 0x1ef43da80d108de 0x2b4449f807b0892) (w 0x13d447a850c8f6b 0x2d421585a10d46 0xfa420883ff064e 0xd8401683230f82)))) (q (q (q (w 0x16c422483990a42 0x9dc360402d8f72 0xc8c2d1847f0e5e 0x1ebc2448a8507d2) (w 0xc9c22485ed1636 0xb43e186e10f82 0x1ec2d887bd0732 0x1ed43dc8ad1127e)) (q (w 0x10b2016c6230f76 0x5844b582911586 0x1eea311c2ef0cde 0x19f40f0402d805a) (w 0xfbc2af836e8cfb 0x10ac0228017061a 0x26444b588ab0136 0xecc26f8a850d62))) (q (q (w 0xdbe51f80b8808b 0xb42afc5b11415 0xb603d893f15a2 0x1b062cf8a7f0b41) (w 0x2b441b484790abd 0xb649f802d00f6 0xc7203dc5690639 0x114c56b447986e2)) (q (w 0x1ed652e857e8dc3 0x159c36a8a1d0901 0x1f0e0ea82f68f83 0x1302467c8df09c1) (w 0x95430a48df8632 0x1d4e567875291db 0x147247bc38713f9 0x31c56448fd8a42))))) (q (q (q (q (w 0xf1e1e383ca9217 0x159c36a8a1d0639 0x1b56109858a8797 0x244e18b831b0901) (w 0x10ba4ccc0df1189 0x1a0c39749d1863e 0x196437246838f5a 0x168c5538aa28e5f)) (q (w 0x17b43d783e90926 0x37c067868293bb 0x1ebc4ee842d018e 0x1aec48085b10bda) (w 0x1a0e27086b112d6 0x1eb406384690b89 0x277455381850b4e 0x1dd426787b90926))) (q (q (w 0x1eec2f687af09a6 0x1eb2234c02d0f6e 0x10b406380df1462 0x1f242f687af08d2) (w 0x24044b588cb0d06 0x138435d86b10d66 0x1eec26987750f72 0xb43db84cf15a2)) (q (w 0x11242af89ba88d3 0xb43db84cf08d2 0x11a63de893f15a2 0x11a40cf81930ea5) (w 0x1edc2698775127e 0x1392234c7bd005a 0x1392341c57b14ba 0x81c55b475388a2)))) (q (q (q (w 0x81c19c851c8f5f 0x24fe55484e48f93 0x14d44eec2c90bad 0x72e19681ca93fb) (w 0x1ef42348a690f75 0x283e52e858088d3 0x10b250fc3c1098a 0xfc42154a2587e2)) (q (w 0x16a62d4895a947f 0x1eda526c0d30525 0xb6234802d0996 0x175a234c6690525) (w 0x17242c24a67858a 0x16e2534c56d0c06 0x2a0e2e98a7f8836 0x1ed61e087b50989))) (q (q (w 0x170a549c4f90b41 0x2bc0084aa392f2 0x177c3ec4aa9804a 0x1f9c16f8754956f) (w 0x1f82561c49d093e 0x8ac2aa4ac98bd2 0x2b3e0a787d29597 0x1f92568c4ad0dd9)) (q (w 0x8a416c4ad5856a 0x2b8e24e893895af 0x1562572c0250021 0x277c3d64ae989f2) (w 0x5460a88ace960f 0x1f52567c22d05b1 0xad43764b0b80e6 0x5243084b1188c2)))))) (q (q (q (q (q (w 0x12cc18e4149828a 0x127c57044b3896e 0xabe15782ee9627 0x7924cac3d71329) (w 0x6441784b158496 0x2c6e032870a9633 0x167a58ec54b0485 0x161a58fc41b0822)) (q (w 0x7e428e4b1d963a 0x2c8e13082429643 0x48a592c4f9163d 0x10441ff4b2783b2) (w 0x2cae13082449653 0x29b2596c1f90a35 0xe241bb4a6d8822 0x143a597c5590aa6))) (q (q (w 0x1cbc57d4b31916a 0x2cce1318a908e5f 0x2cd63ec85ed0f99 0x2af612785231579) (w 0x2cde2e388ef0a21 0xc7259cc57315f1 0x13e459281ef06c2 0x2cf60de82f69677)) (q (w 0x16ba59fc1f9047d 0x197437282730bc2 0xdf42bd46e5850e 0x1b2449d83ad073e) (w 0x1d3a1bec8b30db2 0x9241204b418352 0x2d0e490850e8483 0x147c29081e7117d)))) (q (q (q (w 0xa6416c4b458a32 0x257e4af82f28533 0x16925a3c0ad0021 0xaa44af4b4984fa) (w 0x21bc1e8871892bf 0x1cfa5a5c24f049a 0x69c1784b4d8362 0x21ec1e8871a969f)) (q (w 0x29ba5a8c24f049a 0x8bc2ac4b538662 0x2d5e127895e96ab 0x2d66110861d0479) (w 0x8f2531c24f14c5 0x19c38d46558caa 0x3e407a893096b7 0x294e1d48a5296bb))) (q (q (w 0x2d7e07180e91291 0x267203dc9b700f5 0x2ec0b2499d86ae 0x2ae42ab40bb8276) (w 0x4ee2b58603070e 0x4ec18380d10d81 0x16c42d0859f016a 0x4ee2d88a0b163e)) (q (w 0xe262a983890ab1 0x1c122abc4330d81 0x1c5255cc06700e6 0x2ae43c08b6180c6) (w 0x210a5b2c08b16c7 0x1a0a5b3c8530bbe 0x177c43746838766 0x1cc3c34b69913e))))) (q (q (q (q (w 0x2db606f842c96d7 0x203c3bd819d0e1d 0x22042ef886696df 0x2dce2ef885296e3) (w 0x1f645bac5df0fcd 0x21ac2ef889096ef 0x2c7c2ab859e96f3 0x2dee25684e08aaf)) (q (w 0x20325bec2130ba5 0x2e0640e8b7f8bbe 0xb22abc5571415 0x3a40154b8396c6) (w 0xecc1278808970b 0x1d3a5c3c57b0afa 0x15cc2a94b898356 0x185c3484b8b8712))) (q (q (w 0x1dea30bc3270c7e 0x16ea31fc80900e6 0x15c25c6c5a114b2 0x2e3e2c3858b071e) (w 0x13344058451101d 0x233c2e24b9189a2 0x5640ad894e919f 0x2e5619c802a9727)) (q (w 0x147a5cbcb0d067d 0xc9c4054b9989f2 0x13e428d4b9b9026 0x84c106823e973b) (w 0x2e86459850e973f 0x9125d1c41307fd 0xf044264ba5841a 0x127c3b94ba7876a)))) (q (q (q (w 0x118439f4ba9893a 0x28542c54bab90e6 0x2ebe1e088e0975b 0x2eba5d8c0670fdd) (w 0x127c3ab4baf835e 0x159c2c34bb38fea 0x2ede10082a0976b 0x2ee622483b509c9)) (q (w 0x21d25ddc0670e15 0x2ef65d48763095a 0x1c645dfc0671085 0x36606c8a249783) (w 0x21c047839100b9 0x4ac4e581229787 0x2f160fb82449397 0x23a5e3c205048d))) (q (q (w 0x8a45974bc9806e 0x2f3611485589797 0x2a125e7c025120d 0xc642634bd188a6) (w 0x2ef425144c7862e 0x2f4e1148b9e8947 0x1e325eac2c505ed 0x8a45c7455d8aba)) (q (w 0xffa5ecc23f17af 0x8141224bdb8992 0xf541ed831c97bb 0x2f86012824497bf) (w 0x25fa5f1c2110ba5 0x16e65f185b90836 0x138a5f2c31b07c5 0x177c3c24be78766)))))))) (q (q (q (q (q (q (q (w 0x25545f5c79517d3 0x148c2be4bed8efe 0x13f25f8c24f17df 0x195c1cf4bf38b32) (w 0x260427246578856 0x1e442f2878497eb 0x2fe6296858697ef 0x1de45fdc5ed0f09)) (q (w 0x2ffe2f4878c97fb 0x300e2b38c018f0a 0x1632602c5e30f21 0x16c46024c078426) (w 0x1944505878d180b 0x1b5629d86d49813 0x174a605c77f08ce 0x249c3c68c0b180a))) (q (q (w 0x14ec3bf8c0908ce 0x302e2f1878c980b 0x127c3c24c0d924e 0xbbc33b893509c2) (w 0x1dec396874f0362 0xa8c16282c905be 0x303e224853b0ba6 0x302e3c885671815)) (q (w 0x24d427283a91819 0x9242c34c0d8cee 0xb7c3a781ab05e2 0xb7c5c48c0c9823) (w 0x1e442248c0b1822 0x2e2629d8c0f0b62 0x1dea605c43b053d 0x29a25c4cb8905ba)))) (q (q (q (w 0x1e1c534ca0307a6 0x3024602877f1712 0xf7418e4b8997fa 0x232612488c8980b) (w 0x2362604c49d0f09 0x2faa606c36106ae 0x303e1b88af90ad6 0x1de2608c5350a35)) (q (w 0xdd42ac8a290bda 0x1dfc1fd87850cda 0x2d521fdc4f914b2 0x7f40fc827d0016) (w 0x2ce451485310a36 0x304e27c877f0ab2 0x91260ac5df0f29 0x7e460bc51b042e))) (q (q (w 0x167c2da8bea9833 0xcb4607831d07f6 0xfee27c877f0672 0xffa607c2d317f9) (w 0x19b260dc33f000e 0x306a60ec33b07fa 0x169452c8c1d15de 0x1dfc2a68051181e)) (q (w 0x2ae2577c3fb09f2 0xddc0258ab98116 0x2c3410581f90eea 0xfec3c0835506b6) (w 0x303e27c8aef0712 0x1419f8afd1829 0x303c18e878506ee 0x13e43bf8aef0712))))) (q (q (q (q (w 0x2bf46094aef87f6 0x303e27c831b14b2 0x146c10b821d1571 0x16ec2d0827d03fa) (w 0x303c18e838f0ad6 0x8b4024833f0eea 0x1dfc002800b0456 0x156457c83fb0f02)) (q (w 0x2a02609c4f915de 0xcec60e8c0f08f6 0x2bbc57c84f90efe 0x306c2b58a80981f) (w 0x2be260ec4f9063a 0x307e27c831b0102 0x15ec1d883ad0e5d 0x1a8c4b589b90dd6))) (q (q (w 0x4a439684570856 0x167c10d83e9082e 0x17bc2b385b50f1e 0x30742008b25183e) (w 0xcfc2908023004e 0x304c6078783156a 0x163c3c4877d0efe 0xfec3c0831f09f2)) (q (w 0x2bbc57c855b0f26 0xec6124808a875b 0x2ae2607c5e10f29 0x8ac02487750416) (w 0xd5457785590f02 0xeb458683fb06b6 0x115c4b643fb89f2 0x2aa405481290e5a)))) (q (q (q (w 0x2d5413d85a507d2 0x8340fe81f90eee 0x1b042d384f90efe 0x2c343c183fb0cda) (w 0xd5c198833506b6 0x1e4c57783ad0632 0x2ac409d433589f2 0x29c419a8beb09f2)) (q (w 0xeb64dd87bc866b 0xfee40084570e65 0x1d023bac2bb0bad 0x21fa4b6c45108ae) (w 0x26ee4b6874b08a6 0x29c642b84610e79 0x964558c2b705ed 0xc6418d83e49573))) (q (q (w 0x26ec538886295df 0x1cec22988409377 0xa6c05682809827 0x8ac1214281853e) (w 0x307e19a8790983b 0x2e3c2e9841b00f5 0x844122407b8bae 0x2e3a611c2171843)) (q (w 0x7e427d4c258a76 0x1c140d98786984f 0x1a43094917922e 0xecc2724c298d0a) (w 0x24e60d589389857 0x1f4e07180e90fa5 0x120a616c05b05c5 0x13fa617c3170636)))))) (q (q (q (q (q (w 0xc1c55444ff8612 0x10de21b8a6c9553 0x2dba536c0fb16b9 0x7345994917922e) (w 0x25b64b68a7096bb 0x1f4a47bc30511ed 0x164437247d381d6 0x1b9607e8bb68b23)) (q (w 0x2b122a0c3070a81 0x14142b04a71831a 0x131e2a384c68ac3 0x40e0818007020d) (w 0x15442a9805106ed 0x151e0d88b10820f 0x2b160de81cd0205 0x1de305862100ed))) (q (q (w 0x236427c8105067d 0x1c0c1da875e820b 0x153402882329623 0x2dbe0fa82448467) (w 0x9125dbc3270a21 0xc9c4484c3183ce 0x9e41504c3390a6 0x2f8c14f40f581ea)) (q (w 0x30de0d28758986b 0x30e644885231149 0x8ba61dca330d81 0x154c2a88c3d80a2) (w 0x263461e8af8987f 0x31064d0829e987b 0xede38d83b71089 0x215a5cbcb970a3d)))) (q (q (q (w 0x310e43e8867144a 0x172622c0ab02b9 0x3cc14e4c47872e 0x312e27889ae9893) (w 0x13ea626c2771719 0x10845c68c4f83fa 0x82c2104c5184ee 0x315629185c298a7)) (q (w 0x90a62bc2590485 0xc4c1b542f585ea 0x184a1b5c309060a 0x154a62cc1330262) (w 0x9414e4c5b89fa 0x1a1262ec2770842 0x80412248ed91da 0xd7c1ae85d698bf))) (q (q (w 0x318e19783a698c3 0xa7a632c4cb16c5 0x7f45cb4c6783fa 0x31ae16e8bea98d3) (w 0x1dd2636c5dd0f19 0xc9c3c047759506 0x26e193809a9507 0xbda637c3350f19)) (q (w 0x31ce1618c7183a2 0xab422b80d3117d 0xaf40fa829e917f 0x31de267884298eb) (w 0x31e642481eb0fa9 0x31ee2e985fd0b0d 0x2d8a63ec1350ec5 0x16c42e94c7f8376))))) (q (q (q (q (w 0x17ac2f388949903 0x1fec2f187fe9907 0x32045da82dd1906 0x1c32641c2650a76) (w 0x19c3864c859762 0x31f60a58c7c990f 0x1cf2644c2c51905 0x2822645c0df019a)) (q (w 0x127c4a44a0983d6 0x1c02646c67f12a2 0x1d3a647c1a9034a 0x210a0a0c1410296) (w 0x4dc3ab4c9180ca 0x1de406787f09927 0x33c3eb4c958e66 0x1c6a645cc8b0e62))) (q (q (w 0x1de264bc1950332 0x326e3868c9980c6 0x223a64ec0630f09 0x1c6264fc7e503d6) (w 0x18c3c94c9d993a 0x328e1e8858a9943 0x2fc2652c0df0525 0x27ba36ec24f0dba)) (q (w 0x169c50b4ca78452 0x27ec2e1891f0a1e 0x241a50bc8cb0cc6 0x1cc4224ca98402) (w 0x22e645c8aa69957 0x143a5adcb5b1089 0x22e417846c78d8e 0x32b65b588449173)))) (q (q (q (w 0xbba657c24f05e1 0xa7a658c2a9032e 0xe5c2b94cb383f6 0x32de29a8a66996b) (w 0x219a65cc4cf1955 0x19a46524cbb8bda 0x27ae0e089ea997b 0x205a32fc65f0dcd)) (q (w 0x9f24fac9f51152 0x1694169868f0016 0x3306374808c997f 0xc2418383151501) (w 0x331613b85a29987 0x279615489e514c5 0x612663c5ed10a9 0x18c3c14cc9916e))) (q (q (w 0x19e43554ccb8e2e 0x333e2528658999b 0xbb2668c2b50d55 0x19f2466c5c7119a) (w 0x179442a467d8772 0xe761dc839c99a7 0x77611e804303b9 0x1a1266ac6f507fd)) (q (w 0x29f266bc4a9094a 0x12a46674a7d88be 0x247c0f38906999f 0x336e039878299b3) (w 0x5544984cdd9082 0x3386586831c99bf 0x612671c1eb0a1d 0x80c4834ce5818e))))))) (q (q (q (q (q (q (w 0x15fc2fa84e299cf 0x19dc49a86751372 0x33ae618850e99d3 0x1752296c52d0ba5) (w 0x7e46084ced88fa 0x2102677c4f91823 0xdc42aa4cf180ca 0x90a67ac56919e7)) (q (w 0x53c0c44cf78492 0x29641ff40e381c6 0x70c548414f8b4a 0x33ee0fc824499f3) (w 0x33e267ec1e7047d 0x36c3024cf984b2 0x34062988bb499ff 0x1fc2681c5a7138d))) (q (q (w 0x2a4c42d4cc7998e 0x341622484f29527 0x341e45b82cf0309 0x19ba684cc270489) (w 0xa242eb4d0b9a0e 0x3436164856d0a76 0x238249cc49f1271 0x33c43c14d0f8766)) (q (w 0x3202678c4cd0996 0x134c4204d118a6a 0x34562908ca29a27 0x271a68bc0630e2d) (w 0x9a465149c79196 0x33fe06a8cfe9a33 0x346e35f81e10a1d 0x4ea68ec45f09bd)))) (q (q (q (w 0x7c5504d1f89f2 0x7e287851103c2 0x144603780690c21 0x1622550c0b504f9) (w 0x16d46704d218ace 0x322c3c14ce189f2 0x349603387169a47 0x2102676c2c719d9)) (q (w 0x1aa42324d259a4a 0xf5c602430f861e 0x91410184fa88cb 0x301624f88548d53) (w 0x175a693c2171901 0x2aba694c4490a42 0x15ac6704aaf8436 0x14bc1ee858a99c3))) (q (q (w 0x125c2ad80b88a5f 0x11242908a270afa 0x622695c97b1902 0xaf401b812302da) (w 0x34b603987b882db 0x161a697c53d0639 0x1774452407b80f6 0x17744364d31912e)) (q (w 0xbba69ac5df1a67 0xaac3f14d378556 0x19e451382ef04ae 0x289a69cc4e10d76) (w 0xaac3aa4d3b849a 0x22942ef88729a7b 0x21c26a0c4511a7f 0x228a6a1c5df0bb6))))) (q (q (q (q (w 0x228e6a188750bca 0x308c5c74d4584ee 0x34e612182291a72 0x184494c92904e5) (w 0xa545128041028a 0x329406f8aa7054e 0x20143bd880d0f9e 0x1aec33489010f3a)) (q (w 0xb3469c86b112d6 0x34fc270824503ce 0x139403e82f2828b 0x199c0b089350cde) (w 0x1f643c282ab194a 0x122c5b642a7901a 0x199c4bb8923154e 0x1f9c3ca82ab194a))) (q (q (w 0xa9e153849d103a 0xa9c452849d10e5 0x51612281e7028a 0x256a153c0651011) (w 0x62c0a24d398be6 0x177444b4d47836a 0x352645282430452 0x8a46a384511a61)) (q (w 0x792698c2e90486 0xbbc17882a504a6 0x276612689d883cb 0x27626a3c0630eed) (w 0x1e143bd849d1206 0x1e526a3cd4700c6 0x32846a38d4b80c6 0x351c2288ca09a8f)))) (q (q (q (w 0x6d40c58d31005a 0x27c0a64ca185d2 0x17c5538b6d0c5a 0xefc41387850d0a) (w 0x140c20584a9093a 0x171c2e284e109ca 0x22dc4b588cb126a 0xbcc33786730cee)) (q (w 0xb3455b8b7f0556 0x21d202fc24902c6 0x2a9c5b684e10916 0x19dc45b896b126a) (w 0x1e5415582f30cde 0x92402f881d0fce 0x21cc24e8a2680bf 0x92402f881b114a))) (q (q (w 0x62c6508d4100bf 0x25221dfc2e9036a 0x26b412282010bbe 0x26d45f48063005a) (w 0x34c6031802c9943 0x32843ca8d4196de 0x127412e886e9943 0x19226a6c4e1098a)) (q (w 0xbc44a786498416 0x26d46a686bb0cf2 0x25326a6c90d0492 0x26d44868d4d0c92) (w 0x25346988be8929b 0x25340168d4b1942 0x35043c9494d9942 0x19243404ca188a2)))))) (q (q (q (q (w 0x328469889b5121a 0xefc4a684510f26 0xefe0c582e9036a 0x1bb2324c1610c5d) (w 0x25360c581b50946 0x16a44ad85ad04e5 0x6404e80030cb6 0x2a9c65282910082)) (q (w 0x19244a6870501be 0xb3438582ab1516 0x1ca438387110316 0x1c62001c4510e1e) (w 0xefc2d4c7290bbe 0x351c0a2802c877f 0x35241d6405f80be 0x11443c9821300c6))) (q (q (w 0x62c0ec842700be 0x6d4174405f877e 0xc393405f80be 0xed4428400380be) (w 0x17e27084e308a2 0xe1df82bd0005 0x227a0a2c5311945 0x14842bc82490b16)) (q (w 0x232c33785c705e6 0xd4c31c88b70752 0x4dc43a43ad830a 0x1e5415580df075a) (w 0xba21d6c7e70ee6 0x21ca001c0030382 0x311c04543bf9492 0x5322d6c3d10b12)))) (q (w 0x177c32dc60b0c56 0x1d440f48069013a 0x329414881850eb6 0x37c545864915a2) (w 0x7a62288ab70556 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,5111781306086636785856246813827159),(14,1349335297463611990350640413746811213680492578),(15,487303293079916755378264737578398718771210),(22,1425454),(34,1271296301560332348942882221340195510901293090),(47,871584748658219278653379051537),(59,193138595101796551330933850118),(61,76171514199765411928932528),(64,9298226493270062104711),(66,8966176068551893532811),(77,3813882065134531181969828853543102339344777250),(88,454634856505781752285016908601761049657410),(92,1139547611231781084),(93,85837127803393394184757267),(104,1121515618656944322),(108,284755528881373903497283764246),(113,720663362091032723),(118,12618036865563303231567),(122,1094475325906346131),(129,963870386419859607),(130,73450914556265487358607560),(131,1062978719843991756),(140,1396214294534086678),(157,9335174031210683580598),(160,711654509138894875),(162,1085494517682274449),(164,122407096840658888262115334),(167,1094498968627724434),(168,6715331001493094449206),(175,102265185861787),(176,3383607),(182,55314259921631534482899089),(189,14832279698),(229,1121523315976560841),(238,747805852612901954708832616486),(240,194621209395299),(242,1000352269497798011409009999889),(244,247751485599961818526485355357382442745887),(247,70126220951343373106135234),(248,1324114368627269638),(249,1324114369164140550),(274,1621361844068098120),(281,130305752514731),(288,96218677297201),(313,11289920815357093109778),(320,1089973376754573478),(324,1121515617918664857),(332,6899906535768877908119),(339,927847080649809937),(343,1441187618443493401),(378,106114617524385),(391,2434136767347830231678982132613144),(401,8966176081197418266670),(410,1094503917570736158),(414,1035945575865450695),(415,963883583378350214),(416,1035941177416278150),(417,69520909405732027682537606),(418,1035945575865442438),(425,29319698112917294823981078),(434,1121502421899804825),(436,1094498417932353582),(437,138554573152451),(438,1585388571379564624),(439,626472924476854022259514900667),(443,113263389532298),(444,128656552321162),(446,13245271208861257801798),(449,4464634540573453647904),(452,129207784546474),(462,13577366650333038387277),(470,343034868998217070157576088548168297881632),(472,936828446482432049),(475,8265069165717538734161),(479,708176660299664045347721961501),(481,2028478670243140771177216585777168),(483,1085484072456282306),(485,9335137998014409965762),(505,136905574031573),(507,12470512453668838203410),(509,9150422813659485626426),(511,117661972979858),(528,1094477526137757862),(539,14564352151),(550,122408203798455938494070850),(562,1085484072456175761),(563,121510599205058),(564,1950089428668301334),(570,106691061284777037918363670),(572,8670924591577570017474),(573,9335119983615564906690),(586,281390219126316311108330459184358956596295704282497058),(593,138553498763357),(599,2515266406971510306941989988876316),(601,1013431425616593053),(609,138553499295900),(610,12987016787981636993041),(611,22199143316502619494680201824810320239071193145489),(621,1094477526070608022),(635,12282175623),(637,15705358563),(638,16242229475),(639,16242262243),(640,124804368777350),(648,14942159963120948469778),(658,1121523865061171353),(659,9335151509363584729282),(661,2271899778577775247328590166507564),(662,1121530463808970936),(663,1085494517279621265),(665,1445708812606111776),(667,1094503917571088582),(672,8523350641186648252554),(674,65289816507427531120648328),(675,544988887400325145),(683,136905574211810),(686,8633787863964255625246),(687,139104933011672),(688,309519165997517732023196090402),(689,526953045662466066),(690,1085497266327126161),(705,106115221422225),(712,1819518576525467666),(715,842273746773524627),(724,16912613392),(725,136904701575351),(726,72845418376547229586505864),(727,13724936101522781667380),(732,1135044011536875687),(763,136904768684209),(770,14351864145614343323654),(771,873798943695364234),(772,14499438098204019736582),(773,14647012050793696149510),(774,1787984031137497122),(775,2028466291749516060052333485178886),(776,14942159955973048975366),(777,15089733908562725388294),(778,1842027226665943074),(779,279805884750272098667825020966),(780,3023169),(781,1932159145617358880),(782,3547439),(785,4949509608749678336012163389587478),(786,3449113),(787,3514649),(788,3547417),(790,3350811),(791,226503757856800),(792,3416349),(793,3547421),(794,11437373169657520209951),(798,2892087),(799,927847086958313519),(800,247607957051759257103510880262),(801,3186983),(802,14315123807345938333762),(803,3252531),(804,170978420654112),(805,14647165200672710262850),(808,1139547611097555160),(810,1445681871819456550),(811,26599578134329822517215302),(812,14942313105852063088706),(813,1825580289944514897476308764278790),(815,3055923),(816,1400672816600907808),(817,3449143),(820,3547447),(821,3416379),(822,711649014735487006),(828,3547457),(829,1089951383434608754),(830,18943791114693778954520362599643152450),(831,702641815480746012),(832,1116972981198831736),(833,34156139369260888915304480),(834,15052993570294320398402),(835,240188176272918695816242397215),(836,136905506873557),(837,3187019),(838,7969822190145161576593),(839,98417969029258),(841,3481935),(842,1139543212648169577),(845,3187027),(847,76473561182725834091962572),(848,13577312604388730871887),(850,1085489020191482032),(852,1053967119656812719),(853,1441205211435040793),(854,827043686533867342118183862342),(855,1053922586415644778),(859,1585381974309797920),(860,657604719695413264),(862,29319845686869884500394006),(864,1099011914909532372),(865,76473450479742294186164418),(866,1139544312227045589),(867,1400676665629884454),(873,936828446482432033),(874,136905372598457),(875,3579060201952221806617),(877,1094503917571203273),(878,299615645646426766220542205984),(879,132504104665248),(880,12618009843415447429145),(882,968374537145409671),(884,936846040010727564),(886,3579082729848245256224),(887,299616552525258930575983132742),(890,14161469587),(891,8633918497494601515146),(893,3416445),(894,238048629882912),(895,132506721845329),(919,511805285337479959051515661745160391819330),(937,12987052816778589241376),(954,76171514204269011489194167),(971,977398780709626007),(983,1040455772629557383),(986,34156139337730741036646417),(991,1044962122311344343),(992,76473708761182573084483798),(993,554655475059841308543908249744),(996,1044962121035997319),(1001,716156463526002742),(1051,4169450593402942259232),(1105,2064626),(1107,13429788191944845393964),(1108,864786795631353905),(1109,12322934001327489499206),(1110,1661881594988331040),(1111,1932097572362125344),(1112,1035914785378320431),(1113,3383655),(1114,2941249),(1115,3383583),(1116,26296534901072136723750938),(1117,1445673074652561430),(1118,9150621011627119288416),(1119,4464580488031405129753),(1120,157784281055264),(1121,9150666047626010296409),(1122,10551947470165694996502),(1123,708176662734954054389416337430),(1124,1950155949793017888),(1125,3449209),(1126,4464580488581832179760),(1127,36574286124867380446691360),(1128,36574286156377732283760672),(1129,3088753),(1130,299616552525258935523852427281),(1131,9150593986187708997784),(1132,1094503917638443206),(1133,3383599),(1134,29319661219450040407744537),(1135,1008927826257715356),(1136,299615645461932312132019552281),(1137,36574286124865180886564896),(1138,12986944725439260139551),(1139,13872496542763753201752),(1140,1589788262728417302),(1141,15839617219),(1142,18777373889419200718953653516160606242),(1143,3088743),(1144,36574286196931022469922886),(1145,9335151511563212128460),(1146,3481959),(1147,121510599155912),(1148,12282380438),(1149,119311240405195),(1150,127006881923177),(1151,954878033860771985),(1152,3547423),(1153,1445708812874612768),(1154,1085494518957662409),(1155,129205167055014),(1156,11142297321521979711530),(1157,1540347081171599447),(1158,828762948495417479),(1159,11806425149669892284448),(1160,1080949679992873053),(1161,1117015867454570701),(1162,1523819),(1163,1008911880251637793),(1164,106393368057717874364260432),(1165,8965991420966902775942),(1166,932354531118497878),(1167,11437526296992653131814),(1168,3023207),(1169,3514711),(1170,72846340956976084891861126),(1171,1139543212648366288),(1172,2312358120432819174024336059219974),(1173,1121523864993988761),(1174,1139547611231568050),(1175,86319984803898),(1176,963850593868234838),(1177,6752228991040782237832),(1178,3514721),(1179,2892097),(1180,3579078221850571309085),(1181,3514703),(1182,11437526291494759243798),(1183,36574286156395326617550880),(1184,138550948094010),(1185,16912957498),(1186,1008909131405295712),(1187,1008892636516057146),(1188,80273610948698),(1189,707150362641645626),(1191,864771402066083904),(1192,1008886590141939808),(1193,837749804301860922),(1194,1139534415615557826),(1195,15100231758),(1196,36574286156372784414244886),(1197,4464634531777360625696),(1198,2629943),(1199,19647073926779507122053142),(1200,2810167),(1201,1292563883072208918),(1202,3449175),(1203,26599578134303431016529942),(1204,26599578080260235488083990),(1205,3383639),(1206,1008923974476701785),(1207,1292563883072307222),(1208,9150548936445525671993),(1209,9150593984536427307062),(1210,2892119),(1211,3514655),(1212,9150593972441799458873),(1213,1139547611231617208),(1214,111230030706449573086756912),(1215,136903694680231),(1216,194068164771872),(1217,842260551895662682),(1218,1058448728581857446),(1219,1062978718233223343),(1220,1139547611231699122),(1221,1855549574715473976),(1222,1094504467595583658),(1223,127005875372207),(1224,3383631),(1225,29319698112943136233275424),(1226,1139543210634641553),(1227,1139547611231748312),(1228,86441553801713007995387935),(1229,132506654916783),(1230,1035947225669755014),(1231,1917114),(1232,1612380482799722594),(1233,15503745190),(1234,13208413754460270542886),(1235,73450951463264434129584322),(1236,927821796849270862),(1237,1008892084880662555),(1238,102816149790859),(1239,132505111232679),(1240,12953444518),(1241,12953510063),(1242,842274297670213779),(1243,132505715417264),(1244,3481969),(1245,1117015867252736089),(1246,138554573168849),(1247,1080987070167130256),(1248,6494024117452704669832),(1249,1035927975893524519),(1250,2028448957264014187361744988487686),(1251,1896143544348737592),(1252,13872496542762679066649),(1253,55616491363022193669849224),(1254,226503757791264),(1255,1116976274834137143),(1256,1540340479873966102),(1257,13872496542762075086873),(1258,13208332681418425950255),(1259,11745411217),(1260,96718529974000387191210001),(1261,1139543212648317098),(1262,136904768684185),(1263,129205167063215),(1264,1139544862318485724),(1265,7084261359569871495198),(1266,279794095952431733781381193750),(1267,2398328961401299927062),(1268,139102985822317),(1269,67705786457160228838694943),(1270,1008893187614048303),(1271,1433770),(1272,8560226104488653357120),(1273,1080959577744744497),(1274,8855301942176215605295),(1275,10588976081698453446681),(1276,9150449786876590481433),(1277,3449191),(1278,136904701575321),(1279,927847080649941009),(1280,16175169744),(1281,1121520016837673154),(1282,127008760471591),(1283,13872496542762007986201),(1284,31435871654542306642878486),(1285,16712106200),(1286,136903694680241),(1287,1589832797848731696),(1288,16645005533),(1289,995412079573213371),(1290,1085491219483205826),(1291,8539496118570289373311757392994342),(1292,1094477526070509718),(1293,1094477526070542490),(1294,139104060383445),(1295,34155991763778151360233489),(1296,8486186851289478258712),(1297,954875284208885897),(1298,12618090910408166268950),(1299,3579082729848245190688),(1300,73450914385104509913620614),(1301,1896081970556502072),(1302,1950089428668399638),(1303,4464634531777360429081),(1304,133603213631638),(1305,133605831188693),(1306,12986944727638752886809),(1307,136905573982409),(1308,819750799357165599),(1309,16107044923),(1310,16107044971),(1311,12618090910408166268998),(1312,1292586425544015904),(1313,29319845722898681519357974),(1314,10551929440923711389721),(1315,1094498968359362743),(1316,86441553801710807428620317),(1317,1099011915513651410),(1318,11437373169657520111641),(1319,29319698144468883111936022),(1320,1013429226861772953),(1321,132502963167313),(1322,26599578080272879938953242),(1323,10551803340134145040406),(1324,133605831123122),(1325,5756068777307792465944),(1326,3023201),(1327,1099011914909311159),(1328,13208413754460270772294),(1329,96718234826095207838384153),(1330,1022417731398590602),(1331,136904768684225),(1332,76473745654665222677012674),(1333,100617193570454),(1334,824246153117778006),(1335,15503999174),(1336,10551947485558790660121),(1337,101167352135815),(1338,1121530462130938039),(1339,132506655146167),(1340,1085481870144184456),(1341,116560246309013),(1342,12987052816778052313120),(1343,138554908754137),(1344,9298276039463033012434),(1345,7600770183740147687454),(1346,29319845722928921377816598),(1347,1544765462205054998),(1348,26599578080273431238426646),(1349,157784281120800),(1350,2398328948755641090070),(1351,12987052816778924392473),(1352,106114684551321),(1353,73753441172575774621614166),(1354,238048629948448),(1355,194068164837408),(1356,34156139369260889183813712),(1357,1950088878576943126),(1358,136904768684215),(1359,13577312604388260962352),(1360,116010960470195),(1361,7626800096939443895885715120914528),(1362,106115154460838),(1363,10551929453568162258970),(1364,116009685147786),(1365,136904701657304),(1366,2515308503280075497729613917339700),(1367,127008761127095),(1368,106115154444448),(1369,175933739245600),(1370,70126220951341723301773506),(1371,12214837302),(1372,106115154436256),(1373,1445722007819452472),(1374,299615645461891771489036132384),(1375,596758433233301074223644999712),(1376,134156727500883),(1377,6899901992032109551670),(1378,7896075758342134489233),(1379,1094475876803010707),(1380,128655075008566),(1381,1062978718233125003),(1382,26599578134303431016529945),(1383,1058448728715903115),(1384,37782510927659966457446429),(1385,454634856302932895936409607748017654521874),(1386,9150404751430072582169),(1387,1058448728716075162),(1388,188570606698528),(1389,10551929440373620023313),(1390,4169432579004432777248),(1391,34155991687204313848217632),(1392,3579082729848245190685),(1393,37782510941179012280877088),(1394,873790147065430154),(1395,1085497268340801741),(1396,1094503917571096746),(1397,1932097572630626384),(1398,1139532215182966941),(1399,1080981022584717456),(1400,8966203116541158547657),(1401,132506990485703),(1402,132506990485680),(1403,76171477315286115515269330),(1404,1094504467595583690),(1405,931043344219167655751412547668),(1406,1139544311555875029),(1407,136129065361747254362354914641225510436870),(1408,100617260572822),(1409,846853145309220565352855535686),(1410,1094503917638443079),(1411,8670811987841177272366),(1412,7674768884197953249416),(1413,927841582420713503),(1414,127008761258150),(1415,26296534905579585849786399),(1416,7600761199081552486428),(1417,3579078226248617820189),(1418,122105197422654854925770786),(1419,132506990543049),(1420,1441187618107940893),(1421,819734302320672799),(1422,8892389116999019921583),(1423,133605831155925),(1424,127558852591791),(1425,132502896590993),(1426,1094503917571219669),(1427,37222278560231238344995998789048336520),(1428,119311374639250),(1429,132502896558225),(1430,127558852821167),(1431,1058470171071824010),(1432,1445712661903589414),(1433,106113610752145),(1434,12483739702),(1435,36573843430029008950460454),(1436,76171292834334579537576138),(1437,601709892007970333899510874306),(1438,869295894964723857),(1439,127005405601962),(1440,5829873742162616893457),(1441,1661885444017373222),(1442,571996609764109550677930729494),(1443,873796744135131270),(1444,8966135548799832473746),(1445,7711671317415843995695),(1446,684600475714592801),(1447,1441187618107924497),(1448,67707557569739948162424879),(1449,127008761372873),(1450,8670987639222433071242),(1451,279794095952418218034696757270),(1452,1950152650117210150),(1453,1008919575893114927),(1454,12953264273),(1455,716156463526002778),(1456,927820693310398495),(1457,113260302041135),(1458,62871743471239490652143663),(1459,16913121358),(1460,16913399920),(1461,1008893184392683567),(1462,12617969311018801094687),(1463,12282364079),(1464,16913268832),(1465,138552290271310),(1466,138550679658550),(1467,16912924726),(1468,16913317990),(1469,12987070831177165439005),(1470,136905574121649),(1471,12885925952),(1472,16913006656),(1473,113261375897744),(1474,7305658338148569120903),(1475,911186135677808726171221499951),(1476,1139547611096924190),(1477,1135039063265132714),(1478,1135043461848514738),(1479,1135039612953886896),(1480,864778547750445120),(1481,7084391984856363483200),(1482,8523328098446211088519),(1483,8523413693231168536710),(1484,1094503917571063974),(1485,8486466149785069477952),(1486,1094503917638443174),(1487,12416573610),(1488,1860043827621675046),(1489,121510397894802),(1490,12416581807),(1491,1080977166776803345),(1492,1134992874514653275),(1493,1116976276981891161),(1494,8892375602350840627376),(1495,36574175471427282584936465),(1496,927843781712404497),(1497,8264979100320718872634),(1498,1139543212648366256),(1499,13208337187767973437478),(1500,12987485162342279544849),(1501,819734302320672815),(1502,138548934877277),(1503,113255737843729),(1504,113259362074671),(1505,6493974575657780330632),(1506,11812593799),(1507,127005338452103),(1508,936845490254979217),(1509,8670987641421523443850),(1510,1058470170803527855),(1511,1058448728514551943),(1512,29319845718421472788291606),(1513,129205167136943),(1514,136902151110816),(1515,76171219011303095710113963),(1516,76171219011303095710113958),(1517,123709286932626),(1518,127005405601927),(1519,1013426478418247825),(1520,96768768532615),(1521,136905573728423),(1522,8265100726655300206736),(1523,12987016787981905813536),(1524,10604224542),(1525,16912728094),(1526,1013431425616298014),(1527,13577348635934797389872),(1528,111225640025577860217970735),(1529,134705611301043),(1530,3579064711051689197600),(1531,16241639454),(1532,1121528814205984944),(1533,10603683870),(1534,12483543070),(1535,128653464395806),(1536,15704768542),(1537,1139543212781977630),(1538,963823652813062173),(1539,1085497268139327673),(1540,711637467111596062),(1541,977399328988913830),(1542,1094503917571219657),(1543,138549068783646),(1544,136904701657263),(1545,7896134288640320413774),(1546,138549069045790),(1547,127008761045158),(1548,15503999151),(1549,7896161342680993431751),(1550,129204428857483),(1551,1058472916629209118),(1552,15637807279),(1553,1908911),(1554,1135044011470176432),(1555,128658095595687),(1556,16617053857906804222925970538349346822),(1557,12987016787981637378080),(1558,923343489210654861),(1559,1008925627905581208),(1560,11812593703),(1561,9298194954321929101383),(1562,1121530459983372438),(1563,7084252339176946802713),(1564,9298276032309361516649),(1565,1099011914909589718),(1566,8966180598543021457582),(1567,1062978719843827886),(1568,108205650081569638412247138),(1569,103372086810106440578695190),(1570,711654513434615946),(1572,968375087236792473),(1573,1085491217066942625),(1574,9298276039463032807607),(1575,128658095661223),(1576,76171477315285562806436023),(1577,1094477526137757873),(1578,13872496542763753201720),(1579,12953444522),(1580,123615100178952994481725446),(1581,1090000867968204970),(1582,1094477526137757831),(1583,100617126535303),(1584,136903225057464),(1585,936862535504175239),(1586,123705662505007),(1587,127005942538390),(1588,8523413693231168675974),(1589,106115422732318),(1590,128653464674334),(1591,1094501713648107550),(1592,1013416031379914905),(1593,123708011577497),(1594,100617059246230),(1595,14429143118),(1596,8486430115490425069607),(1597,9335174030110970282160),(1598,85765866643483),(1599,7600927841617372643375),(1600,1139547611231748280),(1601,1139547611097211064),(1602,927843787483856943),(1603,837748700830187567),(1604,139104932995265),(1605,963870386016215063),(1606,8264843986837359870045),(1607,684626314707345437),(1608,113255737712657),(1609,6862891406993494630427),(1610,7896044219949998620695),(1611,1008885483583037465),(1612,837756396002205713),(1613,837756401773658159),(1614,86871083008047),(1615,9150620988537844391975),(1618,11437373169657520111647),(1619,15772115119),(1620,1058448729051619463),(1621,1008919572671488031),(1622,1008919576832639023),(1623,1441214007527989280),(1624,1441187618577702937),(1625,101167351906439),(1626,138554573168781),(1627,136904701575361),(1628,1008924520473813023),(1629,15033172027),(1630,15975272211790069809183),(1631,8966135548799563972779),(1632,114359947894924),(1633,138555110088899),(1634,1099011913835569335),(1635,14362820694),(1636,1860004240370647062),(1637,963857191340261423),(1638,1950111969327906841),(1639,122408351372412926619615298),(1640,1441218407722131481),(1641,14362239062),(1642,117661972979895),(1643,123315045737123898500644930),(1644,767593855648708609928449155122),(1645,963857187447889967),(1646,963883580558852143),(1647,64684431138816591129526358),(1648,626471715551038917278556504230),(1649,13208337187768711438383),(1650,1288112508703596570),(1651,1058472918575931567),(1652,97020909219052508233990176),(1653,13208661486524703760482),(1654,1121530462734917785),(1655,1121529913650503855),(1656,123709420126225),(1657,1062978718568915114),(1658,1085496716705767594),(1659,11745443889),(1660,106114617417881),(1661,15503589551),(1662,96768768688167),(1663,117570471175457090184601610),(1664,1139543212648358064),(1665,1693488165703065656),(1666,1013430876397371481),(1667,15237276345301798739990),(1668,128658095603887),(1669,11843075435739241242646),(1670,9335174030111305908377),(1671,299615645461932311582263738393),(1672,1139547611231740088),(1673,117658415185998),(1674,1085481321462112361),(1675,963849490866233375),(1676,1085495067438227601),(1677,122114716163302961300955174),(1678,12987052816778924785737),(1679,9335174031210683621558),(1680,1139543212648169648),(1681,7896026205551489368087),(1682,963883579619328047),(1683,1139547611231355057),(1684,136901546549337),(1685,61149619872303442622764128263282753568),(1686,963865983540912159),(1687,1085495617529675970),(1688,11677196305),(1689,15704498266),(1690,1917053),(1691,1441218405574565920),(1692,37783396393906147640672288),(1693,29319845722916824535007249),(1694,6715317470896962609180),(1695,16913465464),(1697,1982589),(1698,138551015956659)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084754,get4 s2084754 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084754 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ddc3a782ab15a1 0x214a0f4c45103d2 0x7a41d6470780e6 0x33120f4c2cd08a2) (w 0x2acc04543ad87d2 0x22dc1d480470cde 0x3bc0c286bd0d02 0x1e4c0c580c7022e)) (q (w 0x21124a6c12f0372 0xc5b84ad180ca 0x311e29d87e28007 0xfdc0a6862d0d39) (w 0xbfc218462d813e 0x76c14a4ca185f6 0x196a6a0c1df1947 0x8a40164d47813a))) (q (q (w 0x1c2c3f08d3b1a93 0x182c1398ca29a77 0x6c0a6862b0c8e 0x32842178041013e) (w 0x37c1528aa716da 0x19a44b582ef1a76 0x138435d86b10cf2 0x33a4178414d859a)) (q (w 0x8ec122802c8c57 0x24a211dc24903ce 0xb2323c1df013a 0xf140318ca39846) (w 0xe6c1c0864b0d32 0x17e427185050ac2 0x19c433b86fb126a 0xa540ed823b05e2)))) (q (q (q (w 0x10416682a50c8e 0x76c6a3439b8036 0x6c1cd8ca50522 0x5844b58ca10862) (w 0xb34020862d01be 0x156c2c487228037 0x9241d4807d0aee 0x1be417884e30bf2)) (q (w 0x2a9c00d866f0d62 0x17542eb85a7156e 0x534224844f0896 0x6e2ed85df0bba) (w 0x5363f082291471 0xbc4272807d0e31 0x1a9c4b586790d62 0x18c38c407d96da))) (q (q (w 0x11242eb8ca303b7 0x2a9c020862d00fa 0x177c166801b094a 0x6e2ee814d0bb6) (w 0x1c74114824d0059 0x3524390407d9106 0x40f28b150737 0x333c322869b07ee)) (q (w 0x139425484a50692 0x32842708b6d085e 0x1f417782a501be 0xe04295400185e2) (w 0x17e427182350aee 0x92c129839a878b 0x94c6a0861484a7 0x17542d383c519ae))))) (q (q (q (q (w 0x4224844f0896 0xbc417782a500fa 0x259433786b11942 0x18e445b86fb0cc6) (w 0x53406f801b0c6e 0xb642ee85df0bb6 0x14ec2c5400182c6 0xa5411d82f080fb)) (q (w 0x18e445b86630cde 0x27bc016414d81be 0x9ac0a6801b03b6 0x76c016401b8bbe) (w 0x1f640b1801a829b 0xe9a000c5df0002 0xbc4337896b13a2 0x7040c580008037))) (q (q (w 0x6d45f481690006 0x37c4b78aa68003 0xc164800084a7 0xe6e2248a268003) (w 0x19621e2c48912cd 0x13941f583490776 0x1ac45b6842f03ca 0x18e445b89650cde)) (q (w 0x122c27043bb81be 0x19dc4b5893516da 0x1840a481e50cde 0x2b72030c3bb154e) (w 0x14ec44f82570782 0x18422485d70a42 0x222441e818b10ea 0x1e540e087290f56)))) (q (q (q (w 0xc00087e7036a 0x18603288528003 0x600182c90001 0x174c08d8211053d) (w 0x76a0a4c2c10baa 0x85c11f802d0bbe 0x29fc2eb82d30422 0xb040e082770292)) (q (w 0xa6c08d897e83cb 0xb040f283bb853a 0x6d45f480010006 0x85c11f8d3083cb) (w 0x29fc2eb82d30422 0x1ca416082770292 0xeec0da87950382 0xc00082c103ca))) (q (q (w 0xe039802c8003 0x1ea0a4c32713a9 0x141613381e58a76 0x2a9a000c00105d1) (w 0xa242ea452b9516 0x2ea425687628ac3 0x113c1d78a4e895b 0x45c043218642)) (q (w 0x15de56887868003 0x2c8a000c00116e1 0xb4c4f745f98452 0x11445208a488c97) (w 0x1be644e876d0d33 0x1bee52480630e05 0x17c27084510e4d 0x1dc4588875280bf)))))) (q (q (q (q (q (w 0x18603087288e3b 0x30920f2c26503c9 0x1a6443a475393be 0x1a6645287730fce) (w 0x2e9c38a83b30e45 0x53411482f492df 0x5362ee85df10da 0x99403e42f5839a)) (q (w 0x1af41d483c1113e 0x1ca443a80df026e 0x128c17a87730fce 0x2fac0c581c3039a) (w 0x53434c42f58376 0xbd45f5818b0946 0x5360dd81cd0386 0x149217ac0011a8a))) (q (q (w 0xa7414d811b0422 0x40a682b905ea 0x440428c5085eb 0x4bc47445259986) (w 0x21b4228808509c2 0x17742ef88731292 0xa7406384a31146 0x4dc52146999a8a)) (q (w 0x229443a845111d3 0x3bc25186990ee6 0xbd46a2829d018e 0xae44da81c30316) (w 0x6ec6358001029a 0x1472000cb710002 0x18f4148414d8a6a 0x18f6039884e85eb)))) (q (q (q (w 0x2efa34cc07310a1 0x2dfc1268a27093a 0x34c4f349d1805a 0xd842414a438552) (w 0x29fe2ea85d30832 0x34d444c85e910e9 0x14fc1b5831c956f 0x14b44354ad18a76)) (q (w 0x99c2c5452d90de 0x2c461e8853b15bb 0x1dda591c0730e59 0x2b543984b0b9616) (w 0x27e439a4ad5939e 0x34c39649cf939e 0x1d324fcc4271916 0x2e9e39f8b7f8bbe))) (q (q (w 0x1c3a5d4c09f0cb5 0x19c39249ff93fe 0x2fa60398794977f 0x96c5b74c2590a6) (w 0x7d453582449947 0x21b42f1887099d3 0x29ec05681289a77 0x282c4bd85b704fe)) (q (w 0x1c3a13fc0370592 0x9fc0ec4d4180c6 0x112400084d305be 0x35262d886c09a8f) (w 0x2a9c6a5cc590d09 0x19bc5fa88b7077a 0xbc425384ab00de 0x2c44437824f144e))))) (q (q (q (q (w 0x21a43d188270ec6 0x33ca6a6c02d0fb2 0x13ec1448cf38ad6 0x320436085350612) (w 0x353e23b84cf0b62 0x17946a8c24f1135 0x17943b74d53944e 0x353c6a9849f1aab)) (q (w 0xb4c13f81211622 0x62c16f81d91a9a 0x134c0168d470002 0x354e2f287909a9f) (w 0x355e5c4824f0f1d 0x35663a7849f144e 0x62c6a7878505be 0x351c00084d3005a))) (q (q (w 0x35060e08d409a9f 0x2906524849f1481 0x1f3c4068d410eb2 0x353c6a0c18b0ef6) (w 0x351e269802d1a8e 0x9fc2248d111885 0x259414a81eb10ee 0x94c31c82a30cc6)) (q (w 0x7643b289ab1492 0x219c3ed80df13d6 0x62c1358d470f0e 0x4269802d099e) (w 0xdc16481289887 0x17542fe85889a8f 0x93c5a582a310de 0x353e17882ef0492)))) (q (q (q (w 0x12ac43783b909c5 0x1bc30986851622 0x24d455381330262 0x353c3378677116e) (w 0x21a43d188270ec6 0x17a444a4d5b8fb2 0x13f42a988958bca 0xb5c50589fd0bfa)) (q (w 0x154418284789abb 0x42406181289abf 0x357c11880050016 0x16dc2fe84fd0a7e) (w 0xb2450589fd0bae 0x157c6ae82d9006e 0xb426984cf1ab6 0x356e225844f0892))) (q (q (w 0x356c3c2855f1aa5 0x20626adc44909a6 0x20342af8d5d8bca 0x21ea6b0c4491ab6) (w 0x19bc178824f1622 0x1f6c3b28a49116e 0x358e3c3880f10ce 0x3586269802d1ac2)) (q (w 0xfb425583491a95 0x10bc27084e500de 0x25ac49a8aa716da 0x37c3378677116e) (w 0x209c3b18d4f10e2 0x352e3ec88690f46 0x13f429f8d5f1129 0x27f42eb85b70bfa))))))) (q (q (q (q (q (q (w 0xb46a582c91416 0x93c5134d4b8abe 0x359624f878f1a9f 0x352c6accd590f09) (w 0x134c016818b1a82 0x359e2f2887c9a97 0x157c6a58d6990ce 0x310c16f81d91ac2)) (q (w 0x352e000818b09a6 0x19bc5128d5105e1 0x2a9c31c88b712ca 0xdc41a14a2581be) (w 0xa2427d80070792 0x168c18485351652 0x133c2d889891902 0x93c3f1434388fe))) (q (q (w 0x127c09b8a27144a 0x353458883431aaa 0x62c6a08d59005a 0x358c09084d3005a) (w 0x7646b0802d1a96 0x462182df09a6 0xb7c00043438316 0x310e44a8d3a944b)) (q (w 0x17f42d584fd0aa6 0x11242ea827705a6 0x316c69d4d418582 0x175416985fd0b56) (w 0x357a62dc2770582 0x13f45f18d3b0bfa 0x11fc23b829f18ce 0x9dc1608c5b0236)))) (q (q (q (w 0x19ec64680d89a77 0x357c2b5831d001a 0x14fc44a84fd018e 0x26d427b85ab1a8e) (w 0x16dc53d85d704ee 0x19ea06cc2c10baa 0xa240068c8d8bca 0x13f444a8d5f0ad6)) (q (w 0x9dc4da8c6703f6 0xa7c06c847708fe 0x62c06c811b0582 0x350469d8d670002) (w 0x134c51281d90002 0xb041dd834304ee 0x70468b40d98686 0x177c432411b805a))) (q (q (w 0x133c69dc8550687 0xdc416985549a8f 0x21744bd82890ad6 0x20942f285e910c2) (w 0x15f21b8c4cf10aa 0x17a442e4d4b8c32 0xdc4090827e9aa3 0x9dc2f2886086e3)) (q (w 0x46c0ec8d4706e2 0x364269878310aa 0x36469d411b899e 0x2e843584371899e) (w 0x148442d84e103d6 0x320468f84f50892 0x218442e898912f6 0x1f5c01685e50bd2))))) (q (q (q (q (w 0xb242678855093e 0x215c0c582df0ec2 0xb041dd4d47899e 0x36408d83711a8e) (w 0x46e1558b0e81b3 0x1e1443987d9101a 0x123c33043718316 0x114415582530522)) (q (w 0x28a457443bb81be 0x13e428f83a50672 0x198c14a81e7193e 0x225c3b883bf0c72) (w 0x17a41dd88a11076 0x198613580df0bca 0xf44587c2671a41 0x17a43f08caf0fc6))) (q (q (w 0x127c27086bb0cf2 0x133c33089730eaa 0x327e2288a408cc3 0x351e40d87590f9e) (w 0x34543c746618cc2 0xbcc48785c70492 0x1aec35986791196 0x1144155849f09c2)) (q (w 0x1dec3bb87930e9e 0xdc451281d90cc2 0x364269802d0316 0x225a1b8c26b0002) (w 0x6a330c89d0ace 0x13f40418c67018e 0x21bc2ac8053049e 0x178c436856706ea)))) (q (q (q (w 0xb4c15e84f71292 0x21c413a818b05aa 0xb413b887308a2 0x28961ba85548107) (w 0x13dc4a485e310da 0x9d4438808305a6 0x1794450408384ee 0x24046728c669143)) (q (w 0x13842ac86bb09fa 0x127c09b822d06ea 0x1794672c76f0cf6 0x114413a82bd09ee) (w 0x22546acc2771142 0x9dc000818b0106 0x22566ae880c8107 0x9dc16f81d90106))) (q (q (w 0x134c06c800106e2 0x134c1b8827717ee 0x21bc22887b48107 0xdc62ad88730e32) (w 0x1be23dac3d1157d 0x1e3c3b687e3093e 0x357e14386468df3 0x22dc4658aa70b8a)) (q (w 0x243c337867300d2 0x8ec1794d638556 0xc7c47e4d6b8cf2 0x1a9c379842f0b8e) (w 0x79c0f5886b1ad6 0x11441558649194a 0x21cc3ec880d01be 0x2c3c37c48fd8f0a)))))) (q (q (q (q (q (w 0x19bc1d48897195e 0x4dc45b86bd0bd2 0x1dc406f83bf093e 0xb426987e50f26) (w 0x25ac6508d62877f 0x243c33783bb00de 0xeee06f82ab08a2 0xeec3b585670df1)) (q (w 0x114452085e50bd2 0x159c65787e29ac7 0x17a435d87e10cf2 0x358c3aa849f09c2) (w 0xeec3b64d6388a2 0xaac52087b50bca 0x2acc69043bb88a2 0x19e465786f907a2))) (q (q (w 0x13842f486bb0fc2 0x358c1dd8755093e 0x1be21ddc45109a6 0x243c2e382491a2a) (w 0x1acc33c88cb05e6 0xaac24f84e10d76 0x11441dd87770e9e 0xb426982cd077e)) (q (w 0xeec6a3877a8777 0x62c16f81d911fa 0x406c84d3005a 0x6c1d48bf4877f) (w 0x31c4a483750037 0xaf44da829d14e6 0x62c2b3886f049e 0x53a37cc451005a)))) (q (q (q (w 0x133c4da829b189e 0x21b42f18871057a 0x1be600086f90bc7 0x25223dac22d1449) (w 0x1ed415e89b514e6 0x21cc40686f90bc6 0x178e1df808301b2 0x1bd414e894d05b1)) (q (w 0x168466282bd0a96 0x17a444b46f98bfa 0x1dc424f88a10df2 0x13dc4da86808df3) (w 0x17a444b87b5057a 0x127c47446818df2 0x1f862f4876a8df3 0x2ffc450c4510df2))) (q (q (w 0xdd4127801a91d3 0x159c37c867f0eda 0x25346b2874e929b 0x3bc07288e90ace) (w 0xb42698b01018e 0x39433f48e988a2 0x2c0233fcb0101de 0x2286450894d818e)) (q (w 0x19fc4a6c94d0df1 0x19fe22888a10f6a 0x3bc450c0e50021 0x1e34512c7b51602) (w 0x23a433f877f0bd2 0x19fe269818b0d02 0x206c3ac84511299 0xb7c0ec867f0ef6))))) (q (q (q (q (w 0x62c04183bf0bc6 0x20e00080d909a6 0x34841dfc5e910f1 0xbcc43d824916a2) (w 0x292445b866f121e 0x18c38d81c10eca 0x203c0c587db12f2 0x19fe4f5802c8bc7)) (q (w 0x1a0643382771acd 0x159c178824f10f5 0x22dc2f4866f10f2 0xb458080c7030a) (w 0x17a4512887891d3 0x19fc4d5868111d2 0x1e1c40788670bc6 0x62c0008083105a))) (q (q (w 0x20e06c84d3005a 0x26e448f8a050af9 0x19bc33a84f902c2 0x93c36e890f10b6) (w 0x178e2ad856710be 0x116422f83b91389 0x1384271806901aa 0x19dc45b8935030a)) (q (w 0x4dc24f890f0cde 0x217c13385ac8cff 0x1ed448d80130cfe 0x208c13580370bc6) (w 0x215441287a110b2 0x133c3b084d30f06 0x17f436e8a928027 0x133c2ad856710be)))) (q (q (q (w 0x19bc06d8cc88bc7 0x19fe09b890f0cfe 0x217c340c3d11401 0x217400985e30cfe) (w 0x1d842f288610bd2 0x1f5c4b88ccb0382 0x1e8442c88230316 0x1e0c1a188631016)) (q (w 0x364041885710aa 0x4e26784d3005a 0x134c01680831995 0x1541d840d9899e) (w 0x18c4337816705e2 0x1af431b88b70752 0x62c0638117030a 0x7043b08137093e))) (q (q (w 0x133c269878310aa 0x179443082771602 0x202c42a801301b2 0x4e267808310ae) (w 0x161a041cd1109f5 0x2fd206cc53b04ce 0x135208bc24f0766 0xa221d8c4270026)) (q (w 0x21ba2f1c3090ad6 0x213a474c89b0bca 0x27ae421894d8bca 0x2efa502c0670e31) (w 0x179444d4a258bca 0x27ac5128a049527 0x17a44254a05805a 0xa245054a259086)))))))) (q (q (q (q (q (q (q (w 0x4ec2aa8309070e 0x2052559c0b90b62 0x33264068bbf8bd2 0x26e4178857f102d) (w 0x139435d86b50cf2 0x174c29d896f13ea 0x17f450582c90892 0x25f2665c02d0ab6)) (q (w 0x26e44b789f505e2 0x1ad4290853b0cf2 0x48427085d30d76 0x2e42af84970892) (w 0x486016818b0b62 0x28124bec3a91a41 0x4c0c58ccb0242 0x2d6c1d881b90002))) (q (q (w 0xb400983b10372 0xec668680d88243 0x17e02f849f0e39 0x11441da853313b1) (w 0x1c7643987d90e32 0x281639382ab0e15 0x1c5402f893713b1 0x332e3ea88511086)) (q (w 0xbc4177824d1409 0x1c7402f86bb0cf2 0xb44ff802d1996 0x13540da81b916b6) (w 0xb421380130316 0x1cc3c74d0d8242 0x99c52984e49a23 0x232c49a85c714a7)))) (q (q (q (w 0xaac17786730cee 0x93c54f4d1588a2 0x160469484e4953f 0x19d433b89b9126a) (w 0x34a612783b305e2 0x32ce16080ef1965 0x1aec33c82f113fd 0xbc449b805e93ff)) (q (w 0x159c01689f506e2 0x154c63384fc86e3 0x9dc1698c4306e2 0x9dc44a4371853a) (w 0xaf45ad829d06e2 0x13540da81870372 0x421380130316 0x4860908d0d005a))) (q (q (w 0xdc633680731351 0x2f9a36ec6dd1091 0x2f9a4d4ca9f14ba 0x31da507c3b3141e) (w 0x6d45b14a5d96e6 0x351e2118a7a9a1b 0x1e5266dc1b919b5 0x1cc5f54c099812)) (q (w 0x1db409b886e9ac7 0x2f9c49b890e9acb 0x33746b18a5c9ad7 0x35be1a084469adb) (w 0x34ec6b8c4d116c5 0x35cc0dc8d6c9ae7 0x35b601681210026 0xb409080131a49))))) (q (q (q (q (w 0xb40098d711ae7 0x35d643484ae9ae3 0x25ea6bbc94d18ed 0x11c46bb8d798592) (w 0x277629089dc9aef 0xbc433a89b90b02 0x22546bdc3b3049e 0xb24495853b11d2)) (q (w 0x33742388d770abe 0x6e465681b90316 0x12ac253868491d3 0x337666e802c9aef) (w 0x24d4512897d09c5 0x2134177867704ce 0x1d7c24f82ab0cfe 0x214440f879f108e))) (q (q (w 0x21143c087d51012 0x6e40e0818b18ee 0x209c2f488308f3f 0x138c4be878c9afb) (w 0x1e3c49a82670bd2 0x127c1778d6b0cee 0x1e4c3c2874f0556 0xb431f80730eee)) (q (w 0x33743cf8b6b12fb 0x35c40e081b911d2 0x4c0c5802d1ada 0x184c6bb479f8242) (w 0x210466d8d7291d3 0x486090802d0026 0x213c5b5c2771601 0x3cc66dcc770bca)))) (q (q (q (w 0x35b60798b6a99bb 0xaf413389af053d 0x1e146b68d52935f 0x13440098cdd0006) (w 0x2502009c79f0242 0x17b438641218bda 0x76c016879f80c6 0x33760098941805a)) (q (w 0x35b6269801317fa 0x35c62f685e110e9 0x14846714d739286 0x17443fc8ce389ea) (w 0x16c468f813b13f6 0x1ffc31c8449133e 0x1d5c2f28a491482 0x21ba6bfc7cd0fe6))) (q (q (w 0x9241278b4b1a42 0x22dc4cf866f05e2 0x1f643b180df14ae 0x36060168d7f0bda) (w 0x360e43385ed0fe9 0x36066638d731b02 0x134c6b681c117fa 0x2d8a6c2c0130316)) (q (w 0x177c3f94d878302 0x362e45981489b13 0x4ec337886b09ea 0x1d8c4388b4f1a3e) (w 0x17b42f3899f1086 0x17b438c4d8d849a 0x36360168d8d1b1f 0x1d541da824d1271)))))) (q (q (q (q (q (w 0x36343ea87d90e16 0x321401684d5036a 0xb46638d851ae6 0x36146428cbb0026) (w 0x1de2642c013005a 0x214a6c6c7ef00e6 0x1cc6074d918bc2 0x2122607cd8d1b22)) (q (w 0x4ec15185d319c6 0x213c17785b11a3e 0x179c4fd866f1096 0x295c31c88b70bd6) (w 0x338e06f80730ebe 0x5226c8cb890f1d 0x347c09d878b09ea 0x1e3433787911166))) (q (q (w 0x355c2f582f10bce 0x2c2c671cce30f02 0xb40c58c0f1b1a 0x361464281b90382) (w 0x2faa585c013198e 0x18c3864c0f89a6 0x20044ec870c990b 0x17c35d86790bda)) (q (w 0x6d46c18ccb0e3a 0x1f624ecc18b16c6 0x6d412687551626 0x1f6c3bb870b12e6) (w 0xb46b68d8713b2 0x27665858013198e 0x17b44008c9f0ead 0x360c01688fd1997)))) (q (q (q (w 0x36162f687d89adb 0x35b66638d6d1669 0x361e22882ab0dd9 0x1e1c3bb8785093e) (w 0x331c6b6874f0f26 0x158e05085629adb 0x35b26c9c0730fdd 0x2c2c4ec81c10372)) (q (w 0x20324ecc0130316 0x2764585c7e90bda 0x134c64c49d98026 0xb43868bb10e1a) (w 0x7041714bb18026 0x76a5d8c0131762 0x148400f4c998bda 0x16c46408d2b0a5a))) (q (q (w 0x8f411185e710e2 0x31c06b829f03ce 0x236c45989b914ae 0xbc43378675116e) (w 0x267a00fc8270f46 0x93c5a5886f1a42 0x14b601682238492 0x1d8c2968069003d)) (q (w 0x35c400fc5ed005a 0x331c0c58cdd0382 0x2ec44ec82c10026 0x2fea296c18109aa) (w 0x148450f4b4b89a6 0x33764bd8c810892 0x2f026b6c449115d 0x2ec42968b4b0bda))))) (q (q (q (q (w 0x34a46c84d95805a 0x35c46ca81b90f02 0x62c5d8852d1696 0x360c4ec82c1005a) (w 0x159c61e452d8026 0x2ec6642802c9697 0x1fe429082a31881 0x2d2c2b38927157e)) (q (w 0x32bc0f087fd07a2 0x19e445985110d7e 0x24544cf86bb0d62 0x13843ff80c701ae) (w 0x1d5c5d985e50df2 0x177c4018bb10382 0x1e6c3f587f308a2 0x331c016818b1002))) (q (q (w 0x245629689d90026 0x2c0a4ecc4511625 0x184c34e8d770692 0x239406e80d700d2) (w 0x22dc4b5893514ae 0x129c2f3866f0cee 0x209c2288ae105e2 0x21cc3b188690f46)) (q (w 0x17b41114b038bda 0x32640e08b031697 0xb40c589151ae2 0x360c2968013198e) (w 0x348442549158026 0x34843b5484b909a 0x140c2e04bb18eda 0x245426a45078a0e)))) (q (q (q (w 0x19438d49158302 0x4c2698bfc987b 0x9345894c41922a 0x6e43af88430e2a) (w 0x21443c08451036a 0x1de40dc8c869627 0x34340164c859626 0x1c0c4ec8718990f)) (q (w 0x24e43b849d98e4e 0x2d3c3b14d0d90e6 0x246435d85ed0cf2 0x7644ec83b51a1a) (w 0x31046428b13190e 0xb4663852d122a 0xea434a49198026 0x29f4272878f0e5e))) (q (q (w 0x129c4658935022e 0x179c33986770956 0xbc4513878d0f2a 0x1e242f584510bc2) (w 0x6e43a787930efa 0x2c4c0c589190382 0x14b448a8c41190a 0x129e009802d198e)) (q (w 0x9346c781b909a9 0xb46208c85094e 0x24542968013198e 0x161a253c0131b06) (w 0x129c585452d8416 0xa8c14f44a78026 0x1e262f68c768d2b 0xb46c9891580e6))))))) (q (q (q (q (q (q (w 0x2ff425384cf0026 0x4e25384d10026 0x129e42a80df0fb1 0x1c6416f85df0e51) (w 0x108248cc02d00c6 0x194439049d983fa 0x1c8c2ef85e90e52 0x22dc224866f195e)) (q (w 0x1c2c38186fb1482 0x67c0168d310e32 0x1bee0168d171232 0x1c5c3938c9f0e05) (w 0x1bec0ed8a3900c6 0x1bee48c819f005a 0x16c44bd8b291989 0x177c39287291627))) (q (q (w 0x1c6416089b50bca 0x17945b58724969f 0x1c9c22886f9018e 0x1c5c38c8703169e) (w 0x246437d819f1a62 0x2466588889e8df7 0x2d3e18483030a31 0x78428786fd0d95)) (q (w 0xee44564c418d7e 0x93c6208659073a 0x32921cec44b089e 0x67c456c90f12ba) (w 0x14841ce8a26990b 0x177464282a30bae 0x7ac0cf824f0bb6 0x240068948873b)))) (q (q (q (w 0x1964049837b063a 0x209c3d188690a22 0xa9465e86ca8127 0x31040f08b150a1e) (w 0x176c2d980930d7e 0x1e8c434819f1a86 0x24e225844f03d6 0x25ac5538ba916d9)) (q (w 0x138435d86b11202 0x148429c809283c3 0x24e43785d70baa 0x24c15186491949) (w 0x67c0f5839d0bba 0x3302049c82710d2 0xc741e4839d80b6 0x13e42ab81cb0b66))) (q (q (w 0x350c69981cb86d6 0x192643588750aea 0x24c35fc9fd10d5 0xb4037806903c2) (w 0x58c3d188270fb2 0xb7c43a819f059a 0x1bc03481e10892 0x58c166819f005a)) (q (w 0x24e3ec88270f46 0x1bf6127819f0df9 0x13642eb85210b01 0x18b445c44d98892) (w 0xc941bf8d750bb6 0x2db421788e5080a 0x1a9c35d86e309b2 0x93c64282a30dfa))))) (q (q (q (q (w 0x18b60f58827033e 0x89636682251881 0x2c54152826d13cd 0x335c6678613044a) (w 0x8960f585db0bba 0x894136c2df10e9 0x21a42de844f044b 0xa963ec88270f46)) (q (w 0x196c04e8a9b0d4d 0x892366ca55085e 0x18b415286cd064a 0xb340cf806f00d2) (w 0x1e8c43481630b7a 0x8963ec81eb104e 0xb411282df0c91 0xa96588886e844b))) (q (q (w 0x24e2538093044a 0x1b2c271867d0a1d 0x7ac0cf86fd0d76 0x16f616f8888844b) (w 0x892316c2df1079 0x113c22585d70a42 0x1bf435d84e10892 0x17a42f285bd0c5a)) (q (w 0x7ac64282a30bbe 0xb7c3f34225833e 0x896112844b8bbe 0x259c37e86e309b1) (w 0x32141518489091e 0x2b0c127819f03d6 0x37c2254225844a 0xb7c48c4225844a)))) (q (q (q (w 0x2c443f1444f8bbe 0x896112844e89b3 0x224445181cb1131 0x16f624783c48397) (w 0xb7c0e5462d8d0e 0xb411285df0bd2 0x24e049844f0aea 0x21542ef82df10c9)) (q (w 0x89602d80888397 0x22e2049c0930395 0x34ac174444f833e 0xa8c17886751372) (w 0x356c6a64649833e 0x584148826b05d2 0x67c324890f0cde 0x1926016824f01be))) (q (q (w 0x9fe224827f1ac1 0x67c32488a31a9a 0x9fc34342a5854a 0x29245538773091e) (w 0x123e0cf88c10bbe 0x123a324c4491481 0x1a1a33ec02d049e 0x9ac1748d5b078a)) (q (w 0x2a9c31c8663052a 0x1dca1e2c0df033e 0xf442ef85e91762 0x9241e281371aca) (w 0x35921e2c67d091e 0xf1411d844f1622 0x1362152c2a50cfa 0x177c3f3827f1a9e)))))) (q (q (q (q (q (w 0xa943ec8755093e 0x1bec049819f005a 0x36442f427f8026 0x11241448d4f0ad6) (w 0x218442e85b11416 0x20940cf85e50bd2 0x219442a8761093e 0x24c13f88550bbe)) (q (w 0x24e37d802d0026 0xaac0f08d3904d9 0x1e8c413887308a2 0x7860b182cd033e) (w 0x11442ef82df1149 0x1bc03481e10c5a 0x78606f819f005a 0x9b623a85bd09c1))) (q (q (w 0x24c0f0844b0fb1 0x9fe1e88d2083c3 0x23f20e5c1e10395 0x67c0c0802d0776) (w 0x7a42ef88a483c3 0x60401688fd03c2 0x2c3c42e41e1833e 0xf442ef85e910ca)) (q (w 0x25c43b0867f10be 0x1e8442a87d710c6 0x72c0f0882310b2 0x1bec0cf802d0126) (w 0x21c1c88ad08127 0x175410b85b3011e 0x24c26a41cb8bae 0x14040a740938302)))) (q (q (q (w 0x21a0f0c27718ba 0x78402b80370416 0x228c0f4c9b50842 0xb62152c2df0582) (w 0xa9417443bb9a82 0xf1600986fb0126 0x15ac27e82890b55 0x3402787b50ab2)) (q (w 0xb044da815d009a 0x316a026c1811886 0x8b42b582d90512 0x26d44a4800d0f6a) (w 0xeea225ccb30582 0x179433d8ce5045a 0x1346218cb30896 0x13616089b5033e))) (q (q (w 0x1321ddccd310c1 0x26d415283c51626 0x24c37d80130582 0xa960ab8cde809b) (w 0x5540ab82bd03c1 0x112e1d48088878b 0xf1616f83c51145 0xaf427b80e50a49)) (q (w 0xf1445182771602 0x1c0ae43c585be 0xb5414d444f800a 0x11c01b80870416) (w 0xaf40c089b502ba 0x1bec049804d078a 0x107453d40478026 0x29cc20ec12b0246))))) (q (q (q (q (w 0xba223ac03101de 0x123e049804d078a 0x10840a78085189d 0x32344a444d984ee) (w 0x31c00d45bd83c2 0x21bc6338451049e 0x15646ac84fd10e6 0x8b41ba856705b2)) (q (w 0x13641dd8c430f6a 0xb44da84750b7a 0x123c15e83c5033e 0x1bec009804d008e) (w 0x6e0c084d50126 0x11e4a485ed12a5 0x11a026c01b05c9 0x24e0078009001a))) (q (q (w 0x17542db853f0639 0xe741e2c2890bae 0x11d602d817e873b 0x341828b55133d) (w 0x16dc2ea448f8612 0xf341e4831d0512 0x2504164848f073a 0x604009804d09aa)) (q (w 0x14e42eb404d8036 0x175a1cec289063a 0x30418e43c98a76 0x123e01c8090879b) (w 0xa021e2c2c10789 0x13662eb897b0422 0x360229cc2111901 0x16f600d804d033e)))) (q (q (q (w 0x6043f78ce30fa9 0x35cc2de8073033e 0x13400d8cc7005a 0x1ff4124827e8b7b) (w 0x25ec2248d4f144e 0x2ecc4cf85e50ffe 0x250400f819f0fe6 0x1354160819f005a)) (q (w 0x60402685bd1ae6 0x9b200fc01b198e 0x1fcc40080df08a2 0x279a026c19f0f9a) (w 0x21cc15582f31a16 0x37c5a5819f0bda 0x331c016804d1b0a 0x1360c084d51ae6))) (q (q (w 0x21a2dec5ed10e5 0xef4614462d80ae 0x126c06e80d717ea 0xb4513826d0932) (w 0x1fdc3f5879b033e 0x9b206bc4510fe6 0xf444d740dd833e 0x1c3406b87fd0cf7)) (q (w 0x374063802d00c6 0x1c3206bc7f308a2 0x93c12687fd0cf6 0x114406e80c701ae) (w 0x35e01687f31002 0x10ac2908b0510d5 0x102c20285c111ce 0x2fd41dc83bd1aea))))))))) (q (q (q (q (q (q (q (q (w 0x19bc339896b1196 0x179c43882f1144e 0x17bc0cf85eb10da 0x267a06ec82708a2) (w 0x37443783d1161e 0xb464c8b0302c6 0x17b40168223033e 0x331c6b980d70b7a)) (q (w 0x135400d801f009a 0x35e4427401b8302 0x7e2ef85e510a6 0x6c267847118ee) (w 0x227c2af889a809b 0xb4039804c81af 0x6c267802d0d32 0x138c02a844a809b))) (q (q (w 0x4dc24f8167006e 0x6045b182df0ebe 0x19c431885df10a6 0xaac1798677126a) (w 0x7ac5984055833e 0x13d427c884905de 0x159c5da81070a42 0x212c426871507ae)) (q (w 0x154124824f049a 0x17a42f28853109e 0x67c1558a250bbe 0x3cc2678cda80ab) (w 0x59e15e868c81bb 0x31dc02a80dd0fa9 0x4c0268073099e 0x364a026c01b005a)))) (q (q (q (w 0x6c0268915099e 0x99c0a2401b805a 0x15601b8a78809b 0x37643385df1289) (w 0x348443d41458036 0x88e1248b51049e 0x6143ed80c716d5 0xbc433788b71492)) (q (w 0x5143b289ab0446 0x17a4440887d10f2 0xb443385df0bca 0xb4655801b10ae) (w 0x3743b241458036 0x37600d81450322 0x360a0a2c4f918d1 0xec206ec01b01ba))) (q (q (w 0x83428d4223905a 0x32e406e444b8436 0x1e1200dc02d0036 0x19ee42180dd89a6) (w 0x1c0a33ec1ab0c55 0x1ff233fc1ab0366 0x1a1e2ad8567153e 0x144a346c32714c1)) (q (w 0x31b43ca469989ea 0x1bee23f88f68d9b 0x347237ec4d117d5 0xb241e443af875e) (w 0x15962b485649173 0x23064c8896b0135 0x1bac26f85f30b89 0xc7420088c10d62))))) (q (q (q (q (w 0x14842c583a907ba 0x23de19381eb166e 0x171a47ec1eb176d 0x224a48ac2ab08a2) (w 0x12441cf4919947a 0x248c2c5842b0752 0x199433385210d26 0x7ac193891f166e)) (q (w 0x2b243ec49418556 0x254e6a88854928b 0x2da24b3c8fd10d5 0x14c408249af849e) (w 0x23f448a888e947b 0x14be2978a3c94f3 0xe742ea8423024d 0x2faa1cec2c10512))) (q (q (w 0x23f435f4a3d8036 0x27742c086d91166 0x23ec11680528d7f 0x16c0c48cc116be) (w 0x1c6435f84770512 0x1d8c0a9862b0366 0x19ec3ec83b30cfa 0xb469a85df06d6)) (q (w 0xb240e5405396d2 0x119c0bf41cb806e 0x16c0c48089022a 0x54c01b81cb0512) (w 0xbc449b8be6822b 0x4545de87730356 0x22641b580670e52 0x14c43a88530bd2)))) (q (q (q (w 0x134c0168b691146 0x14e01689af1a76 0x99c38c81b313a1 0x14ec45c807b0892) (w 0x177c41484d30592 0x214c03387288397 0xba441f81148c57 0x21d42f488990c56)) (q (w 0x134c01688a30396 0x72e14488b8822b 0x1dc2029c11500a5 0xaac43941159a7a) (w 0xaac428467d8fb2 0x17c454f46bf8faa 0x19d446589b90b8a 0x19f422882ed0ce6))) (q (q (w 0x177c33d885510e6 0x2e2c1698b8c8be3 0x233444c8c3909f2 0x22942f482ab08a2) (w 0x17c443287e710ea 0x17c64d78b691146 0x6cc1d48add0e31 0x17142f98a2709be)) (q (w 0x19dc29088cb126a 0x114417688cd0ce6 0x177c42a88730cfa 0x137c244842a91f7) (w 0x162c29783a91866 0x14844b5893504ce 0xbb4466866f0cee 0x18ac15584511132)))))) (q (q (q (q (q (w 0x1f9c43a88a50bd2 0x134c45188fb10ca 0x26be060812c91f7 0x159422888f710d5) (w 0x21cc33e87190a5e 0x1f6442a87a3104e 0x176c69a8cc30cf6 0x92412688a30bbe)) (q (w 0xb640a984a291ef 0x296427a854b003a 0x162c1d483dd063a 0x2cdc13585210b0e) (w 0x224461981eb1282 0x17a444c852f0aca 0x1ca415584511146 0x21d4429883f114a))) (q (q (w 0x1f9c3d58889107a 0x92412688f710ca 0xb402985f111f6 0x28f426980130036) (w 0x35e43c940539286 0x179422484510f22 0x1d3c0d5849f144e 0x14be26980dd0f06)) (q (w 0xbc46bd8d6d0ced 0x21bc3b183b30356 0x11246a745f18cf6 0x21343af801f0356) (w 0x6ac2af876e803f 0x17942f780d71af6 0x1da46c586b081af 0x4ec68f84df09ea)))) (q (q (q (w 0x1db43b5876f0766 0x35c2248a270356 0x7e2f285e9003e 0x16c409d85e30c05) (w 0x1d7c3b5876f01ae 0x179400f8497093e 0xe6c6bd401f8bd2 0x1d5456181ab0737)) (q (w 0xe6a2f1c7e30faa 0x217c3b081ab093e 0x17c42f1801f1082 0x45a00fc2df0a5e) (w 0x1d8c43981ab08a2 0x45e33d885510de 0x6ac1cdc451144d 0x137a2f1c75f10a2))) (q (q (w 0xecc22882ed126e 0x17c63b68771022a 0x114449a8be71139 0x6ac1788a270cee) (w 0x2a7a2f1c5e30be2 0x232c4dc85c513d2 0x114417686730cea 0x127c3b8875f022a)) (q (w 0x178e2f184971222 0x25c40d5849f1ad5 0x178c420885f0ec2 0xb7c297801f022e) (w 0x127c1cd8792803f 0x1e0c3a78b890356 0x1c6208bc4d301ba 0x24d41d888b91772))))) (q (q (q (q (w 0x1d8c0d582f10cee 0xe6e16f867b1052 0x14ec1648c811aa9 0x112445c45e385be) (w 0x178c0d5849f144e 0x34545b1439b8736 0x1ddc3a787930356 0x19c38145e38f06)) (q (w 0x17a43b58bb504ce 0x45422888cd0a42 0x17c63b187710ebe 0x1c742288a531229) (w 0x1c7633d87d910e6 0x17a413386610b11 0x289c27184510752 0x24d438e849f00be))) (q (q (w 0xbc433986771196 0x15d416f85f10356 0x159c1d48a0080bf 0x24d442e84e30be3) (w 0x6ac17686770bd2 0x21543b08971093e 0x7c08b839b00be 0x7e16f801b005a)) (q (w 0x17e224855f1525 0x347c27a81491119 0x1ac444d88b30276 0x17c27085e51232) (w 0x21bc3b681ab0fc6 0x1144376405f9222 0x17c6c3889c822f 0x134c0d5884d1222)))) (q (q (q (w 0x1e3c3f1885f0eda 0xb2463d405f849e 0x1986124839b8a76 0x3741e88d2117fd) (w 0x45a2f1c5e30e0a 0x214435f849f0356 0x1c72376c8430ebe 0x19cc33b88cb126a)) (q (w 0x1d8c33e81ab05de 0xea45d8471d85be 0x19dc49a85e909ca 0x13d400e479185de) (w 0x34041d481070ed2 0x17a43b58bb10ace 0x1d463ad87510ece 0x195c68083270ed1))) (q (q (w 0x17a4244848d0ed6 0x26543c8875109ba 0x1dc408a870308a2 0x1bb4124824d049e) (w 0x34042908a788ea3 0x22cc465875b976a 0x17a435886b3112e 0xdc04783a909c6)) (q (w 0x1d9e4b984510e4e 0x1d6e155875b112d 0x1484373840115f5 0x1f045da86150a8a) (w 0x1c2c4a282b1006e 0x1d6c3ee87990fca 0x22cc46582ef0546 0x1acc2f485e50cf2))))))) (q (q (q (q (q (q (w 0x1d9c27086bb0d62 0x1c743a881ab093e 0x134c12585ef0dda 0xb7c124824d0bc6) (w 0x19dc30d808e8497 0x6ac24f82ef006e 0x21543b089710e2e 0x93402f86610496)) (q (w 0xb416f801f0492 0x160200fc0130036 0x1fe429081491242 0x4ec68f8c8109ea) (w 0x1f344cf85e50ffe 0x17e1d982c90fe6 0x1ffc27c8687187d 0x26e42f287f9133e))) (q (q (w 0xbb446686750a46 0x17c40082ab08a2 0x1fbc3fe87f30f9a 0x1d5c5d98ae080bf) (w 0xec63f683b08497 0x180c1b6c3a906d9 0x17142b389270b4e 0x14844658935133e)) (q (w 0xbb446686730cee 0xec440082ab08a2 0x1f3402f80670e1a 0x1fe202fc4d30fde) (w 0x340427a83a9003a 0x267c2b38c3f1a42 0x1fcc3fb87eb0f36 0x169c4f0899e8763)))) (q (q (q (w 0xc9c3fc45e392b6 0x12242468d010cae 0x125c2f184dd133e 0x200415584510762) (w 0x92412787fd0736 0x134c3f787f300be 0x7c66387790f9a 0x7e029801b005a)) (q (w 0x35a029c5350ba5 0x1e043c284711712 0x1c1202fc4d1099e 0x6ac02f897d00ce) (w 0x1e0437e82df0e9e 0x6c01684d1099e 0x6c00f84d10ef2 0xa7416a8188803f))) (q (q (w 0x6c5f580eb057a 0x1e0202fc01f0026 0x2e24297878f1a52 0x1d3c0d582bd1aae) (w 0x1c1402a878e81af 0x13941d483b50766 0x19dc24f89350cf6 0x1d3c0d582f1144e)) (q (w 0x23c1e884d480ab 0x9343c78705006e 0x114402a8249049e 0xb7c3c180d70f26) (w 0xa7c107841c80ab 0x1540758b01057a 0x6c016805f05be 0x21a02ac01f0026))))) (q (q (q (q (w 0xf141058037185a 0x1fbc3f680670e1a 0xb46c4880309a6 0x3ac160829f0026) (w 0x7c00d80550ef2 0x35e4ca839c80bf 0x19c386816d0495 0x1fcc26987ef01d6)) (q (w 0x48c4db83cc82db 0xaf401b816705c6 0x9343fe870d132a 0x11440b68249049e) (w 0x3624401805f1002 0x331c3bc87ed01d6 0x4c00d802d00aa 0x9dc6a94055803e))) (q (q (w 0x3cc3bc87851602 0x7c00d805509a2 0x1562f6867a803f 0x17e00f801b17f5) (w 0x7a0b6c05b0119 0x1014215424b9ae2 0x160436c896b1182 0x11441d98523008a)) (q (w 0x35c38c4045864e 0x15ac2b040d79052 0x1bec05c42d58bfa 0x88416a897b0aaa) (w 0x1874176823d0546 0x7ac0a486cb0cf2 0x4ec68f84f510d6 0x19ec3ec882910e2)))) (q (q (q (w 0xb42f685e7133e 0x14e4438439b859a 0xb0414f85ed0bce 0x1f621cdc39b01d6) (w 0x6ac54a439d92ce 0xe7415187630d96 0xc7414485d50976 0x15942d880b90a42)) (q (w 0x159c5da8af517f2 0x20a4437871910e2 0x17b42f3899f0cf6 0x9341278249059a) (w 0x17b406b886e873b 0x93c126839d01d6 0xb34663839b0492 0x2a842d040d7805a))) (q (q (w 0x12ec171439b8b3e 0x2bd418e85b513c2 0x1c6443885670aca 0x179c4cf882910de) (w 0x924127824d0bda 0x7c125802d059a 0xbb445a8148873b 0xec633d867d0fb2)) (q (w 0x49c2cc817b13c1 0xaf40758ac7053a 0x13d427c886b0762 0xec62b387c1187e) (w 0x17f41cd84f70289 0x11443584f9187e 0x21cc43883b110de 0x267c33d87a3104e)))))) (q (q (q (q (q (w 0xe742f585ed0bce 0x92c02f84d301ae 0x4c00d802d198e 0x2fea022c01f059a) (w 0x7c00d804509a2 0x341828b54803f 0x16404340458612 0x32ea02cc11d0512)) (q (w 0x88c38d405f803e 0x35e127824d10f6 0xb543658b591565 0x13d416481eb0292) (w 0x21e468f855710ee 0x35c6b485b10bd2 0x219c2688857105a 0x35e3ed84d3108a))) (q (q (w 0x35c111c5df1101 0x320206bc7bd10ce 0x35c3c3424b8a76 0x219a06bc01f0036) (w 0x31c504439d877e 0xdc43b812b064e 0x2ed4290821b1a02 0xe7411188570f82)) (q (w 0x93c126887b0e36 0xec642288670492 0xbb21e2cae7020d 0x159c1e243cd8cf2) (w 0x13d445e887b083b 0xf34365814911fa 0x219c43b85df1102 0x134c1d88857108a)))) (q (q (q (w 0x14c449343b189a2 0x159c57c8107070a 0x112c2a243cd89f2 0xb7c18d8913043a) (w 0x4aa26ec4f9020e 0x8742258b9701d2 0x13742b58b3b0422 0x13e426984d1105a)) (q (w 0x13de2fe86c089bb 0x41418b8319020e 0x179443e84f909ba 0xec443384d309a2) (w 0x88c3de87f50fb6 0x4c06b8979073a 0x17c00d878710ce 0x2dac6b340d7803e))) (q (q (w 0x1fd406b80eb10ce 0x6c00f878700be 0x7e18f8a6e8037 0x4aa02fc0c7085e) (w 0x146c0f780d7841e 0x137600d8cc88763 0x1c3a297c5ed0fd1 0x2e41c683950122)) (q (w 0xa24033821d042e 0xb245058c8105aa 0x179440e88190b62 0x134c40488070bbe) (w 0x1b430742d5901a 0x3841d784df0756 0x24d4215842f0912 0x2bac364406d9246))))) (q (q (q (q (w 0x148c30b88fd091a 0x1b22070c1eb0766 0x107427a814900da 0x177c40e80e1102e) (w 0x204416a881b1722 0x203440587cf0f3a 0x134c4048b9b1026 0x1ec4407801309a2)) (q (w 0x2062070c4dd0036 0x177c2f2881d1a3e 0xb7c3ac42d5901a 0x147a2b2c49f0ac3) (w 0x7c03641ff83fe 0x1b622583b0803f 0x156c2d389a70c05 0x1b42908a990b82))) (q (q (w 0x137c358896b00be 0x159427c84d309a2 0x205c1d9801f0de2 0x207440c84f9079a) (w 0x206c5c885df0bca 0x20440098b0b05aa 0x201c3d8880f0f3a 0x2024268880b0f9e)) (q (w 0x137400d880d09a6 0x133c31f401f81c2 0x64c2b0405f9016 0x1b640d845104da) (w 0x1d640c986491415 0x17bc3e785b1125e 0x1fa440c806d101a 0x37c40685ed0bca)))) (q (q (q (w 0x17c3e7877b101e 0x6c3d8801f1702 0x17e5148388803f 0x2252036c3ed1389) (w 0x16642e940e18036 0x17b45b587e885ab 0x38431f80eb101a 0x38600d801f0f62)) (q (w 0xa740f0805912fd 0x9dc4da8c530842 0x2034403852f0582 0x1663d880630e1e) (w 0x31c3ac819304d9 0x9dc405829d03d2 0xaf440685ed0fd2 0x1c3c02c881b08a2))) (q (q (w 0x225440587b100c6 0x38426784d30ef6 0x4c00d880f003e 0x6e0c987588027) (w 0x31fa00fc49f0eb1 0x1cc3c24059839a 0x7a62bb871a81c3 0x2002160c0e11085)) (q (w 0xec63fc87fd18aa 0xbdc10b820b0a35 0x67438143cd8586 0x344442643ed8326) (w 0x225c2f4887289bb 0x222c2f4886a8a5f 0x159616e899e8ac3 0x1c122bbc0650d71)))))))) (q (q (q (q (q (w 0xb21f6c3ed1682 0x363c38645e380ce 0x1fba30ac0670c1f 0x2ccc30a805580aa) (w 0x2ccc00946178302 0x4c016861716c6 0x214c2ef867a8c2f 0x19260c98a568c37)) (q (w 0x4c01680590c2d 0x185e61e878680b3 0x16a232bc5df10d5 0x2ccc0c0861b00ce) (w 0x16401681bb05ba 0x2d745b140598026 0x166009802d00b2 0x186e14e8a731141))) (q (q (w 0x76a330c1931481 0x332c51c467d8f3e 0x21c41288cdc8d0f 0x17b42f3886f0e32) (w 0xfb40168bfd1afe 0x134c5ae82c305c2 0x133c66380131912 0x42409446e780b2)) (q (w 0x2784002800b02f6 0x13f42aa85b5045e 0x30fc10e83a1078e 0x1f046808bb51a42) (w 0x134c26780450ace 0x4c1618265133e 0x331a022c6e700b2 0xf041a9417b8d0e)))) (q (q (q (w 0x21cc38c813508a2 0x1fcc3b1886f094e 0x1b9c0228bfd02f6 0xb841f684cf198e) (w 0x164269801316ba 0x134c6a980dc808b 0x4c16e804482f7 0xb402c84d313da)) (q (w 0x16a2022c01316ba 0x1645ae8c0f00c6 0x1160228013005a 0xbdc0e1800105cd) (w 0x70e16e8bfc8003 0xb416e867d09a6 0xfb60098b5d00b2 0x82c14d8d451ae5))) (q (q (w 0x303c68b82b90002 0x4c02284cf16ba 0x6016805907da 0x4e2f285ed0ffd) (w 0x1160cf81990e69 0x16639f85ed0e65 0x4c3f985e710e1 0x67c0d8872c8027)) (q (w 0x1cfc2f287488573 0x19f63df8aaa87db 0x9b6067845304d9 0x202a029c2bf00a5) (w 0x1dec39a804504da 0x135c11b8001101a 0x17b44354687899e 0x320414046e78ff2))))) (q (q (q (q (w 0x1dc2140c1fd0a6a 0x1b9a376c8730df2 0x249c46c886f0a46 0x1014255872f0a42) (w 0x4c4cf85e709c2 0x1ac418f83490752 0x1b5c1a98acd1196 0x192409a8639116e)) (q (w 0x209c43487630fe6 0x17bc02c86ed04da 0x1b5c06780588daf 0x1b5e26b89bb198e) (w 0x1bee39f85e90e89 0x15f236bc2dd0dad 0x156c28782d10472 0x180c290826b09ea))) (q (q (w 0x32044968a7f0b3e 0x19ac4fd89b90b62 0x18e431d801307d2 0x4d43248acd0c6e) (w 0x9b43b187f310de 0x135c11b800100b2 0x17b439f4239899e 0x1b9c11c8c95019e)) (q (w 0x133c26b82370002 0x13641408449198e 0x1b5c15d8c8305ba 0x8dc00084cf05c2) (w 0x31ac5fe423989ae 0x1caa11cc2390503 0x1d3a168c1990326 0xb46168872d034a)))) (q (q (q (w 0x8dc00082e10472 0x135211cc68709ae 0xc9c446463789ae 0x19ae0398a248c93) (w 0x1a1e39d846110a1 0x1cc16e87890fdd 0x200231bc2810c6e 0xecc4f846d788c2)) (q (w 0x18dc31f471d8752 0xb7430a42398472 0x160e0de85828c2b 0x1fba30ac2b70c2a) (w 0x60402a46378bda 0x15616e861509a6 0x185639e81af0e2d 0x323c39581af0e05))) (q (q (w 0x28644858cc48e5f 0x17b44b58d5d0fd2 0x139447186b10b4e 0x17b449747519016) (w 0x1c743a881a50eb2 0x84c106821b1036 0x20242f782a3057e 0x1cd4229880d09a6)) (q (w 0x202c26b82370002 0x1c7611c84d100aa 0x31740f08b930109 0x17b42f487e9102a) (w 0x3574563880d09a2 0x8e402a871d101a 0xab 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15033811097),(1,11677589535),(9,1982650),(13,7084252339176946802719),(14,1349335297463611990350640413746811213680492578),(15,7084252339178893434944),(22,1425454),(34,864774697848676383),(35,102264380407942),(38,132506654990481),(41,136905574113463),(42,1139511317548761135),(44,12483493912),(47,601709891823448838970495361158),(48,1135020365459718175),(54,156546505898354161178027518096747805097990),(59,193138595101796551330933850118),(61,76171514199765411928932528),(62,136905372598448),(64,9298226493270062104711),(65,9335174031210616479928),(66,8966176068551893532811),(73,1597626),(77,3813882065134531181969828853543102339344777250),(88,454634856505781752285016908601761049657410),(92,1139547611231781084),(93,85837127803393394184757267),(104,1121515618656944322),(107,7969822193993922060438),(108,136905372827793),(110,13892272158),(112,86867459039279),(113,720663362091032723),(118,12618036865563303231567),(122,1094475325906346131),(129,963870386419859607),(130,73450914556265487358607560),(131,1062978719843991756),(138,9150404801458388541468),(139,36573585126071831024304160),(140,1396214294534086678),(141,36573216069575573701394463),(144,16912957531),(157,9335174031210683580598),(160,711654509138894875),(162,73450914551752541345341574),(164,108202661326189092844003375),(166,136904701427878),(167,1094498968627724434),(168,6715331001493094449206),(175,102265185861787),(176,3383607),(179,7969817686545534206097),(182,7674768869354546372753),(189,16242040862),(225,139101174218782),(229,1121528812058198169),(237,79170877382687),(238,747805852612901954708832616486),(240,73450139590326567721648266),(242,9298280541961001115832),(244,1008919576833032288),(247,70126220951343373106135234),(248,1324114368627269638),(249,1324114369164140550),(255,127008761233543),(273,138553498271835),(274,7674768860558251925640),(281,130305752514731),(285,401447),(288,96218677297201),(293,1139547611231822008),(297,26296202859679909463449626),(310,3579078225696647274521),(313,11289920815357093109778),(319,9335137998013738647697),(320,12953305118),(324,1121515617918664857),(332,6899906535768877908119),(338,7896048723000072126550),(339,927847080649809937),(343,1441187618443493401),(348,711652310518341665),(352,113260301598767),(360,711654513232846881),(362,9187573050975391776947),(378,1589801458478759958),(391,2434136767347830231678982132613144),(400,3579060206902842753046),(401,8966176081197418266670),(410,1094503917570736158),(414,1035945575865450695),(415,963883583378350214),(416,1035941177416278150),(417,138552827142230),(418,1035945575865442438),(425,29319698112917294823981078),(434,1121502421899804825),(436,1094498417932353582),(437,138554573152451),(438,1585388578895831128),(439,626472924476854022259514900667),(440,7600770207383070752815),(443,113263389532298),(444,128656552321162),(446,13245271208861257801798),(449,4464634540573453647904),(452,129207784546474),(461,1099011914909302966),(462,15705309280),(470,1099011912292032595),(471,12987052816778924777545),(472,931005871798895159290219675704),(475,8265069165717538734161),(477,16242098262),(479,128657893621851),(481,2028478670243140771177216585777168),(482,1085497268340801742),(483,1085484072456282306),(484,136905372663992),(485,9335137998014409965762),(486,1040455771689844889),(502,16241590296),(505,136905574031573),(507,12470512453668838203410),(509,9150422813659485626426),(511,117661972979858),(526,1139543212648317134),(528,1094477526137757862),(539,14564352151),(549,15503999161),(550,122408203798455938494070850),(551,86871888846983),(562,1085484072456175761),(563,121510599205058),(564,1950089428668301334),(570,66498483964537087903039633),(572,8670924591577570017474),(573,9335119983615564906690),(583,62871559003799853940744332),(586,281390219126316311108330459184358956596295704282497058),(593,138553498763357),(595,963870381855465495),(598,1134992876393734237),(599,2515266406971510306941989988876316),(601,1013431425616593053),(609,138553499295900),(610,12987016787981636993041),(611,22199143316502619494680201824810320239071193145489),(620,9335174016363987927223),(621,1094477526070608022),(622,1080977170870698031),(635,9335147006313780396244),(637,15705358563),(638,16242229475),(639,16242262243),(640,124804368777350),(642,9298280541961001042065),(643,206716307021912),(648,14942159963120948469778),(658,5111781311828849948086294111469702),(659,9335151509363584729282),(661,26296534905579584641818650),(662,132506990739623),(663,16644915320),(665,1445708812606111776),(667,1094503917571088582),(668,1139547611231355047),(672,8523350641186648252554),(674,65289816507427531120648328),(675,544988887400325145),(683,136905574211810),(686,8633787863964255625246),(687,139104933011672),(688,15705358438),(689,526966790027632684),(690,16980459713),(699,5387097863744825974815),(705,106115221414033),(712,1819518576525467666),(715,842273746773524627),(724,16912613392),(725,136904701575351),(726,72845418376547229586505864),(727,13724936101522781667380),(732,1135044011536875687),(734,16643981371),(753,11677589521),(760,139104396075089),(763,136904768684209),(764,1085496715363344529),(770,14351864145614343323654),(771,873798943695364234),(772,14499438098204019736582),(773,14647012050793696149510),(774,1787984031137497122),(775,12483428368),(776,14942159955973048975366),(777,15089733908562725388294),(778,7895891089862395871265),(779,1008893187614048335),(780,3023169),(781,7158165463548002771082),(782,3547439),(785,4949509608749678336012163389587478),(786,3449113),(787,3514649),(788,3547417),(789,1135020365459718191),(790,6493974576207536152712),(791,226503757856800),(792,3416349),(793,3547421),(794,11437373169657520209951),(795,113262180655182),(798,1089984367172116511),(799,927847086958313519),(800,247607957051759257103510880262),(801,3186983),(802,14315123807345938333762),(803,282270278373146871828672757766),(804,8855473044873370263623),(805,12550824111),(808,1139547611097555160),(810,1445681871819456550),(811,15436062822),(812,14942313105852063088706),(813,1825580289944514897476308764278790),(815,3055923),(816,29319808829440772280672285),(817,3449143),(820,3547447),(821,128656685260831),(822,711649014735487006),(828,3547457),(829,6040436766),(830,1121523866068074711),(831,702640713217089569),(832,132506990534801),(833,34156139369260888915304480),(834,15052993570294320398402),(835,9150512885652569923662),(836,136905506873557),(837,3187019),(838,108203325476538538166771791),(839,98417969029258),(841,3481935),(842,100616455241785),(844,1612413468081176614),(845,3187027),(847,76473561182725834091962572),(848,13577312604388730871887),(850,1085489020191482032),(852,1053967119656812719),(853,1441205211435040793),(854,827043686533867342118183862342),(855,1053922586415644778),(859,1585381974309797920),(860,657604719695413264),(862,29319845686869884500394006),(863,9150512902143969075257),(864,1099011914909532372),(865,76473450479742294186164418),(866,1139544312227045589),(867,1400676665629884454),(870,138554169868318),(873,936828446482432033),(874,136905372598457),(875,9150422783422915624985),(877,1094503917571203273),(878,38219483354810329236405962346682769440),(879,132504104665248),(880,12618009843415447429145),(882,968374537145409671),(883,15436562534),(884,936846040010727564),(886,614065412020169062122585841686),(887,299616552525258930575983132742),(890,14161469587),(891,8633918497494601515146),(892,29319808829410534100279318),(893,15704719384),(894,16913195038),(895,132506721845329),(899,1135020364116910111),(919,702645114417979425),(937,9298280541960531214511),(954,76171514204269011489194167),(971,977398780709626007),(983,1040455772629557383),(986,1062978718568767627),(993,554655475059841308543908249744),(996,1044962121035997319),(1001,716156463526002742),(1008,128653330178076),(1051,4169450593402942259232),(1061,76472232863998246252265550),(1098,16241918016),(1105,2064626),(1107,13429788191944845393964),(1108,864786795631353905),(1109,12322934001327489499206),(1110,2292127706426585265871671980720159),(1111,1932097572362125344),(1112,1035914785378320431),(1113,3383655),(1115,3383583),(1116,136905372663961),(1117,1445673074652561430),(1118,9150621011627119288416),(1119,4464580488031405129753),(1120,562165413741641321675455296180960576946210),(1121,9150666047626010296409),(1122,10551947470165694996502),(1123,708176662734954054389416337430),(1124,1950155949793017888),(1125,3449209),(1127,36574286124867380446691360),(1128,36574286156377732283760672),(1129,3088753),(1130,299616552525258935523852427281),(1131,9150593986187708997784),(1132,1094503917638443206),(1133,3383599),(1134,29319661219450040407744537),(1135,1008927826257715356),(1136,299615645461932312132019552281),(1138,12986944725439260139551),(1139,13872496542763753201752),(1140,16617317571321613030285861654378921990),(1141,15839617219),(1142,18777373889419200718953653516160606242),(1143,3088743),(1144,36574286196931022469922886),(1145,9335151511563212128460),(1146,3481959),(1148,12282380438),(1151,954878033860771985),(1152,3547423),(1153,1445708812874612768),(1154,1085494518957662409),(1155,129205167055014),(1156,11142297321521979711530),(1158,828762948495417479),(1159,11806425149669892284448),(1160,1080949679992873053),(1161,1117015867454570701),(1162,113643491624268673533354039),(1163,1008911880251637793),(1164,16108044400),(1165,8965991420966902775942),(1166,932354531118497878),(1167,11437526296992653131814),(1169,3514711),(1170,72846340956976084891861126),(1171,1139543212648366288),(1172,2312358120432819174024336059219974),(1173,1121523864993988761),(1174,1139547611231568050),(1175,86319984803898),(1176,963850593868234838),(1177,6752228991040782237832),(1178,3514721),(1180,3579078221850571309085),(1181,3514703),(1182,11437526291494759243798),(1183,36574286156395326617550880),(1186,15704965174),(1187,1008892636516057146),(1188,80273610948698),(1189,707150362641645626),(1190,133054732132430),(1191,864771402066083904),(1192,1008886590141939808),(1193,15705227350),(1194,1139534415615557826),(1195,15100231758),(1196,36574286156372784414244886),(1197,4464634531777360625696),(1198,2629943),(1199,19647073926779507122053142),(1200,2810167),(1201,1292563883072208918),(1202,3449175),(1204,26599578080260235488083990),(1205,3383639),(1206,1008923974476701785),(1207,1080977169931051089),(1208,9150548936445525671993),(1210,2892119),(1211,3514655),(1213,1139547611231617208),(1215,136903694680231),(1216,194068164771872),(1217,842260551895662682),(1218,1058448728581857446),(1219,1062978718233223343),(1220,1139547611231699122),(1221,1855549574715473976),(1222,1094504467595583658),(1223,127005875372207),(1224,3383631),(1225,29319698112943136233275424),(1227,1139547611231748312),(1228,86441553801713007995387935),(1229,132506654916783),(1230,1035947225669755014),(1231,1917114),(1232,1612380482799722594),(1233,15503745190),(1234,13208413754460270542886),(1235,73450951463264434129584322),(1236,279807093454708262015361998880),(1237,1008892084880662555),(1238,102816149790859),(1239,65289853400915678606860424),(1240,12953444518),(1241,12953510063),(1243,132505715417264),(1244,3481969),(1245,1117015867252736089),(1246,138554573168849),(1247,1080987070167130256),(1248,6494024117452704669832),(1249,1035927975893524519),(1250,2028448957264014187361744988487686),(1251,1896143544348737592),(1252,13872496542762679066649),(1253,55616491363022193669849224),(1254,226503757791264),(1255,1116998270905163831),(1257,13872496542762075086873),(1258,13208332681418425950255),(1259,11745411217),(1260,1094501715594903735),(1261,1139543212648317098),(1263,129205167063215),(1264,1139544862318485724),(1265,7084261359569871495198),(1266,279794095952431733781381193750),(1267,2398328961401299927062),(1269,16242032718),(1271,1433770),(1273,1080959577744744497),(1274,8855301942176215605295),(1275,10588976081698453446681),(1276,6715326495140123959319),(1277,3449191),(1278,136904701575321),(1279,106695304504319689517031456),(1280,16175169744),(1281,1121520016837673154),(1282,9150404794861318774800),(1283,13872496542762007986201),(1284,31435871654542306642878486),(1285,16712106200),(1286,136903694680241),(1287,34155991763780352463994912),(1288,16645005533),(1289,995412079573213371),(1290,1085491219483205826),(1291,8539496118570289373311757392994342),(1292,1094477526070509718),(1293,1094477526070542490),(1294,139104060383445),(1295,34155991763778151360233489),(1296,8486186851289478258712),(1297,954875284208885897),(1298,15705161806),(1299,3579082729848245190688),(1301,1896081970556502072),(1302,1950089428668399638),(1303,4464634531777360429081),(1304,133603213631638),(1305,133605831188693),(1306,12986944727638752886809),(1307,136905573982409),(1309,16107044923),(1311,12618090910408166268998),(1313,3210026233041166532633),(1314,10551929440923711389721),(1315,1094498968359362743),(1316,86441553801710807428620317),(1317,1099011915513651410),(1318,11437373169657520111641),(1319,29319698144468883111936022),(1320,1013429226861772953),(1322,26599578080272879938953242),(1323,10551803340134145040406),(1324,133605831123122),(1325,5756068777307792465944),(1326,138552895193166),(1327,1099011914909311159),(1328,13208413754460270772294),(1329,96718234826095207838384153),(1330,1022417731398590602),(1331,136904768684225),(1332,76473745654665222677012674),(1333,100617193570454),(1334,824246153117778006),(1335,15503999174),(1336,10551947485558790660121),(1338,1121530462130938039),(1339,132506655146167),(1341,116560246309013),(1342,12987052816778052313120),(1343,75264635291046463315312792),(1344,9298276039463033012434),(1345,7600770183740147687454),(1346,29319845722928921377816598),(1347,1544765462205054998),(1348,26599578080273431238426646),(1349,157784281120800),(1350,2398328948755641090070),(1351,12987052816778924392473),(1352,106114684551321),(1354,238048629948448),(1355,194068164837408),(1357,1950088878576943126),(1358,136904768684215),(1359,111225344855148633803726895),(1361,7626800096939443895885715120914528),(1362,106115154460838),(1363,10551929453568162258970),(1364,116009685147786),(1365,136904701657304),(1366,2515308503280075497729613917339700),(1367,127008761127095),(1368,106115154444448),(1370,70126220951341723301773506),(1371,2064618),(1372,106115154436256),(1373,1445722007819452472),(1374,299615645461891771489036132384),(1375,596758433233301074223644999712),(1376,134156727500883),(1377,6899901992032109551670),(1378,7896075758342134489233),(1379,1094475876803010707),(1381,1062978718233125003),(1382,26599578134303431016529945),(1383,1058448728715903115),(1385,454634856302932895936409607748017654521874),(1386,1116992773347090489),(1387,1058448728716075162),(1388,188570606698528),(1389,10551929440373620023313),(1391,34155991687204313848217632),(1393,37782510941179012280877088),(1394,873790147065430154),(1396,1094503917571096746),(1398,1139532215182966941),(1399,1080981022584717456),(1400,8966203116541158547657),(1401,132506990485703),(1402,132506990485680),(1403,76171477315286115515269330),(1404,1094504467595583690),(1406,1139544311555875029),(1407,136129065361747254362354914641225510436870),(1408,100617260572822),(1411,8670811987841177272366),(1412,7674768884197953249416),(1413,12886425664),(1414,127008761258150),(1418,122105197422654854925770786),(1419,132506990543049),(1420,1441187618107940893),(1421,819734302320672799),(1422,8892389116999019921583),(1423,133605831155925),(1424,127558852591791),(1425,711652309310234648),(1426,1094503917571219669),(1427,37222278560231238344995998789048336520),(1428,119311374639250),(1429,132502896558225),(1430,127558852821167),(1431,1058470171071824010),(1434,12483739702),(1436,76171292834334579537576138),(1437,601709892007970333899510874306),(1438,869295894964723857),(1439,127005405601962),(1441,1661885444017373222),(1442,571996609764109550677930729494),(1443,873796744135131270),(1444,8966135548799832473746),(1446,684600475714592801),(1447,15571148995),(1449,127008761372873),(1451,279794095952418218034696757270),(1453,1008919575893114927),(1454,12953264273),(1456,927820693310398495),(1457,113260302041135),(1458,62871743471239490652143663),(1459,16913121358),(1460,16913399920),(1461,1094477526070403222),(1462,12617969311018801094687),(1463,12282364079),(1464,16913268832),(1465,138552290271310),(1466,138550679658550),(1467,16912924726),(1468,16913317990),(1469,12987070831177165439005),(1470,136905574121649),(1471,138548666392600),(1472,16913006656),(1473,113261375897744),(1474,7305658338148569120903),(1475,911186135677808726171221499951),(1476,1139547611096924190),(1477,1135039063265132714),(1478,1135043461848514738),(1479,1135039612953886896),(1482,8523328098446211088519),(1483,8523413693231168536710),(1484,1094503917571063974),(1485,8486466149785069477952),(1486,1094503917638443174),(1487,12416573610),(1488,1860043827621675046),(1489,121510397894802),(1490,12416581807),(1491,16912678936),(1493,1116976276981891161),(1494,8892375602350840627376),(1495,36574175471427282584936465),(1497,8264979100320718872634),(1498,1139543212648366256),(1501,819734302320672815),(1503,128655746097216),(1504,113259362074671),(1505,6493974575657780330632),(1506,11812593799),(1507,127005338452103),(1508,936845490254979217),(1509,8670987641421523443850),(1510,1058470170803527855),(1511,1058448728514551943),(1512,29319845718421472788291606),(1513,129205167136943),(1514,136902151110816),(1515,76171219011303095710113963),(1516,76171219011303095710113958),(1517,123709286932626),(1518,127005405601927),(1519,1013426478418247825),(1520,96768768532615),(1521,136905573728423),(1522,8265100726655300206736),(1523,12987016787981905813536),(1524,1134993975838105647),(1525,16912728094),(1526,1013431425616298014),(1527,13577348635934797389872),(1528,111225640025577860217970735),(1529,134705611301043),(1531,16241639454),(1534,12483543070),(1536,15704768542),(1537,1139543212781977630),(1538,963823652813062173),(1539,1085497268139327673),(1540,1134993974026280990),(1541,977399328988913830),(1542,1094503917571219657),(1543,16913129502),(1544,136904701657263),(1545,7896134288640320413774),(1546,138549069045790),(1547,127008761045158),(1548,15503999151),(1549,7896161342680993431751),(1550,129204428857483),(1551,1058472916629209118),(1552,15637807279),(1553,1908911),(1554,1135020366399242287),(1555,128658095595687),(1557,12987016787981637378080),(1559,1008925627905581208),(1560,11812593703),(1561,9298194954321929101383),(1562,1121530459983372438),(1563,7084252339176946802713),(1564,9298276032309361516649),(1565,1099011914909589718),(1567,1062978719843827886),(1569,1982698),(1570,711654513434615946),(1571,1121524412534620214),(1572,968375087236792473),(1573,1085491217066942625),(1574,9298276039463032807607),(1576,76171477315285562806436023),(1577,1094477526137757873),(1578,13872496542763753201720),(1579,12953444522),(1580,123615100178952994481725446),(1582,1094477526137757831),(1583,100617126535303),(1584,136903225057464),(1585,936862535504175239),(1586,123705662505007),(1587,127005942538390),(1589,106115422732318),(1591,1094501713648107550),(1592,1013416031379914905),(1593,123708011577497),(1594,100617059246230),(1595,14429143118),(1596,8486430115490425069607),(1598,85765866643483),(1600,1139547611231748280),(1604,139104932995265),(1605,963870386016215063),(1608,113255737712657),(1609,6862891406993494630427),(1610,7896044219949998620695),(1611,1008885483583037465),(1613,837756401773658159),(1614,86871083008047),(1616,188022327369750),(1617,12282355857),(1618,11437373169657520111647),(1619,15772115119),(1620,1058448729051619463),(1622,1008919576832639023),(1623,1441214007527989280),(1624,1441187618577702937),(1626,138554573168781),(1627,136904701575361),(1629,15033172027),(1631,8966135548799563972779),(1632,114359947894924),(1633,138555110088899),(1634,1099011913835569335),(1635,14362820694),(1636,15705047104),(1638,1950111969327906841),(1640,1441218407722131481),(1641,14362239062),(1642,117661972979895),(1644,767593855648708609928449155122),(1648,626471715551038917278556504230),(1651,1058472918575931567),(1652,12282355862),(1653,13208661486524703760482),(1654,1121530462734917785),(1655,1121529913650503855),(1656,123709420126225),(1657,1139539912234213546),(1658,1085496716705767594),(1659,11745443889),(1660,106114617417881),(1661,15503589551),(1662,96768768688167),(1663,117570471175457090184601610),(1664,1139543212648358064),(1665,1693488165703065656),(1666,1013430876397371481),(1667,15237276345301798739990),(1668,128658095603887),(1671,299615645461932311582263738393),(1673,117658415185998),(1676,1085495067438227601),(1677,122114716163302961300955174),(1679,9335174031210683621558),(1680,1139543212648169648),(1681,7896026205551489368087),(1682,963883579619328047),(1683,1139547611231355057),(1686,963865983540912159),(1687,1085495617529675970),(1691,1441218405574565920),(1692,37783396393906147640672288),(1693,16913186902),(1695,16913465464),(1699,134702188167317),(1700,9335174031210079502548),(1701,1445717610041507888),(1711,289712426013869455805281026054),(1713,138549068947503),(1714,1080949679992332315),(1717,279803768724178326555694850080),(1719,569517707998579937309006938246),(1720,2064443),(1721,2064570),(1723,123314123386407213708361757),(1726,1916995),(1729,15033909344),(1731,36573585126071831024295968),(1734,927843788423381039),(1736,1139547605526511646)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084754 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219211cc6d70e65 0x177c36bc74d08a6 0x98c0e382f68e3b 0x1d4615b8b63038f) (w 0x1d44607812103b5 0x48615b82db038e 0x82c10b84210ee9 0x1cc4214751856e)) (q (w 0x4841738c6b0eb7 0x1c1e2ef87068ecf 0x4841738c6b0ece 0x101c017810e8ecf) (w 0x1a7430f83f70616 0x176c3098609085a 0x2914099813100de 0x1ac4480862912d6))) (q (q (w 0x33c22984e10d76 0x1e8c39f882710aa 0x8dc000876310ea 0x1dca017c4d70946) (w 0x177c3a6886514e2 0x1c7427086bb1202 0x1d9c26784a3005e 0x1d445ea81d500f2)) (q (w 0xb9c63582370002 0x1d6a017c4d70242 0xecc461410f8e0e 0x135c27084e30d0e) (w 0x40400285ac8267 0x87414f829b015a 0xbdc0ea8d190422 0x30e2185c2b704ca)))) (q (q (q (w 0x169c2e088e70cae 0x31c37a86ed198a 0x31740fe829d0202 0x2da4451842104ee) (w 0x138435988cb0616 0x1d9c26784a31376 0x4841738c6b005e 0xadc26b82370002)) (q (w 0x6740d7872c805f 0x1c140cc87008243 0xb440e381218242 0x8dc00082b7005e) (w 0xadc36f402f89ae 0x101e16d8d728617 0xa7c14e82770b71 0xadc3a88bd5030e))) (q (q (w 0x7840ad8524830f 0x61c4518ac718ba 0x134420382b705ce 0x2ebc424402f805e) (w 0x1cec4288715109a 0x1540178b80830f 0x2c7c29f8482805f 0x210a02acc8112f6)) (q (w 0x1cc6c681e18bda 0x3dc07e85008a4b 0x16e6175802e8b5b 0x167a2edc22d0ab1) (w 0x187e2d8897b086e 0xecc0f0c1e10fdd 0x1b7e51d87fc8caf 0x1c9a376c531171d))))) (q (q (q (q (w 0x94450f46f580ca 0x295c46287628e0f 0x1d4610b851a8e3b 0x114c42f475b83fa) (w 0x177435747678e8e 0x1dd611b89f48ed3 0x29723c4c28d13f1 0x6d40714791899e)) (q (w 0x6d62f784ac81c7 0x1362256c5350cf9 0x32240f244d9857e 0x19f62da869e83cb) (w 0x2f9234fc1930df1 0x2fbc43946f98632 0x98c558479d90de 0x1eae2f68baa8f3f))) (q (q (w 0x295a3deca830f15 0xc1c2cf47bf819e 0x1c640ca873e8f83 0x65438147ff8f0a) (w 0x222652d872c9023 0x2046444818d1021 0x222e45182dd0025 0x1d1244ccca11045)) (q (w 0x239a450c85d08ae 0x261245acbef11a6 0x11443fa48cd83ea 0x19442647f18fe2) (w 0x238e45989a091a7 0x263a3adc75b131d 0x148c34148f784b2 0x1d3c0d0870491f7)))) (q (q (q (w 0x2002408c8111112 0x19438048898fe2 0x242e12c82f691fb 0x2af2490cc1d09f5) (w 0xae43bd4937856a 0x15c0eb42b9808a 0x1c3a4a0c08f0116 0x5d40454943835e)) (q (w 0x6c43994175811e 0x17cc51349678fd2 0x25ce02b808c8be7 0x78232ac65505e1) (w 0x250c39a497980e6 0x2fc0e081229287 0x6e00d877a8247 0x21543b0849f17cd))) (q (q (w 0x25f61fc85a28383 0x1d3a00fc01f1019 0x6e00d81ab033e 0x19b64a7819f0cd9) (w 0x20024cac19f1615 0x97412149a18b7a 0x274612e8b6e936b 0xd6e1ab835b0251)) (q (w 0xd9a4eecb9b1011 0x1c024f4c53d1446 0x2ff24f6c1b30362 0x179c40c4995932a) (w 0x28cc25f45e78fd2 0x1d640d4870e9033 0xfd4036467f8cfe 0x1e3c49b872c80db)))))) (q (q (q (q (q (w 0x27c60cb873a87eb 0x149a4fac2130489 0x2a724fcc3170ad6 0x16d44be4a1f8a7e) (w 0x28a61fe85a492fb 0x1e246914a3984f2 0x29060f5891e947b 0x4e609c813d0c09)) (q (w 0x1f143f18a411119 0x1f1611389ee827b 0xbb249ec26b1279 0x3c5a44a418c32) (w 0x41a529c309060e 0x273c3e74a578ace 0x29761228b8294b7 0x1c0e0cd81910e05))) (q (q (w 0x29ce3c280650e31 0x4843a08c970f0d 0x29e60cf880c8243 0x2032541c0731801) (w 0x1e12549c7190366 0x6443b14a7994f2 0x6343bd4a998f0a 0x1caa550c7590e6a)) (q (w 0x2d344064ab1832e 0x2b261568b449567 0x22ea568c197100d 0x1c3a56eccb1019a) (w 0x1c6a570c77b00ca 0x27b64f68741035a 0x2062570cae11011 0x20664d384f90726)))) (q (q (q (w 0x2802352c38d0d49 0x35ba573c38d0726 0x1e3a575c007015a 0x28345ea455d8aba) (w 0x6445584afb858a 0x2c0e15186aa9563 0x242a582c25917a9 0x66c38a490b8586)) (q (w 0x1e1a587c8090f02 0x6c40787650322 0x2d2405685a48037 0x2c4e166899e9623) (w 0x4598c0f318e9 0x258c0c24b338992 0x2cde1308af492c7 0x13025a0c56715e9))) (q (q (w 0x269c27c839315fa 0x2d36032860e9697 0x2d462f684c910cd 0x1e3a46fc31711bd) (w 0xb8a5aac7810766 0x1b6c18e4b59859a 0x2c4c5ac84bd0976 0x2cdc30746db9ae2)) (q (w 0x289c5d580650002 0x2d0412484d7059a 0x13443c288430ace 0x13d411d850e944f) (w 0x26e4350855b020e 0x1ac435a8a0f1166 0x289c4378be70a46 0x210c439880d10d6))))) (q (q (q (q (w 0x12ec18e86db0bda 0x125c5a88b59097a 0x1d8a25dcb131ae2 0xbb236dc80d0356) (w 0x159c59b4a27849e 0x13444ca8b50966f 0x203a25dc2cd0976 0x2e1a4a1c9ed1286)) (q (w 0x2f9a5a8c90f0c32 0x157c25d4b5f952e 0x2bac13e4b879ae2 0x1304209897d171f) (w 0x2c4c5a58ae71723 0x132446f8d71059a 0x3345ae873e9727 0x31f403286bd0e32))) (q (q (w 0x1e143ec81930766 0x210c433876310de 0x132424b84d10bda 0x28b25c9cb871726) (w 0xb845c94a2d9a0e 0x28ca5c9cb871ae2 0x97c35284c10d52 0x16e41ce46a98992)) (q (w 0x1aa626486a9005a 0xb42f685b910cd 0x9a45da8211048a 0x159c50084c10df2) (w 0x13246b886a915ce 0x8d415986408d53 0x32406588e100d6 0x2cc44dc80590af6)))) (q (q (q (w 0xb435e86b5141e 0xecc5f38c7d0a46 0x1e1443585b90326 0x21cc433876310de) (w 0x209c43487a31086 0x1aa45898b4b0bda 0x2e1c6b882cd092e 0xb845c984d10992)) (q (w 0x35c42af8d71170e 0xace23589548197 0xf2a235cad505e5 0xdec24a464195ce) (w 0x17bc5a584c110d6 0x26e42a187a310d2 0x137c35988cb0d6a 0x219c24b88430766))) (q (q (w 0x2c4c320886f05c2 0x12ec2f688730566 0x32c20c84491ae2 0xca409c8164892b) (w 0x1a2c30686ad017a 0x8d445386cf0da2 0x26e429086a1141e 0x1ad464086331322)) (q (w 0x2f9c16286bb0d62 0x2d64644886f0766 0x1cfc3b1886b034a 0x21a43d1884310ce) (w 0x13041bd85ed104e 0x10642f784971696 0x12542388d7108da 0x2bb458985430196))))))) (q (q (q (q (q (q (w 0x35c4065849508de 0xc5426484be8197 0x24c06541398626 0x68c3a740cb859a) (w 0xca65508ab10e5a 0x2072236ccc116c5 0x130a237c7730322 0x3f450c44958992)) (q (w 0x130e0aa85008977 0x33140fe84411431 0x5360fc814c8d17 0x1cec0d8890314c5) (w 0x2114404884d0faa 0x130e0ab84c28d53 0xa6a2aec55d1351 0x1ab613b82bf03fa))) (q (q (w 0x2f9a481c9ff09c5 0x1cc3dd49a9926a 0x2a86113801093ff 0x2ac61c98387130d) (w 0x1e540cf8cf7141d 0x2da440e88811872 0x315c26887910bbe 0x8a42648819136a)) (q (w 0x2c4e6b98ab7092e 0x2fa250bc2ab142d 0xb426887910bbe 0x3312589cb1316b3) (w 0xb25c3c413083e 0x1254268817708da 0x2e1c25f8395071a 0x22340f587e288db)))) (q (q (q (w 0x107e20f8a0a9727 0x2ac45cdc4bf01a2 0x2e6c5588b589753 0x132455b8b131ae6) (w 0x26d611489b49627 0x33f25acc84313fe 0x1eec1248a170452 0x2f9c6b58adf0d66)) (q (w 0x2d6443783b30a46 0x21ac268878514f2 0xaac264881910ce 0x210c55b8497101a) (w 0x21cc3ec80cb0fe6 0x1fcc24a82db1626 0x27fa24acb130196 0x13443c284c91752))) (q (q (w 0x1fcc4218ab7092a 0x11b224ac0cb1626 0x2e1c26484bf1562 0x2adc06587f3092a) (w 0xaa4666446d9626 0x11c427087330d76 0x1d5c0d584970892 0x2d7c3fe44958fea)) (q (w 0x1fbc24b8ae7097f 0x32c3fa87570356 0x25f420c8b8e9033 0x2d2c40c84c10826) (w 0x267c264846d11be 0x20043e687e90556 0x2cdc00044138196 0x13841da82390e1a))))) (q (q (q (q (w 0xbcc33b893509c6 0x20663fa8b410492 0x13443bc819f097e 0x1fa4155841315da) (w 0x267c3f7846d092e 0x13243fa88010f9a 0x19045c844138196 0x11b45a588df15ce)) (q (w 0x346a25fc4c9133e 0x8ec06a88b30c22 0x283c358806b00e2 0xecc2918be70d7a) (w 0x4dc0c984bf0ffa 0x2d2c3fc84d10ef2 0x11b42c784970eae 0x1fac3f787f30f36))) (q (q (w 0x20043e6899f0a86 0xb8406584c90fea 0x282a209c46d0826 0x12563f485b1092a) (w 0x125425fca3715d9 0x59224ac5b10f9a 0x1814306813f017a 0x229c0f686cf0da2)) (q (w 0x283c341850f046a 0x2ec1628c810a42 0x1ac40d286331166 0x137c399837b0d76) (w 0x282c224847101a2 0x1e6c2f784970eae 0x16c43f587f70fe6 0x1ff41d987f909ea)))) (q (q (q (w 0x125417087f51912 0x150c209813b1a3e 0x1fbc3e684c9133e 0x19ca05ec46d0196) (w 0x33434f413f8c4a 0x8d639d868702cb 0x1ac03880d50c25 0x116422f81850d0a)) (q (w 0x1e3443c88b7026e 0x17a433787a51106 0x1a9455f824905e6 0xaac1bd838d0726) (w 0x36c06a8afe8827 0x24d40c283af09c6 0x4dc3378677116e 0x220c3c6887905de))) (q (q (w 0x130420085e90f4a 0x125c6be84d10826 0x2efc29787e10556 0x289426484d10036) (w 0xed41338718875f 0xbcc33b893509c6 0x104e24b86a50492 0x2eac38c8b2b0001)) (q (w 0x138c27081e7076a 0x19dc0b08935123e 0x9ac43988670cde 0x104c260897d05de) (w 0x21cc40688670556 0x134400d8a25075e 0xebe264846d092e 0xefc2f48b5f1125)))))) (q (q (q (q (q (w 0x6c5df852f0556 0x219c1558b5e877f 0x6c439880d10de 0xebc2688a25077e) (w 0xebe4a284c9092e 0x17a43b581ab1029 0x11b42648b4a877f 0x116650b86728827)) (q (w 0x148c3ea8c79121e 0x69c382445f9092 0x7ac50b44958e9e 0x21dc45e867309bf) (w 0x18161558d6b121e 0x1be41bb82611839 0x18362b38a01130e 0x241c0f386c7123d))) (q (q (w 0x9ac306884d0a46 0x1304519897d09ea 0x1e0411a80011562 0x21443af87d51092) (w 0x8d626888451086 0x8741bb804b010d 0x45da855503ae 0x25f4306826705a6)) (q (w 0x2b9c50084c10df2 0x12e23684d10ace 0x3362306ccf705e5 0xaac306866f02c2) (w 0x96c12146138452 0x184c3c980650e4e 0x2ac4260897d04d6 0x184e268846d0452)))) (q (q (q (w 0x1e3c46181650e8d 0x596437876d10f6 0x5943028d6b10fd 0x184c0168001139e) (w 0x2c1a0b2c4d1092e 0x148c50780730492 0x1f6c3ef87e30eee 0x8d402581650fca)) (q (w 0x2f4236849709a2 0x59626483af0826 0x59411ac4d10035 0x277c3d841658992) (w 0x148c507824900e6 0x1344025877b102e 0x206c4098809092e 0x2f40b28235101e))) (q (q (w 0x12e26483af0826 0x5963ed819f0eed 0x8d651284d11505 0x12a1d7c26716c5) (w 0x12e23680bd05be 0x1dda0c3c1871089 0xb7402544139636 0x1542025c46d017a)) (q (w 0x2bf426083870726 0x184e1098d268c0b 0x240a20fc419083d 0x18ce3ba872f12de) (w 0x1a1629d8c071901 0x1aa404886330c2d 0x320422482130432 0xb42d885351416))))) (q (q (q (q (w 0x167c27d814d03ae 0x1a1450584330872 0x1304300838d072a 0x13442d88497083e) (w 0x11c4505438d8992 0x11b402585b1071a 0x282c219892c871b 0x18041c3855505a6)) (q (w 0xfcc26485b10982 0x12c2d880bd071a 0x11b405e82dd08da 0x12e23680bd05be) (w 0x2f627d8a1114bd 0x11b405e85ff0d15 0x2e8205ec04b133e 0x1484341438d8476))) (q (q (w 0x23642ad87fd0472 0xcc44d38af11666 0x13243fa87ef0096 0x167422343958196) (w 0xad439980f31892 0x190457981070546 0x11b424b85671032 0x67c40087ef0096)) (q (w 0x13243fa84d10ef2 0x13d467540f38196 0x1a84016855b020e 0x22cc4dc8249049e) (w 0x148c35886b5141e 0x1fe407987fd17ce 0xb8c25e8aed072a 0x13443fa8779033e)))) (q (q (q (w 0x1fbc40087e90992 0x2f423680cb092e 0x8b42d68a3081e7 0x13041c983870aaa) (w 0x11b40258b870c0a 0x2f407982df0992 0x97c5b740bd88da 0x143c1248c3081e7)) (q (w 0x1ff41d985230b02 0x2d2c27a87f901e6 0x1ac445987ef0c0a 0x8e427086b51372) (w 0xb459887330332 0x1de41758801005e 0x1fec26487f509a2 0x2f423687f30bd2))) (q (q (w 0xb8424b80cb0096 0x111a079c0bd08da 0xb740794387890e 0x12fa05ec46d017a) (w 0x11b405e82e30b62 0x25ec21b829c81e7 0x16c413b8cc5057e 0x187c49085ac8727)) (q (w 0xb461a88f704b2 0x29d415987f50b72 0x16c41c980f30576 0x32c236804b017a) (w 0x4e42ff859e8097 0x12e0258309060e 0x4205ec7030929 0x32e15086e501ee)))))))) (q (q (q (q (q (q (q (w 0x299a079c9f50059 0xc243e040f78a76 0xace54d86ca8273 0xaee6458a3d0eed) (w 0x324a1c9c4690d4d 0x1c621cac185118a 0x234c39143f39922 0x16dc1098bac883f)) (q (w 0x145434a8ade88d3 0x126c271446d8a42 0x133c57544958756 0x140058100897b) (w 0x101404f89c4897f 0x243c09f8110813f 0x44404a8184827f 0x5c404440958192))) (q (q (w 0x5c60ad8ace8193 0x14ca260cca70059 0xad454545158766 0xa2c1dc8aac8a67) (w 0x138429485f30816 0x24d42e385c509ca 0x4fc33986771196 0x4fe12782b5121e)) (q (w 0x102e2d7865f04e5 0x14a60e78a5109e5 0xf440838d0109f9 0x226c2b38d2107ae) (w 0x924126824f0e4a 0x1d221ebcc431146 0x133c000886104da 0x6c43e3863d10fa)))) (q (q (q (w 0x16be26b80010e92 0x16de2738a1f12a9 0xb622f9c96b0859 0xeb216cc2750156) (w 0x181621683ad8b4e 0x203a30fc2bf0539 0x3184241402f805e 0x97410980010bae)) (q (w 0x3ca319c53b0b0e 0x147443b40f380e6 0x162a31ec31f064e 0x94a320c53b16fa) (w 0x9c6138865f826a 0x175a342c31f1511 0x11a629d85d108d2 0x11a623484e714d1))) (q (q (w 0x17da2e8cd2f0d85 0x14ec2c2858709da 0x3c2bb88208bef 0x10b22bbc009001a) (w 0xe4e0f580d30726 0x1a2e39a80d30f9d 0x175a34acad514b5 0x1fca352c53b0daa)) (q (w 0x2b721cac71d072a 0x203c3ed87411356 0x15441c281068d7b 0x4ec13b81e08d87) (w 0x257a363c5b10b42 0x27aa367c0cd032e 0x13f2368ca250d8e 0x1b1a368c6d10abe))))) (q (q (q (q (w 0x1b4451289eb09f2 0x1a467f81848d8f 0x65c56e46d18322 0x1b9616f875e8dab) (w 0x132c51247038322 0x1b8c0c88a948e3b 0x202416f857b0ebe 0x156c42482dd0a46)) (q (w 0x179442786c5020a 0x86c5b3871d03c2 0x210c42683a90546 0x214418c84cd0f02) (w 0x21222bdc4cb0992 0x115c28e802d157a 0x1cec19f8245032e 0x87c40480370066))) (q (q (w 0xce3c0884105ee 0x414210870308bd 0x78451285e5109e 0x98c12d8809005a) (w 0x21342788b670066 0xc6426687811086 0x132c264885115de 0x26bc3af40338af6)) (q (w 0x65c0c8873b08bf 0x1cec09b845e8e07 0x1f5406f88bf12c6 0x2b7c12787b703ea) (w 0x1c0c0f388490a46 0x22b43ea445f841e 0x117c0fc81fd005a 0x82c17b88090e06)))) (q (q (q (w 0xcc3c081e7041e 0x13b427883a9099a 0x21444208843109a 0xce2bd84cb0992) (w 0x179435f8421109d 0x210c131880903c2 0xad439d445f8996 0x87c40480370e3b)) (q (w 0x2144278845f05ee 0x3314427445f8996 0x105c21181e10bca 0x1afc15a873b025a) (w 0x82c17b88090e4b 0x13c4019845f041e 0x2144577884309da 0x210a019c57b0996))) (q (q (w 0xbdc40488510e4a 0x15ec019821d042e 0x117e26584f109da 0x1eda392c24f15bd) (w 0x1c0c22f8725048a 0x87410b82f71012 0x15ec01985210422 0x213427684f10752)) (q (w 0xce26584cd0f02 0x117e55a83550a31 0x15ee4a684f91449 0x2b7a381c4cb1086) (w 0x2c3c404846d0d7e 0xbdc5ee80271152 0x85c225833f17be 0x14841af8a6f0066)))))) (q (q (q (q (q (w 0x1334264870308be 0xea4265884d1042 0xcc27b435f89e2 0x17943618853109e) (w 0x13244218a250bbe 0x8a431b446d8996 0xbdc2658843173e 0xd7c23684fb09e2)) (q (w 0x1b64471824489ef 0x13dc40482570b02 0xd7c42485230752 0x11b427a8851109a) (w 0xbca27bc4cb0e2a 0x10844048b0f0d7e 0x8a44298b9f05ba 0x143c0f085df03ce))) (q (q (w 0x1b8c36c86791166 0x133427b82490b02 0x212429183a91086 0x13d42658851109a) (w 0xd7c23684fd09f6 0xd7e26584cd1706 0x20841af803317bd 0x277c3db40338996)) (q (w 0xd7e16e8809049e 0x78451285df10a6 0x11b612484cb1086 0x13de421857b0895) (w 0x1d7c33788b714e1 0x73c0e482f30e76 0x132c27b41c98316 0x15ee0e982f689ef)))) (q (q (q (w 0x269c25885fb0d81 0x17ee27c84c90996 0x306c1c482d30b49 0x303459d8b2514de) (w 0x213c27c85fb09e6 0x28942ef85e510a6 0x210c41084c903c2 0x18de26588490066)) (q (w 0x73c0e4c71d0391 0x13dc2bd88090c6e 0x1e0426488411086 0x21342368851099a) (w 0x202227bc4cb1092 0x7260e981cf0392 0x17ec279821703dd 0x28942ef84f910a6))) (q (q (w 0x132c42188210992 0x12e442946378066 0x210c31b894c8e07 0x72426588490996) (w 0x1e04428884d08da 0x210c2648841099a 0x1cea0e4c4f70996 0x25543af84c714e2)) (q (w 0x210c41084e70972 0x132c3c084c91082 0x2c643af44c7899a 0x13de16e82df1012) (w 0x19e40f085df10a6 0x72429185810dc6 0x1e04421884d08da 0x7262658851099a))))) (q (q (q (q (w 0x1cec10e821b0a89 0x21044218a71098e 0xcc26687810992 0x1d7c25884eb09ce) (w 0xd7a236c4cb0972 0x19bc51284f70492 0x1794427846d116e 0x13343c08843109a)) (q (w 0x210c5b985090996 0x17ec512435f8996 0x21245b385e5109e 0x132c421882106be) (w 0x1f521afc4cb03c2 0x33c06f873b16d6 0x1afc404446d818e 0x169c66282dd098f))) (q (q (w 0x25ac37585c70b82 0x177c429846d085e 0xd2c1a6834903c2 0xfa442884cd0f02) (w 0x132442083f1109e 0x1baa1a5c4cb1086 0x148c47388b5071a 0x169c27a84f91092)) (q (w 0x1b921a6ccc5148e 0x1bcc1c6c90114e2 0x1f5415685a7140e 0x290a2e0c8510e76) (w 0xb741358809032e 0xd343ea85c10b46 0x78451285df10a6 0xe04294873b08ae)))) (q (q (q (w 0x213c1a583c306f6 0x135c1f483f107d6 0x210c40f88471042 0x214426687811082) (w 0xd2e03c84cb0992 0xb7440481970c5d 0x115c1568b6d12d6 0x25ac35f898a869b)) (q (w 0x169c16e8b6d1012 0x14a427989f90892 0x1f541a6873b039e 0x13343c088411042) (w 0x28940f084c910a2 0x132c42185df10a6 0x27041b98554869b 0x47c210861b0416))) (q (q (w 0x2c04279856b023a 0x132c41081cf0a52 0xe34353411d84ee 0x47439d8457085a) (w 0x214c427846d069a 0x78451285df0bca 0x13343c088411086 0x47626584c910a2)) (q (w 0x47e22b80cf0859 0x7241af834b0239 0x47601984cb109a 0x7842f2846d109d) (w 0xd2e21681c99086 0xb7427b82571011 0x7842ef8853069b 0x1e0442186a70cf2))))))) (q (q (q (q (q (q (w 0x21041a584cb099a 0x1c5426484cd0f02 0x19bc27b434b8996 0x7260e48185116e) (w 0x4dc264818b1082 0x1e0442181c50ebe 0x7444048257099a 0x13cc0f08b730996)) (q (w 0x1c54421834b0892 0x4dc0e4434b8996 0x210c5b984b90ebe 0x132426687811082) (w 0x177c38141c98996 0x95c0e4435f8ebe 0x2dca0e4c4cb03c2 0x210c0e4880905ba))) (q (q (w 0x72626581e10e2a 0xd2c0e4818f06bd 0x1c5426687811086 0x132c0f041c98996) (w 0x210c16f8b728697 0x19bc1a6435f8996 0x214c2368185116e 0x1d7c0c781370bbe)) (q (w 0xfc4427834b06be 0x210c426873b0392 0x132426687811082 0x132c08e87150066) (w 0x13e447388488067 0x7266628a470b4e 0xab42d1826b04a5 0x214c0e487d50b82)))) (q (q (q (w 0x28942ef88cb109e 0x2b3431c83e907e2 0x42c421813714e2 0x7260f0885108ae) (w 0x7840e4835f0ebd 0x47438a8033032a 0x13343c08841109a 0x241a019c4cb0992)) (q (w 0x98c2bd411d83f2 0xd360cb8a448393 0x265c1afc9f91405 0x28942ef88530b62) (w 0xcc26588431042 0xe062658843129a 0x2a521c6c4cb13d5 0xd7c4bd43c3832e))) (q (q (w 0x28942ef88530b62 0xcc26588431042 0x17521f5c4cb13d6 0x1b1c5b9435f86be) (w 0xfac2e784cb1086 0x20ca1c0c3810066 0x90c00143eb8bd2 0xa7c3cb85d687e3)) (q (w 0x13de1e8858888db 0x1e0a2bdc4e310ad 0x6442e0c857099a 0x8a42b8461b8356) (w 0x844048823f072e 0x186c3b082df006e 0x16240c58a911016 0x2a42317c2610b16))))) (q (q (q (q (w 0x2b940c4463784c2 0x54c4d680e3048a 0x6ac0cf87610f06 0xf7c42b86371016) (w 0x62c4128cc70c5e 0x65c2e0462f84c2 0x86c5eb46378362 0x202c16e82f7173e)) (q (w 0x1cf4130818b0c6e 0x1702317ccc70c5e 0xb0c39e81a5031a 0x170617b82db0ec2) (w 0x1afe663818b04d2 0x18de35f86371015 0x202a363c4cd0001 0x1afe35f861b8c36))) (q (q (w 0xe5c01c84b30a51 0xf7c2c4808d011e 0x1cf435f87610002 0x18bc0c588250c6e) (w 0x1cc1c0462f84ce 0x331c13185c08c6f 0x186e30d85c18316 0x1afe273847514a1)) (q (w 0x123a23ac4b708e9 0x5fc25984e904b6 0x834096448f904a 0x14a412d807f048a) (w 0x209435f848f02fa 0x1cf449880bf08ea 0x202c2668783032e 0x62c30d87610b82)))) (q (q (q (w 0x13343c183811a5a 0x84c096407f8c5e 0x12cc274803912e6 0x62c41286bf02fe) (w 0x1d8402b81970e7a 0x202c26687830c36 0x1ba44b940398b82 0x15c01c80c117be)) (q (w 0x1d840c5882500fe 0x1e0c0cb873d0c36 0xe62e0880b099a 0x2f7c01c80310da5) (w 0x1e0c0cb873d0182 0x1d842e0880b099a 0x14a203fc8250c36 0x2f7c03f805b02f2))) (q (q (w 0x186c3b088250182 0x13343c181970e7a 0x3ca03fc5c11016 0x2fe0968125004a) (w 0xe4018807f0d7e 0x1e0c0cb83810e7a 0x18bc0c58825099a 0x186c3b085c11016)) (q (w 0x62c27680be8073 0x1cf4018862f0702 0x202c0a98783032e 0x186c3b08039054a) (w 0x14a203fc5c1198e 0x62c412807f044a 0x1e0c0cb873d0062 0xe4152880b02a6)))))) (q (q (q (q (q (w 0x1704663861b0ec2 0x1fc27480c880ff 0x65c39e80310316 0xa9440581530f06) (w 0x331c30d87610072 0x2f7c044407f8b82 0xc403f80c102d6 0x54c3c181970e7a)) (q (w 0x62c4128039054a 0x1d842e0880b198e 0x1f1449840398c36 0x54c0c480e301d2) (w 0x67c39e87830d8e 0x1d8401c88570362 0x1704663880b0c36 0x33e400040398316))) (q (q (w 0x6a430a880b0ec2 0xe438b88570366 0xe4678871680ff 0x3bc499403980fe) (w 0x1274270407f806a 0x326298858a817f 0x171c179857909c9 0x22dc465866f0d62)) (q (w 0xb7c3b0416b8c72 0x5fe24e849f10ca 0x265c32084490d6d 0x120a152c0390b62) (w 0xd5c26584758002 0x2094555851903de 0x27d464043578a6a 0x14d40fc85dd10ca)))) (q (q (q (w 0x8a45c5448f90ba 0x123c27c8d1f093b 0xd5a247c575198e 0x254c27c85570b66) (w 0x7440004357891e 0x123e16e880a83a3 0x219435d8679121e 0x26ec1d985df09ca)) (q (w 0x210442a88570002 0x1ee401c84d3099a 0x170616e8d3a8a33 0x26ec39e82bb027d) (w 0x208c42c88570002 0x4fe01c87b910c6 0x202c09f80730065 0x163c28c87830b82))) (q (q (w 0x1ee466383570aea 0x1cf40e883cc8067 0x1f5c0198971055a 0x254c27c835710c6) (w 0x7e43a88b3e8067 0x13e40198229027f 0x2fba019ccc712a6 0x285c4dc81e70482)) (q (w 0x148c30686730cea 0xb74431880b12e2 0x154c5c5855b0276 0x331c3eb80390452) (w 0x254c019885b0aea 0x13ec105890683a3 0x90c663803303a2 0x331c0e884fb0452))))) (q (q (q (q (w 0x93c36741d18066 0x202c16e83428483 0x442a873d0482 0x331c3c180730702) (w 0xd0e3dc85750fae 0xe4154817f1ad5 0x5fc2c1880a82ff 0x4033873d0e2e)) (q (w 0x1334420885510ae 0x331c1a187b909a6 0x5fe3dc87d703d6 0x77414781e304e5) (w 0x243c33788db02c2 0xa244bd41dd849e 0x194c32e81dc83c7 0x19c265884083bb))) (q (q (w 0xcc1dd42738e2e 0x5fe0bf834390b6 0x1ee21abc3c109c5 0x30143b0427384e6) (w 0x9cc42b835705be 0x19dc49a8cc70e2e 0x1ee40bf82a3121e 0x70403a42738072)) (q (w 0x264305862105be 0xa4c1478043002e 0x1e841a181eb047a 0x236c12787d71046) (w 0x19dc49a866f02c2 0x1ee40bf82a3121e 0x60413980790072 0x133442b4017998e)))) (q (q (q (w 0x17a40ee4017802e 0x35442a85110bca 0x208c3d081eb0526 0x58466382cd0fae) (w 0x5fc151890f0cde 0x2182021c0390f72 0x10c42d85e50066 0x123c42a80170f06)) (q (w 0x183200bcd3b198e 0x74443040338452 0xd5a00bccd3002e 0xa242ec4043926a) (w 0x92429088d080eb 0x19ca03cc5890b0a 0xb746634099938e 0x282c233864082ff))) (q (q (w 0x215c54b82a48383 0x14ec64084690546 0x7464058039104a 0x217c0eec9e112a5) (w 0x149c2bd4273802e 0x18042c48af50752 0x19dc49a8273092e 0x20940e8897105de)) (q (w 0x5fc40583bb0072 0x74600b885f04ba 0x25c42c3809905dd 0x169c2d885fd10c6) (w 0x217c01c825d03a2 0x5fc40583bb002e 0xf1c2328d248133 0xe441285fd00f2))))))))) (q (q (q (q (q (q (q (q (w 0x16d443189710b4e 0xeec00b885f0b62 0x2643dc817f1016 0x42a3873c80f3) (w 0xf6458b41d190ae 0x125c30081d10a4e 0x5c42f81dd104a 0x215a0e8c17f1016)) (q (w 0x218c29d82a508d2 0xbbc33b893503a2 0x5fc4058039104a 0x74600b885f0776) (w 0x744151824b12e1 0xeec00b885f00f2 0x163200bc09902fe 0x5c69d407988ca))) (q (q (w 0x266177880c802f 0x2b4a0bfc45309c9 0x2304215830d07de 0x17b42f5899112d6) (w 0x74619384e50d62 0x291a0eec4f9165d 0x10841018aa909f6 0x2032125c2270452)) (q (w 0x129c3c242739532 0x1fa2152ca3f085e 0x262186c8010556 0x52c3fe409984e6) (w 0x114407434390de 0xd5e127823c808b 0xf9a1ddc3cb0ca1 0x100c1fb43cd86ba)))) (q (q (q (w 0x2a7a1ecc42f0862 0xd7404543e78c32 0x15621f7c31d1446 0x279a201c3750456) (w 0xaa44b18469859e 0xe14584448f819a 0xf9e1f38cae870b 0x14466908217124d)) (q (w 0xe3228cc2391855 0x329c621452780e6 0xb7444a45598026 0x13342938bf68af7) (w 0x149c65387c68a4f 0x1dba293cc430026 0x14441d482df1272 0x21c462188a30026))) (q (q (w 0xb41eb852710fa 0x5ec4f545898ab2 0xf5c4c0417b8766 0x21f21ebc559005a) (w 0x162444d852702f6 0x127c0d583d709c6 0x228c00982df0ede 0x5ee293887d10e2)) (q (w 0x5ec2ac85af10e1 0x4c2bd852710fa 0x1184467417b9146 0x17f403a879c87af) (w 0x149e266886680eb 0x5fc42a457b9566 0x19ec26888670766 0xbc433b8935099a))))) (q (q (q (q (w 0x16260c085e5049e 0x13f438c82671a01 0x37433d86c300ce 0x1564016817b0bca) (w 0x228c62185110ace 0xfb42bd858910de 0xb40bd85e50d8e 0xb7444a81810ab2)) (q (w 0x1b8206ec8a30026 0x19bc2ca857b92d6 0x28222c4ca6313ca 0x3344f2458d8a46) (w 0x2fdc2ac80028b5f 0x24ac25345c181ba 0x164c2ad82950f3a 0x8844ed855307da))) (q (q (w 0x242427e86cf0a26 0x1564016850903d6 0x85c10987d917ee 0x19bc459816111b6) (w 0x2a6417886751372 0x179400988a305be 0x225412480dd02f6 0x21ca2c9cc431116)) (q (w 0x17661f682ab13fa 0x11242ca8a430c6a 0xcdc06f82a50862 0xc7c2c9886b123a) (w 0x25ac0b087d917ee 0xb7c54c82f10cde 0x5ec2f280131146 0x222c44a824901ba)))) (q (q (q (w 0x1d2152c5c113d6 0x33cc4ed85530ab6 0x2424367822107da 0x147427e886b03d6) (w 0x26e42e089eb054a 0xbc4337867511b6 0x2a6410982170416 0x228c009824905be)) (q (w 0x156401688291886 0x222c44a80dd17ee 0x1d60bd85e50fb2 0x2152c4cb0001) (w 0x1cc4ab43378ab2 0xb406e8bf7066e 0xcde0bd85e50ab2 0x1cc437827f13d5))) (q (q (w 0x1c6419b83ed0482 0x2fdc62188a300c6 0x1d4445889501ba 0x1f642ac802d03d6) (w 0x1b42120c17b0bca 0x12ac037864518b2 0xd4445b87631aee 0x243c56f866f05be)) (q (w 0x93c3d1882710d2 0xaa42ec427f8812 0xb4451801304fe 0x29e444a8bf70ab2) (w 0x5ec2f2888b01ba 0x19e4657427f8892 0x9fc27186bb0957 0x1564016889510d6)))))) (q (q (q (q (q (w 0x179444580dd14f2 0x129c2c4427f82f6 0x463b83ed10aa 0x2fdc2ac802d0766) (w 0x29e426b87d9112a 0x5ec2f2888b01ba 0x298c00083ec8b13 0x9fc27286bb0cf2)) (q (w 0x37426b8a790b12 0x1564016888b112a 0x5ec2f287d90482 0x2fdc2ba863684ff) (w 0x219c2ac802d01ba 0x9fe0bd85e504fe 0x21ac13f8d0110dd 0x179462188a30482))) (q (q (w 0x250203ac07502f6 0x86c28e81db0746 0x319c0fe82130432 0xdd42ed84cb09fa) (w 0x1564016817b0bca 0x2fdc19b801300ea 0x76e621888b01ba 0x165c10c8b951291)) (q (w 0x2522120c1fd18ce 0x187c14f827503f6 0x9044354275857e 0x65c13a8873126e) (w 0x31dc433885508a6 0x1d40bd85e50996 0x2fdc19b83ed0026 0xb4445889501ba)))) (q (q (q (w 0x17044f581db0ab2 0x10b425586a68027 0x13941bf83bd00da 0x260422980c7146a) (w 0x93c3d1882710d2 0x17940cb84cb10ce 0x31dc42a806f00d2 0x17942e089eb0026)) (q (w 0xfb42ac802d02f6 0x225406e8bf7066e 0x1a044f540139116 0xb403180730e32) (w 0x159c06e8bf70ab2 0x5ec2f2801310de 0x1e1a009c8a31886 0x9dc009406d8d06))) (q (q (w 0x3764de86c280eb 0x1e2c43b81990e85 0x1e1c0cb804482f7 0x1d0a022c2b90e82) (w 0x1e2c42d887704da 0x114c38041db90d6 0x34414481008483 0x9fe3b3887a84eb)) (q (w 0x2072036c06d0f1d 0x1e1a19bc89f049e 0xedc43d43bd9812 0xef42ae43b792de) (w 0x1e043c3877b0f2a 0x133c08043ed8f1e 0x8b45c544fd8002 0xb42dc8b708ab3))))) (q (q (q (q (w 0x1d414d81f505ba 0x133c025455d856e 0x16262688d128097 0x360a2c9c8e10e65) (w 0x26cc01685b90aba 0xa9e153870e8b2b 0x31c17788bb0f25 0x108450c82a3057e)) (q (w 0x16e62cc82a08b2f 0x114c2e0c0d3085d 0x10f621e899c8bb3 0x15741a5c34b0b29) (w 0xe342ae45e58702 0x312c552438d8696 0x17942ae82650616 0xc2e1a5838d04ee))) (q (q (w 0xd2e01480271431 0x256a1c6c9f10f01 0x115c217455d88ae 0x206c50387348bcb) (w 0x22dc465866f05de 0xeb408f45eb8c72 0x183612e8cfa8c17 0x30c230ac46516c5)) (q (w 0x1144270461984b6 0x1886130858a8c37 0x1c82317c0750535 0x93c126889300f2) (w 0xafc31740799066 0x2284216464183f6 0x4dc0c2465190ba 0x1944268886d0f1a)))) (q (q (q (w 0xbbc33788b712d6 0x2adc16f876b0346 0x108415182bd0e8a 0x31c35681fd112e) (w 0xfa440a8c431462 0x1976220814e8ca7 0x13ec37b800b1462 0x194e16b86531886)) (q (w 0x191430484a10175 0x118c32686430c62 0x640f9867108ba 0x68c32a82f312b6) (w 0x17f42da876b00f2 0x2adc436874505be 0xa8c15e82130436 0x1ab40fe88970842))) (q (q (w 0x291c2d384fb0a12 0x310c40a8653198a 0x20c43d28883051a 0x1bdc01f8221005a) (w 0xb7455b407985ae 0x3e4357407980f2 0x22dc0c2878d02b6 0x31c16c82ef0cde)) (q (w 0x8343a28a190346 0x286c09782a3057a 0x197452340bb9886 0x7f416c815b89f6) (w 0x1dac05d8421053a 0x2adc16e82df102a 0x108203ccc4300f2 0x2e7c03c8c4303ea))))))) (q (q (q (q (q (q (w 0x194205dc07905ae 0x169c4b58cc507d2 0x2284177895b0cde 0x205444b8745032e) (w 0xafc15e878d0196 0x181c151820d056e 0x286c06382270496 0x310c03c80bb1462)) (q (w 0x8c416c40799066 0x291c27d85010406 0x310a05dcc431552 0x2ec005815b13b2) (w 0x310c62e8421053a 0x20341398a8c8177 0x2adc16e80cb8f0a 0x4bc16689831296))) (q (q (w 0x17ac305881a82b7 0xbbc39a880b057e 0x18e445b89650cde 0x17120f9c2a3030a) (w 0x115c4b588cb0c0a 0xbbc3c9866f0ce6 0x1cb43c1877b057e 0xa8c16e832903e6)) (q (w 0xbbc15b881c8463 0x63452288b70cde 0x1b343b988650e9a 0x1e42ee8c430462) (w 0x2ada118c0bb0546 0x3bc07c823105be 0x286c097815b01fa 0xa8c03c85e91886)))) (q (q (q (w 0x27d207cc0c70176 0x1c620adc0bb052e 0x18c10982191382 0x56c01686f70f0a) (w 0x2ec03c85e903ae 0xb7c16e80f905ae 0x2894079878481f3 0x1e42f480f90996)) (q (w 0x157207cc0bb052e 0x1bec40688730346 0xb742d3876310aa 0x17cc337415b85be) (w 0x21cc0d182ef08ae 0x1d8c42a86fb101a 0x56c66283e903af 0xb7416f80f901f6))) (q (q (w 0x31c15180790bd2 0x2ec62182bd057e 0x83450c4079956e 0x1e662180790176) (w 0x65c05dcad90859 0x243c01640f9819e 0x1e603c899e81f7 0x1d643bd818f0e1d)) (q (w 0xefc36d40bd817a 0x267a0c7c99f05be 0x13343c6423185be 0x2054118876b0322) (w 0x9ca118c18f073a 0x8c42f482df099a 0xb744cf818f073a 0x167a0c7cab7133e))))) (q (q (q (q (w 0x12c61d42318b62 0xa5e18d867c8497 0x13f215bc18d0f7d 0x2d3c0f742d78996) (w 0x79616281e483df 0x12f21dfcb4f08bd 0x66413640b5816a 0x117618c89e884db)) (q (w 0x18ca22fc2eb16a1 0xbfc04f44638bee 0x5ee0bd81da813f 0xb5a0edc0270879) (w 0xf7422e42d789a6 0x10b42b185c487bb 0x281c2d385a2887b 0x310c328874507d2))) (q (q (w 0x357a22ec897084e 0x329431a85c50032 0x266c43540198082 0xc7c19389190912) (w 0x1b842ec8c2b09c2 0x19bc33b896b126a 0x332422982a905de 0x25141ce8a250df6)) (q (w 0x1e416e84cd09a6 0x102a250cab7031e 0xa44143840f012e 0x34c15689d30222) (w 0x1a9c334862908ae 0x1aba04bc96b0dd6 0x2ca4505440b8bd2 0x1174207c5b10b46)))) (q (q (q (w 0x19bc339896b1196 0xb7466482a905de 0x109c55b818f1886 0x1bec03c894501a6) (w 0x75a22ec1590bd2 0xb7c621815b1582 0x1bec66482a9156e 0xb742078079128a)) (q (w 0x2adc621815908ba 0x1e44a280d3084e 0xa1449441598df6 0xa4c44c80210142) (w 0x1894217842d0222 0x77c229816112d6 0x290c1ce866f0ce6 0x332426682a905de))) (q (q (w 0x56437b803f05ba 0x1e437d894501a6 0x2adc0c78c430b1e 0xfe25082cd084e) (w 0x14bc22889351855 0xbc464089190cee 0x924109825d042e 0x56655b818f1886)) (q (w 0x139429086ff1231 0x232c49a89151856 0x114417786730cee 0x14d427d415b8556) (w 0x2624164808283af 0x33240ac815b0a5e 0x134c1ce8a2505ba 0x2adc0c78c43099a)))))) (q (q (q (q (q (w 0x1b1c03c8945007e 0x22fa01fc99f007e 0x2ada041c1eb0a46 0x114446741598aca) (w 0xa1618b848482b7 0x3e21f5c3eb1051 0x157c62140f988ae 0x103e224852f156e)) (q (w 0x1a9c33c82ef1991 0xa8c16482bb085a 0x262427d85351902 0x310c1f4840f0a5e) (w 0x109c55b818f00f2 0x14ba207c159007e 0x2adc621840f125a 0x117601a802a881f))) (q (q (w 0x1e1a242c9e30eed 0x7c208bc77b022e 0x3294218864f064e 0x2740b0896b0c22) (w 0xbbc4f3866f03be 0x1cc553804100e2 0x2a5c615409d81be 0x29241558a8a83bf)) (q (w 0x7c416f876a83e3 0x25144cf8ab7031e 0x103c0ac8cc900f2 0x7c62f4803f1802) (w 0xaac0b180df0195 0x58411d8ca48943 0x8ee15582ef0cde 0x6404e842907b1)))) (q (q (q (w 0x316445b81610d3a 0x37c17980710cde 0xaac54a86f30d4e 0x128411d8131059a) (w 0x267c0c78c430b1e 0x5646648079128a 0x1e8c01f8c01081e 0x1d8a038c1f1104e)) (q (w 0x2adc038809d85be 0x2ada038c1f1133e 0x2760f8899f013a 0x6422884cb0739) (w 0x2894177866f02c2 0x209c54a86f300e2 0x251420782ab03e2 0x30040ac8cc900f2))) (q (q (w 0x63c4cf82cd007e 0x58c0658c430b1e 0x300406f81f1013a 0x103c4a28cc90556) (w 0x6603c803f02b2 0x23a201fc18f05dd 0x138453e849f104e 0x289403584c9073a)) (q (w 0x61406a80db099e 0x19bc33b88b7126a 0x6400b818f007e 0x17a4434403f80f2) (w 0x1e44a2803f1106 0x8540ec812a807f 0x145c079824504b6 0x111c37d84c90002))))) (q (q (q (q (w 0x289454680c7019a 0x63c2d284fb099e 0xbac6218019002e 0x1e44a2818102c6) (w 0x2c8201fc03f0892 0x1cc016843f1846 0x6400b84cf144a 0x42035c03f00f2)) (q (w 0x90c122822703ee 0x28941e3858a80e3 0x2464038802d00e6 0x232c2e185210a46) (w 0x63c12482ef0ce6 0x2adc2b0899f12fa 0x5c27d85a10b4e 0x27662180790032))) (q (q (w 0x1cc016825d00e1 0x148c48c84cf144a 0xbcc33988cb0b86 0xc1c4cf818f013a) (w 0x169c2b0803f07fa 0x5c03584fb0b42 0xfe62180790032 0xfc3d285e90f45)) (q (w 0x1e41558944807f 0x1c6291838280d7 0x5c01f84d11801 0xfe03580790032) (w 0x1ae3b585e90ec5 0x2adc01f899f05be 0x27616e8cc8807f 0xfc065cab7133e)))) (q (q (q (w 0x14d42198996807f 0x14bc4c4892d09f6 0x6400b8ab7007e 0x8d201fcc4300f2) (w 0x6400b802d099e 0x186438c40d580f2 0x25140c180650526 0x4dc2678a2501aa)) (q (w 0x6400b84d11802 0x267c16f806b00f2 0x19bc0b0803f156e 0x1bec238855e807f) (w 0x310c15582a90a5e 0x1e44a28019002e 0x2adc4cf82dd1992 0x6401f82ee8033))) (q (q (w 0x267c16e8cc9031e 0x6fc0e14019956e 0xcd4600403f8b2a 0x1e1401f8c1481ab) (w 0x16a201fc595037e 0x9dc4cf40db80ca 0x26cc384407980f2 0xfc185806500e6)) (q (w 0x269201fc59503a6 0x1e4c3c7878b0f7a 0x2ae401640f38f06 0xc2c1cc84cd16c6) (w 0xfc3cf803f0b2a 0x1e540de8728807f 0x4c617b807300ce 0x16e20c1c9670fe9)))))))) (q (q (q (q (q (q (w 0x1e4a0c2caaf041a 0x2f9c6c88787151e 0x2c0c64041bd8f0e 0x1a8416e85210ef6) (w 0x2e242f6878f0ef2 0x1aec33c80b90ab6 0x1e2a0dfc6b51372 0x1e04036852301aa)) (q (w 0x1dda036c78f0f26 0x33444e4877b007e 0x1b206ac6030b4e 0x118406a855b1806) (w 0x19e446581bf0f26 0x1e040de86bb0d66 0x1e143c3874f093e 0x133c168804b182a))) (q (q (w 0x1cb43c284c90f0e 0x308c5da406d89a2 0x6f62988b2c81ab 0x41a0dfc5591795) (w 0x15a41e241c38ae6 0x8d6039879083e3 0xcd457e81bd005a 0x41c57e857309a2)) (q (w 0x35ca0dec31b099e 0x8ee52c8afd04ee 0xc2e39f80cd0fb1 0x2d246538d630059) (w 0x6f405a823b0f22 0x2bf458f831909a2 0x4a205ac3f914b2 0x111c011802913ea)))) (q (q (q (w 0xad4400402381e2 0xb6c16840298e66 0x2d455b41bd8572 0x10fc53740b595fa) (w 0xe0e05a8a810477 0x15b4298852d0a35 0x11840ef809c878b 0x24645128945055a)) (q (w 0xc720efc6fb0a5e 0x17e05a805f16a6 0xf6613b84cf03bd 0xf6448283c50639) (w 0x13440de80b500be 0xc0c1c3405f8706 0x132402f8311060e 0x9ec13b80ff016a))) (q (q (w 0x202fc4ad09a2 0x17e264805f1832 0x25440018227027d 0x133c02f8787108a) (w 0x17e13d84c909a2 0x17e02f833b03fd 0x17c09fc23b0b49 0x1e54571877a80bf)) (q (w 0x52c3f741bd8f0a 0x147a0ffc7811086 0x10fc1fe827d03fa 0x147a09fc05f027e) (w 0x112c0fe829f088a 0x33846118c3e8477 0x8ec28d8a53133e 0xc4609f859f00be))))) (q (q (q (q (w 0x7e411781dd133d 0x2d2400584cf0622 0x35cc02f813f0476 0xac008405f80be) (w 0x169422083fd087e 0xb9c2ac836b05a6 0x8745c585c912fe 0x41a09fc5570b96)) (q (w 0x2d8c045805b196a 0x37410e8217027e 0x22e26884cf005a 0x4fe6a38a290185) (w 0x1542045cc230115 0x35ca0eec3970716 0x1b7a11dc4cf037e 0x84c5b243118766))) (q (q (w 0x77406e84d10432 0x32fa0e1c4cf0386 0x2e2c0e185d70866 0x1b20e1c23b005a) (w 0x22c0e141dd92f2 0x70e11a8bea8117 0x16ec1cd81bf005a 0x2d426884cf0116)) (q (w 0x4432085ba8117 0x6fe2ac836b14be 0x28e40df803f05c9 0x2d8a045c0b50116) (w 0x34419981bf87ba 0x13440168009063a 0x133c04581f1016a 0xff413d85a4846b)))) (q (q (q (w 0xccc21981be8477 0x2411a831d1502 0x2cbc117823b06e2 0xb426781f1016a) (w 0x6fa11ac4d10116 0x2a720dfc433087e 0x6fc540433381a2 0x14f4268802d0666)) (q (w 0x7c405a800d063a 0xcce11a808b099e 0xc7426881bf0059 0x133c0f880b5001a) (w 0x24920dfc2350116 0x3442eb84470426 0xccc07f81bf1502 0x34005831d0a7a))) (q (q (w 0x13440008235000a 0x7c402f80b50992 0x175a068c4cf0116 0x14f44db81bf974a) (w 0x294c1cd831d0b76 0x344653825d016a 0x2dbc267808b03e2 0x22e04580d104ba)) (q (w 0xfb2068c20b14d5 0x22c55b41f18a4a 0x8d612280008117 0x1362141c2830c8d) (w 0x110458843338866 0x21fc45e8aa286d7 0x1254187437190f6 0x16fc1a8883910e6)))))) (q (q (q (w 0x12143c9430f8a06 0xc3618687cc86a3 0x1f8c40b82ab1139 0x1e2c62a87928707) (w 0x212462a8850870f 0x2d742f68a72872f 0xc2c5d58352878b 0x1b41888c7d0bda)) (q (w 0x7841e282d185a2 0x49a185c4cf09a2 0x1c342248239039a 0xecc0328193127e) (w 0x1fe43fe87570a46 0x2d409f830b0ef2 0xe6c2d381e106d6 0x200426784d100be))) (q (q (w 0xc2e04582e10616 0xec40c989a90de1 0x1fcc3fe8bb30eae 0x132426882d10ef2) (w 0xc2c15182c305c2 0x22c1cd85a703c2 0x2c2a168c4cf00be 0xc2e379867905de)) (q (w 0x1b9c2f68c5510e5 0xc4636f830b0762 0x16f458582ab1669 0xe6c2d38311061a) (w 0x17c26882d1132a 0x168c4c91b06 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15033811097),(1,11677589535),(9,242),(11,14362787926),(12,1917106),(13,1008911880251736097),(14,1349335297463611990350640413746811213680492578),(15,864776896872423488),(17,65289927304993809825431687),(20,9150422813657874776121),(22,1425454),(23,1008911881928704047),(25,96722736381154319414001696),(28,14362001441),(31,1581239),(33,15827815375333176377361),(34,1008911880251703329),(35,102264380407942),(37,16309264599),(38,132506654990481),(41,136905574113463),(42,626472924476808986263375249560),(44,12483493912),(47,133606166773975),(48,1135020365459718175),(53,15704752156),(54,1094492917421244446),(56,36574286196931020255068192),(58,12550856883),(59,193138595101796551330933850118),(60,16309371063),(61,76171514199765411928932528),(62,136905372598448),(63,824246703007891591),(64,9298226493270062104711),(65,36574175471421784959868953),(66,8966176068551893532811),(69,138554774405335),(73,1597626),(74,708186330525489717430808944659),(75,6957173539756478022558477596229657),(76,11806780985174456483896),(77,3813882065134531181969828853543102339344777250),(78,139103925919808),(79,2028471242300489109506482273075206),(88,454634856505781752285016908601761049657410),(90,133605831139541),(92,1139547611231781084),(93,26599578134321574636158998),(94,864778000343892001),(95,12987070831177367224352),(100,132506654998704),(101,1916992),(104,12282372246),(106,1139543212647907503),(107,7969822193993922060438),(108,136905372827793),(109,138548129423391),(110,9298240006267967512782),(112,86867459039279),(113,87421711753363),(118,12618036865563303231567),(121,7261716728910819203424703360581662),(122,1094475325906346131),(123,136905372664001),(124,36573216146142265327476761),(125,11806699895636045004832),(129,963870386419859607),(130,73450914556265487358607560),(131,1062978719843991756),(135,138552289910815),(138,9150404801458388541468),(139,4543735167950094162212433896407070),(140,1396214294534086678),(141,36573216069575573701394463),(142,129208119943343),(143,12618117929806504124441),(144,1008893188151312417),(145,55616380669045303061651592),(152,76169447907693186674974767),(153,871584749913088801011032358944),(156,16376553667),(157,9335174031210683580598),(158,6288141257870824840332470433357874),(159,74055672586947587306913941),(160,711654509138894875),(162,73450914551752541345341574),(164,108202661326189092844003375),(166,136904701427887),(167,1094498968627724434),(168,6715331001493094449206),(172,1917121),(173,36574286124867380379582496),(175,102265185861787),(176,3383607),(178,8264961087019841667105),(179,7969817686545534206097),(181,710614156725252678529719926816),(182,7674768869354546372753),(184,1058448728715944075),(186,936845490053587080),(189,8486511197881273352294),(191,12986944724889504055321),(193,8265006138415116664865),(194,9039999097833140969622),(195,5030631862445970944682165109637176),(199,1916961),(218,85770296369245),(222,623979814068781181189304352798),(223,1121523865061032111),(224,1121530463808889026),(225,138552894799919),(227,106115221397649),(228,123708011643025),(229,1121528812058198169),(232,1271282688770091462077457424766480533688680471),(235,136904903041251),(237,126458401448087),(238,73450176569384205760528431),(239,42041865998561618713178856522397786144),(240,13825949774),(241,76473745663660875314561177),(242,136905372483777),(244,1008919576833032288),(247,8560329705974532849870),(248,41875550224953372229751409387688550432),(249,330790021390725122381385098955540373127190),(255,927843788423544859),(273,138553498271835),(274,7674768860558251925640),(280,1139547611231699154),(281,130305752514731),(282,123157114831001),(284,9150422813660022513722),(285,1094498968694907027),(288,5608458770086332391440),(293,134156727894237),(297,26296202859679909463449626),(310,436899197472727065),(312,284752505349182113926925770781),(313,864778000343449633),(314,616559731316978837805251838086),(319,8855446079355061403737),(320,12953305118),(321,282270278373169389826809610246),(322,9150562459341049929880),(324,1121515617918664857),(331,9335147007963584798933),(332,6899906535768877908119),(338,13892960409),(339,927847086018789407),(343,1441187618443493401),(345,1616822506151526422),(347,10551929455767118389273),(348,864778000075071521),(349,963870386419859479),(352,113260301598767),(360,74962367014715001486655670),(362,9187573050975391776947),(363,932340790511943814),(364,842273747041968275),(378,1589801458478759958),(389,1697962625117650976),(390,9150449853955188408377),(391,479158780822443884601310928322570561519640),(400,3579060206902842753046),(401,8966176081197418266670),(404,864778000343957537),(409,9335174015815909851319),(410,1094503917570736158),(411,9298239982621621100591),(414,1035945575865450695),(415,963883583378350214),(416,1035941177416278150),(417,1080966172666748955),(418,1035945575865442438),(421,1094484123408851079),(422,10551929459065653248025),(424,9150449851754554531870),(425,29319698112917294823981078),(427,11142342363015744405542),(429,7416487435122425118868),(431,76473745668181519452618936),(434,1121502421899804825),(436,1094498417932353582),(438,1585388578895831128),(439,626472924476854022259514900667),(440,7626800101776549316084055187292256),(443,113263389532298),(444,128656552321162),(446,13245271208861257801798),(448,16107970638),(449,9150666030035837517881),(450,923349534779777160),(451,931005871429635980159749652510),(452,129207784546474),(454,7600770210677578539041),(457,255042247670922653255986438169),(458,10552375365456609140758),(459,931005871429852152941863616568),(461,1099011914909302966),(462,15705309280),(470,1094477526070108243),(471,1085480771773513775),(475,1080987069696835665),(477,9335174030111171772610),(478,1135030262003638302),(479,8560329705974331482318),(481,1950094376537677849),(483,1085484072456282306),(484,136905372663992),(485,9335137998014409965762),(486,8855446081008154804368),(491,36574286124867378299011097),(499,34156139337725794375295008),(501,1917123),(502,41875550224953372229751393987076554782),(503,65592048052421874001518732),(504,96768432398367),(505,113259362074655),(506,39880044870635198900265773264640671774),(507,12470512453668838203410),(509,9150422813659485626426),(511,117661972979858),(513,1058470171138973835),(515,16913014941),(517,1053922586415644763),(521,819742003264348214),(526,1139543212648317134),(527,1080977169931173919),(528,1094477526137757862),(539,14564352151),(542,62480652685583583982852178554145570838),(550,122408203798455938494070850),(551,86871888846983),(556,794830951929336222035770531878),(558,891803995953348743),(559,4178456185445957092522482012119072),(561,9187564045974288105681),(562,1085484072456175761),(563,121510599205058),(564,19647221536770239666282518),(565,96723215973969593341706272),(566,616564265157791339876579729574),(567,9298023790048297885727),(570,8265118743802991411374),(572,8670924591577570017474),(573,9335119983615564906690),(578,7084369466306188484638),(583,19647221532257294190108697),(586,12986944727088460570656),(590,9298240006267967332527),(593,138553498763357),(595,963870381855465495),(597,1950120765420855328),(599,2515266406971510306941989988876316),(601,1013431425616593053),(605,8966085996559346221191),(607,963857191877664907),(608,15772114990),(609,1022419930287661190),(610,12987016787981636993041),(611,9150512907648506642489),(621,1094477526070608022),(622,1080977170870698031),(623,1042418959786412277015595376687),(635,1085497266461343889),(637,15705358563),(639,16242262243),(642,9298280541961001042065),(643,206716307021912),(648,139104396075216),(650,11843318655411645177888),(652,7140022254965532469084536254709792),(659,10671095898),(660,68010194857576208979402897),(661,26296534905579584641818650),(663,16644915320),(665,1292599617871151129),(667,1094503917571088582),(668,1139547611231355047),(672,8523350641186648252554),(674,65289816507427531120648328),(675,544988887400325145),(683,136905574211810),(684,9298240006267967332491),(687,139104933011672),(690,16980459713),(699,113262785069087),(701,15237447501882203758617),(705,106115221414033),(708,10671013966),(710,299615645461810701747874029590),(712,1819518576525467666),(713,30907634127874694560850266265867452448),(715,4929088578576529923278466833448986),(724,16912613392),(725,136904701575351),(726,1022435325195247754),(727,279794095952431733781381242905),(731,9335174021314139144375),(736,12617969311017995788313),(744,76473450479738445022986434),(748,12618009843414642122777),(749,1058470170803527819),(753,11677589521),(754,12618117929805698768918),(755,133053793386560),(760,139104396075089),(764,1085496715363344529),(765,76473524266718039268630722),(771,873798943695364234),(774,16175128751),(775,12483428368),(777,139104933011633),(778,72845602992634245464440879),(779,1008893187614048335),(781,12987052816778924843040),(782,3547439),(783,136901480038550),(784,1085495067505189009),(785,4949509608749678336012163389587478),(787,3514649),(788,3547417),(789,1135020365459718191),(790,6493974576207536152712),(791,102816686727334),(794,11437373169657520209951),(795,131956495212575),(798,70125962426643834552836167),(799,927847086958313519),(800,136901748514951),(802,14315123807345938333762),(804,8855473044873370263623),(805,12550824111),(810,2398292928205697630240),(811,927843785403801681),(812,14942313105852063088706),(813,1825580289944514897476308764278790),(815,215419400557778545337688121373),(816,29319808829440772280672285),(817,3449143),(820,3547447),(821,128656685260831),(822,58034269170230913495998497),(828,3547457),(829,6040436766),(831,864776900026572833),(833,34156139369260888915304480),(834,60147306544628731920924694),(835,9150512885652569923662),(836,136905506873557),(837,7084369463005371957271),(838,108203325476538538166771791),(839,98417969029258),(841,3481935),(842,1116998272919207993),(844,1612413468081176614),(845,3187027),(847,3579078226246335963158),(850,136905372664016),(852,39881383643388025501506792008601681967),(853,1441205211435040793),(854,1121529913381707959),(859,1585381974309797920),(860,657604719695413264),(862,554655172754509353296666558495),(864,1099011914909532372),(866,1139544312227045589),(867,11678245017),(874,292764214429433881),(875,9298122867041077305433),(878,38219483354810329236405962346682769440),(879,16107651184),(880,12618009843415447429145),(883,15436562534),(886,1135039612953878704),(887,299616552525258930575983132742),(890,1116971880478793759),(892,1008923428546789520),(893,15704719384),(894,16913195038),(899,34155991763778151293124625),(919,702645114417979425),(937,9298280541960531214511),(941,127008761110703),(948,1053922586415644797),(964,711652309847171095),(968,16913195086),(981,1116976276981882939),(983,1040455772629557383),(986,1062978718568767627),(990,8486430102296889712670),(993,554655475059841308543908249744),(994,12550791307),(996,1044962121035997319),(1001,716156463526002742),(1016,8265105217604838694970),(1023,711652313672663073),(1032,711654513233231905),(1051,4169450593402942259232),(1061,76472232863998246252265550),(1092,9150593984536695742522),(1100,188030850195478),(1109,12322934001327489499206),(1111,1932097572362125344),(1112,1035914785378320431),(1113,3383655),(1115,3383583),(1116,136905372663961),(1119,4464580488031405129753),(1123,708176662734954054389416337430),(1124,1950155949793017888),(1125,3449209),(1126,1058448729051627695),(1129,1080977167783026705),(1130,299616552525258935523852427281),(1131,9150593986187708997784),(1132,1094503917638443206),(1133,3383599),(1134,29319661219450040407744537),(1135,123160135016604),(1136,299615645461932312132019552281),(1138,12986944725439260139551),(1141,15839617219),(1142,18777373889419200718953653516160606242),(1143,3088743),(1144,36574286196931022469922886),(1145,9335151511563212128460),(1146,3481959),(1148,12282380438),(1149,299615645646426783814875996192),(1150,684626313499369496),(1151,954878033860771985),(1152,3547423),(1155,129205167055014),(1156,11142297321521979711530),(1157,106114617442457),(1158,828762948495417479),(1159,11806425149669892284448),(1160,1080949679992873053),(1161,1117015867454570701),(1163,1008911880251637793),(1165,8965991420966902775942),(1169,3514711),(1171,1139543212648366288),(1174,1139547611231568050),(1175,86319984803898),(1178,3514721),(1179,299615645461891771488432029721),(1181,3514703),(1182,11437787536557365993494),(1185,1008911879848984609),(1186,15704965174),(1187,1008892636516057146),(1188,80273610948698),(1191,864771402066083904),(1194,1139534415615557826),(1196,36574286156372784414244886),(1197,4464634531777360625696),(1198,2629943),(1199,19647073926779507122053142),(1200,2810167),(1201,16926990787607296603275286),(1202,3449175),(1204,26599578080260235488083990),(1205,3383639),(1206,1008923974476701785),(1210,2892119),(1211,3514655),(1215,136903694680231),(1217,842260551895662682),(1218,1058448728581857446),(1219,1062978718233223343),(1222,1094504467595583658),(1223,127005875372207),(1225,29319698112943136233275424),(1226,864793393640513569),(1227,1139547611231748312),(1228,86441553801713007995387935),(1231,1917114),(1232,16644522104),(1233,15503745190),(1238,102816149790859),(1240,12953444518),(1242,132506923262127),(1243,132505715417264),(1244,3481969),(1245,1117015867252736089),(1246,138554573168849),(1247,1080987070167130256),(1249,1035927975893524519),(1253,55616491363022193669849224),(1254,226503757791264),(1255,1116998270905163831),(1256,16174735535),(1257,13872496542762075086873),(1258,13208332681418425950255),(1259,11745411217),(1262,8486466157489234174016),(1263,129205167063215),(1264,1139544862318485724),(1267,2398328961401299927062),(1270,1008889889078911009),(1271,1433770),(1273,1080959577744744497),(1274,12416573606),(1275,10588976081698453446681),(1277,3449191),(1280,16175169744),(1281,1121520016837673154),(1282,9150404794861318774800),(1283,13872496542762007986201),(1285,16712106200),(1286,136903694680241),(1287,34155991763780352463994912),(1289,995412079573213371),(1290,1085491219483205826),(1292,1094477526070509718),(1293,1094477526070542490),(1294,139104060383445),(1296,8486186851289478258712),(1297,954875284208885897),(1298,15705161806),(1299,1441214007528063023),(1301,1896081970556502072),(1302,1072180897788982561040507330582),(1303,4464634531777360429081),(1304,133603213631638),(1306,12986944727638752886809),(1307,136905573982409),(1308,1094498968694874259),(1309,16107044923),(1312,202864257859632),(1313,3210026233041166532633),(1315,1094498968359362743),(1316,86441553801710807428620317),(1317,1099011915513651410),(1318,11437373169657520111641),(1319,29319698144468883111936022),(1320,1013429226861772953),(1321,133603750527158),(1322,26599578080272879938953242),(1323,9335137998015013961932),(1324,133605831123122),(1326,927838291402932368),(1327,1099011914909311159),(1328,13208413754460270772294),(1330,1022417731398590602),(1334,824246153117778006),(1339,132506655146167),(1340,864777996384026657),(1341,116560246309013),(1343,75264635291046463315312792),(1346,29319845722928921377816598),(1347,1544765462205054998),(1350,2398328948755641090070),(1353,864770299802632225),(1357,1950088878576943126),(1359,111225344855148633803726895),(1360,7158178969948368552070),(1363,10551929453568162258970),(1364,116009685147786),(1365,136904701657304),(1366,2515308503280075497729613917339700),(1367,127008761127095),(1369,864774697849143329),(1371,2064618),(1373,1445722007819452472),(1374,299615645461891771489036132384),(1375,596758433233301074223644999712),(1377,6899901992032109551670),(1378,7896075758342134489233),(1379,1094475876803010707),(1380,571996609764109550677863374870),(1381,1062978718233125003),(1384,878307482668359705),(1386,1116992773347090489),(1387,1058448728716075162),(1388,188570606698528),(1389,10551929440373620023313),(1391,34155991687204313848217632),(1392,927847086958968896),(1396,1094503917571096746),(1398,1139532215182966941),(1399,1080981022584717456),(1403,76171477315286115515269330),(1404,1094504467595583690),(1405,136903694753952),(1410,136902151102624),(1413,12886425664),(1414,127008761258150),(1418,122105197422654854925770786),(1422,8892389116999019921583),(1423,133605831155925),(1425,711652309310234648),(1426,1094503917571219669),(1427,37222278560231238344995998789048336520),(1428,119311374639250),(1431,1058470171071824010),(1433,14429905049),(1434,12483739702),(1436,76171292834334579537576138),(1438,869295894964723857),(1441,1661885444017373222),(1442,571996609764109550677930729494),(1443,873796744135131270),(1446,102264245706783),(1450,8855364983771751915550),(1451,279794095952418218034696757270),(1453,1008919575893114927),(1454,12953264273),(1456,927820693310398495),(1457,113260302041135),(1460,16913399920),(1462,12617969311018801094687),(1463,12282364079),(1464,16913268832),(1465,138552290271310),(1466,138550679658550),(1467,16912924726),(1468,16913317990),(1469,12987070831177165439005),(1471,138548666392600),(1472,16913006656),(1473,113261375897744),(1474,7305658338148569120903),(1477,1135039063265132714),(1478,1135043461848514738),(1481,8855473083357954695207),(1483,8523413693231168536710),(1484,1094503917571063974),(1486,1094503917638443174),(1487,12416573610),(1489,121510397894802),(1490,12416581807),(1491,16912678936),(1493,1116976276981891161),(1494,8892375602350840627376),(1495,36574175471427282584936465),(1498,1139543212648366256),(1501,819734302320672815),(1504,113259362074671),(1505,6493974575657780330632),(1506,11812593799),(1507,127005338452103),(1508,936845490254979217),(1510,1058470170803527855),(1511,1058448728514551943),(1512,29319845718421472788291606),(1513,129205167136943),(1514,136902151110816),(1516,76171219011303095710113958),(1517,123709286932626),(1519,1013426478418247825),(1520,96768768532615),(1521,136905573728423),(1525,16912728094),(1526,1013431425616298014),(1527,13577348635934797389872),(1528,111225640025577860217970735),(1529,134705611301043),(1534,12483543070),(1536,15704768542),(1541,977399328988913830),(1542,1094503917571219657),(1544,136904701657263),(1545,7896134288640320413774),(1547,127008761045158),(1548,15503999151),(1549,7896161342680993431751),(1550,129204428857483),(1551,1058472916629209118),(1552,15637807279),(1553,1908911),(1554,1135020366399242287),(1555,128658095595687),(1557,12987016787981637378080),(1559,1008925627905581208),(1561,9298194954321929101383),(1563,7084252339176946802713),(1564,9298276032309361516649),(1567,1062978719843827886),(1569,1982698),(1570,711654513434615946),(1571,1121524412534620214),(1574,9298276039463032807607),(1576,76171477315285562806436023),(1577,1094477526137757873),(1578,13872496542763753201720),(1582,1094477526137757831),(1583,100617126535303),(1584,136903225057464),(1585,936862535504175239),(1586,123705662505007),(1589,106115422732318),(1591,1094501713648107550),(1592,1013416031379914905),(1593,123708011577497),(1594,100617059246230),(1598,85765866643483),(1600,1139547611231748280),(1610,7896044219949998620695),(1613,837756401773658159),(1614,86871083008047),(1616,188022327369750),(1617,12282355857),(1618,11437373169657520111647),(1619,15772115119),(1620,1058448729051619463),(1622,1008919576832639023),(1623,1441214007527989280),(1627,136904701575361),(1629,15033172027),(1631,8966135548799563972779),(1633,138555110088899),(1634,1099011913835569335),(1635,14362820694),(1636,15705047104),(1638,1950111969327906841),(1640,1441218407722131481),(1642,117661972979895),(1651,1058472918575931567),(1652,12282355862),(1654,1121530462734917785),(1655,1121529913650503855),(1658,1085496716705767594),(1660,106114617417881),(1665,1693488165703065656),(1666,1013430876397371481),(1668,128658095603887),(1671,299615645461932311582263738393),(1679,9335174031210683621558),(1680,1139543212648169648),(1691,1441218405574565920),(1692,37783396393906147640672288),(1693,16913186902),(1695,16913465464),(1699,134702188167317),(1700,9335174031210079502548),(1701,1445717610041507888),(1714,1080949679992332315),(1721,2064570),(1726,1916995),(1729,15033909344),(1731,36573585126071831024295968)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2084754 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4188c0c719d1 0x21bc5d588fa86d7 0xc2c2e343b19086 0x1fa401482390a46) (w 0xfc1d885ed0ffa 0xc2e15a88e08473 0x360c15c82390dcd 0x1cc1b54239807e)) (q (w 0x23b21b5c3b306a6 0x1ac42bf82af092a 0x18ec45b89b90cde 0xc4446342af8766) (w 0x116c039802d055e 0xc740a5834706d6 0x21cc40d889d0e96 0x21444008839110e))) (q (q (w 0x8e441d87a90f26 0x156c5998d830572 0x1324267841d020e 0x33a211cc4d1007e) (w 0x30fc1b9801101fa 0x8e4189856b0aa2 0x17c05a82d11472 0x133c045899f083a)) (q (w 0x8c4199813a81fb 0x3f6045899f01fa 0x16c411884331415 0x16bc3a542398116) (w 0xabe3f2889d1036 0x4f215cc3e70db9 0xbbc15c866f02c2 0x1b435e82af0c7e)))) (q (q (q (w 0x329c000802d0d2a 0x168413584cf083a 0x156c02f823914be 0x134416f801b0c06) (w 0x22c07e804b05ba 0x3344f3413d8992 0x3324157c6fb128a 0x134400d869500da)) (q (w 0xdc0ec42b98992 0x45cf8129024e 0xb4c061813d0572 0x297c16e826b05be) (w 0x2d426484d10b42 0x8e407e823b0116 0x7dc22e41278882 0x8ec4f782270022))) (q (q (w 0x10fc220830701fa 0x6209ec4c90002 0x1cc1cb4227994e 0x232c49a81331222) (w 0x18fc17786730cee 0x169c35e8019083a 0x89c016801b0d2a 0x132426882dd00da)) (q (w 0x8e407e84cf0116 0x343c40b413380be 0x2024409881b0e6a 0xab45d74227901e) (w 0x1e4c396878f0e0a 0xae63c3878b0eee 0x22c09e82df0265 0x136c093859b01fa))))) (q (q (q (q (w 0x3f422081270b36 0x11941aa83e2824f 0xc0c2c3858b0ada 0xb2c5cf80008267) (w 0x162a09ec2dd05a6 0x132409e42cb8c2a 0x291c2d282390116 0x2522168c0fd024e)) (q (w 0x3f411d83078816 0x40788ca70f8a 0x19aa078c0fd0992 0xb4c2fe806d0aa6) (w 0xcce01684cf05be 0x16942cf808b048a 0x291c07880ff004a 0x134407e823b024e))) (q (q (w 0x1694199808a868f 0x3c407e81270b3e 0x61c0ef861686ab 0x97412d86950242) (w 0xd1c1aa8ca71362 0x134407880ff004a 0x8ec267808b0992 0x8e407e8127148e)) (q (w 0x7c1eb40f180be 0x1af4157881b0e6a 0xb74036801b0d2a 0x13242688ca705be) (w 0x169c2d2826b0116 0x8e407e8a470b3e 0x16940458333024e 0x3fe09380fd0b3e)))) (q (q (q (w 0x4fc1ad80230681 0x111c07f800105be 0x49c2cf82d101e2 0x22c02f80b50992) (w 0x2c9a011c0fd099e 0x1344121821504b6 0xb7c09f82dd0876 0x167c09e82d3016a)) (q (w 0x8c21985a5148e 0x132404580fd0472 0x1614157822681e3 0x235c036869506c2) (w 0x132400d84cf090e 0x3c400040ff89a2 0xb4c2fe855301fe 0x2d426482df05ba))) (q (q (w 0x167c11c808b00be 0x169413580fd148e 0x1e4a011c0230866 0x13440e1405f87ea) (w 0x16ea05ac02d0117 0x13e44cf40f18836 0x3fe12d8bc481fb 0x16424788e11001)) (q (w 0x1146c186950dbe 0x49e3738b0b166a 0x49a073c0e70245 0x360c36f81e10766) (w 0x48c07382e28247 0x134426484cf17fa 0x79c18480ff0022 0x8346408bb5041e)))))) (q (q (q (q (q (w 0x8c27c89d70422 0x277c12d8c1d1946 0x277c6b940e784b6 0x2b7a073c0e704b6) (w 0x1dec1a887930a46 0x1a2451b847a8247 0x48c093c5b10172 0x2d543c7825717d6)) (q (w 0x1e1c3bd878b0e0a 0x13e4184804b099e 0x132426889170046 0xc240258126827b) (w 0x116417741278046 0x1c7c50281e70a46 0x95c11f870b0e4e 0xa9c20f88370492))) (q (q (w 0x13e4301855b0a96 0x1c8c5028070827f 0xe5a038c7270e3e 0x42c187418780ca) (w 0x10240c38695098e 0xdc42c084e509c6 0x19dc46589b9126a 0x95c17886730cea)) (q (w 0x169c153807111a6 0x133c2138127027e 0x245c01184f90096 0x39c09e84c909a2) (w 0x39c2ef806080e3 0x17d40214061899e 0x95c17888370cee 0x1c403083f28087)))) (q (q (q (w 0x186073813d099e 0x7d446682130841 0xa6c10b82d480e3 0x4f60fa82bf16de) (w 0x21ac39f830b10e5 0x245c01184f90bda 0xedc51d84c909a2 0x1ff209fc4cf0992)) (q (w 0x200401487f90b26 0x7a409e8ae1027e 0xedc0308b3300e2 0x245c01184f9099e) (w 0x18626484d101ce 0x97412282111639 0x2d2030c02300c2 0x137c38f40e7976a))) (q (q (w 0x19c339870b0e4e 0x3344ac413f85de 0x204c39a881b03d6 0x1a545b0813f0f9e) (w 0x1e0409f877a830f 0x4fe34a8045030e 0x16d409f84650a21 0x148405a89e10b4e)) (q (w 0xc2402584cf01ce 0x1324000802309f2 0x2d62688061005a 0xa6c172859913c1) (w 0x39e108821b0842 0x286c26181fb0975 0x161c17482e50a96 0x8c02580e7176a))))) (q (q (q (q (w 0xb426783af016a 0xeba05ac4d100c2 0x133c16584d1099e 0x18401680230612) (w 0x2d4344853b09a2 0x21443438936816b 0x39e424884d0e76 0x2d543c7824f0245)) (q (w 0x32b407380730f16 0x49c0228695044e 0x8c27c84cf0116 0x13240308001005a) (w 0x39a045c0b509a2 0x11426780e780e6 0x32b4264802f09a2 0x401184f9099e))) (q (q (w 0xb4264808b016a 0x48e09384d100c2 0x1e3c396830b0f25 0x48c3c3878b16aa) (w 0x8c27c84cf024e 0xbc05a8001008a 0x18401684c90116 0x93c0de412389a2)) (q (w 0x133c3c38b550f1e 0x4fe264802f09a2 0x61e5058be31815 0x187c14d843b12fd) (w 0x8c15f81870b32 0x1140738d82830f 0x13c2aa40e7805e 0x15cc0738085045a)))) (q (q (q (w 0x16b42d185bb0636 0x48c09f84cf0882 0xb42648001008a 0x22c0c384d100c2) (w 0x23e401184f9016a 0x9dc073404f8116 0x48c09f8187009e 0xb402280b50116)) (q (w 0x133c27c80610002 0x13e26880230992 0xe3c171817516c5 0x1860f888f30c06) (w 0xb8c02b8173010d 0x162c09986f9084a 0xcec00880610dda 0x86c10c851d0872))) (q (q (w 0x167413c8b6f005a 0xa8450c829f0b32 0xc2402584cf01a2 0x8c02784fb03fa) (w 0x13442648b33008a 0x1cec15a885080af 0x156c26e83e708be 0x32b401781f10c06)) (q (w 0xa6c210802d0b32 0x14c410b821b048a 0x11142d5851d0a42 0x7f402280570876) (w 0x12c26484cf1666 0x8c02784fb09a2 0x186027899e80af 0x14d40a684390bad))))))) (q (q (q (q (q (q (w 0x13444eb8916810b 0x272a045c1f90992 0x13c68440b583b2 0x5cc0ec40d18046) (w 0x111421c812b0252 0x85c10a825b0a3a 0x7e426484d101a2 0x346011804f09f6)) (q (w 0x134455b81df03d1 0x13ec045806100ae 0x13240688023009e 0x7e44eb4057899e) (w 0x15c011804f09f6 0x13c27d81f913ea 0x27d404240578046 0x13c27d81f900ae))) (q (q (w 0xb7c1f640578046 0x114512807300da 0xb426784d10992 0x132403080570002) (w 0xb7c3764057809e 0x2d8c039826700da 0xb42648001099e 0x8c27d80570c1a)) (q (w 0x2ff2030c4d1009e 0x15c30680610006 0x1344027802309f6 0x13e267804f144a) (w 0x99427d85650dd9 0x2faa02bc04f0046 0x13c268806d05c2 0x216203804e80c3)))) (q (q (q (w 0xb9c045c0730981 0x15c03080850f22 0x86c23287c280c3 0x27845da82e10b6a) (w 0x132426880610a22 0x99401183090096 0x2030c057009e 0x18402b84c901aa)) (q (w 0xb9a042c04f04ca 0x33e404280d1994e 0x132402b80610002 0x33e40684057809e) (w 0x34242648001009e 0x132400082590046 0x2d340f04061809e 0x13442678b5d17fa))) (q (q (w 0x186027806105ba 0x1ac461587ab0a31 0x31c05b4085916e 0x2142da8395018a) (w 0x90c2a586030b32 0x307407f801107fa 0x57c36f81e11b06 0xb840c581d500da)) (q (w 0x18402584cf05ee 0x96409380570992 0x13c011830905ba 0x13c12c8ba509a2) (w 0x18426781dc8097 0x12c027802d05c2 0x13a025c04f05ba 0x964684406d85ba))))) (q (q (q (q (w 0x12c036899e810b 0x1bf2036cab70097 0x261401640b78096 0x25fc2eb821700e6) (w 0x9644ef40c5858a 0x35cc039802d01a3 0x48e1568d0e81cf 0x1dca073c0e71085)) (q (w 0x314224869f125e 0x17b44018123114a 0x214c44880cd0332 0x177c3f3889f0e9a) (w 0x15c17584cf01ce 0x12c027803f00c2 0x2dc011806d09f2 0x8e264804b16e2))) (q (q (w 0x270a025c5e10fe5 0x13e5bc81eb16ea 0x246a02bc06d0025 0x19244264061978a) (w 0x2de0698bd080db 0x188a062c03d0a89 0x2c2c04880d313da 0x5dc0be8059166a)) (q (w 0xafc162821305c6 0x33615180130b62 0x1d9440781a70e35 0xecc40440e78cfe) (w 0x3f41254127902e 0x3f60098d730b62 0x4ce18b82c903c5 0x4f422486611669)))) (q (q (q (w 0x4c0118cc71416 0x4cc5768757027b 0x2ff413680590002 0x132c26987f30fea) (w 0x3f43fc83270fde 0x92c3f68023198e 0x3f60098d730b62 0x2cd42698657016d)) (q (w 0x29fc13682bf17fa 0x8c663849700b2 0x6ec1b240b78026 0x1d5c09e82e317fa) (w 0x2dc23f800115da 0x139c3fe86130fea 0x1fb43f98a0b0382 0x4c6b985b10496))) (q (q (w 0x33453f40b781fa 0x331c576813306c6 0x4e423384490046 0x3202066c0130b62) (w 0x120c23a82c91846 0x8c20c80cd11be 0x336009855f0026 0x26415b82c700b1)) (q (w 0x143436586791202 0x1d8c15183270a42 0xd7c0f08bfd132e 0x132c26684e70972) (w 0x267c27c86e7019a 0x2dc2f68023198e 0x16c412584f50272 0x245a05bcd730026)))))) (q (q (q (q (q (w 0x1f2066c18b1216 0xacc287407d84ba 0x1b9c59a80d303d6 0xd0a07ec26b00b2) (w 0x2ff4022834d195e 0x10bc19381e109a6 0x1b2433c89011246 0x21ba099c0590d96)) (q (w 0x239413686bb0956 0x1141d383a91b06 0xc9c0f084d317fa 0x16437381330a1a) (w 0xfc01785670892 0x3f414f81db018e 0x85c2a5823f005a 0x15427a8549125a))) (q (q (w 0x280c1b084830822 0x2e42b582890a42 0x173c0118cc70272 0x2dc50585350422) (w 0x1560098d730b62 0x144c269863d1089 0x7ac02281b10266 0x2cd45858a4301a6)) (q (w 0x24b413580590dce 0x159c2248023198e 0x282c2b58a030512 0x2e7416285b10272) (w 0x152c11f802d09ea 0x83405c82bf0276 0x2dc02a8c810426 0x2cd207ec0131ae6)))) (q (q (q (w 0xfa402c86e70726 0x152c11f802d01fa 0x83415f8b9d0276 0x15464082a30426) (w 0x4e405c856b0512 0x282c2248023198e 0x4c6b985b1016e 0x32ec0c14055933e)) (q (w 0x2de58580590362 0x3b6615897501d9 0x1e4a07ec0551341 0x482099c72d056a) (w 0xb7c19440cd819a 0x96c4ef413b85ba 0x4fe12d8bc8827b 0x5363ec82710f09))) (q (q (w 0x13ac2748213011d 0x5ce2d1801282bf 0x12c425c815f0a89 0x15120afc4e709d6) (w 0x13ac25884b90426 0x83452e417589ce 0x13ac25884cb0a8a 0x12e4266815f09ce)) (q (w 0x1334632415f82ea 0x4dc0a0875682eb 0x50601b815e826f 0x13345f684cb0aed) (w 0x57c01e814112aa 0x31f409b87f2807b 0x5065098bfc826f 0xb741f489f70729))))) (q (q (q (q (w 0x57e01f80170b46 0x53432f887104d6 0x17fc50982ad0fe6 0x1cfc57d818d10e6) (w 0xaec00b87630fb2 0xab431a414d807e 0x9ac33185ed0f9a 0x5c1ca815f0c72)) (q (w 0x288c047415f807e 0x23f20bec26302ef 0x204401f82bb02be 0x28041c0817d0dea) (w 0x17fc3008a130272 0x13a40a0814d15f6 0x12d427584e7007a 0x133426484b90962))) (q (q (w 0xfd43c541418026 0x174403885fb005a 0x2ff422b84b50962 0x1dec3bf85b70f26) (w 0x1e0c01e83290e5a 0x133425c81410992 0x10ba0a6c4cd1802 0x1cb43c18457012e)) (q (w 0x265a0afc7770576 0x1ef40af41838a7e 0x2ff41668c010bf6 0x17bc0c18793029a) (w 0xf40a0832909ce 0x1e0c3bf858f0972 0x13345f684cb0992 0x2bc50c414d8026)))) (q (q (q (w 0x57e66281fd07fe 0x1bec0c1c26b1485 0x61e6648019128a 0x133400b84b90652) (w 0x13ec0af8141007a 0x1324258899f0d82 0x33120afc5ff0026 0x12c426485ff19aa)) (q (w 0x50425c82e30026 0x115c12a843c831b 0x1642f6846b04a6 0x2645858b3501fa) (w 0x1b7c46589650cde 0x4dc1ca8639116e 0x14440a684b90652 0xaec00b84e902be))) (q (q (w 0x50401e8695099a 0x4c2af84c9031a 0xcc07d403d89ce 0xf2019c7350e8e) (w 0x57c28883810116 0x4a01ec4e9029a 0x1a3443940998b1e 0x64440340fb90d6)) (q (w 0x5365ef85288283 0x2f40a681410eb9 0x57e1ef85288283 0x14420c6c4cd17f9) (w 0x6f62b386c5142a 0xa0e0ca151401 0x306461f41c384b2 0x34144b441db89f2)))))))) (q (q (q (q (q (q (q (w 0x2d3419381d317be 0x5f20e9c1370dce 0x20445ef84f3050a 0x76c4cf417d8316) (w 0x31cc15d817d03a6 0x17f40e083810386 0x132466385b10b6a 0xfc52984cd031a)) (q (w 0xa0e1c03d05c6 0xfc1cd84f9010a 0x76e501855e8007 0xaec4b483270dcd) (w 0x331c09b844914a2 0x29c21281d283bb 0x10c41f485a304fa 0x18e44b286e7064e))) (q (q (w 0x29e01f8a53072a 0xaec06f8b5d0825 0x13ec2b581dd014e 0x13340c68cc70006) (w 0x180c01f839b14a6 0xf417184c90386 0x2bbc06283e48007 0xfc2053cb5d0586)) (q (w 0x13cc053881104c6 0x29e265818b099a 0x9f4048800b00b9 0x98c0e485a30432) (w 0x29440be88110822 0x15ac2a580a709da 0x294c0c684cd037a 0x70c01f839b0c06)))) (q (q (q (w 0x62c01e82e30992 0x1cc0c640a78006 0xe6c0538085005a 0x21617181c3007e) (w 0x33b45ea82631021 0x1334001818b010a 0x132c0f082e30386 0x328c38c40038026)) (q (w 0x1f640398065005a 0x133426581ff0296 0x29e651802c810b 0x3163e7863f0e1e) (w 0x2141a68adb05c2 0x13342648cc70996 0x65c299818d0006 0x63458580fd00b2))) (q (q (w 0xa7a042c00305c2 0x76a0a5c1fd030a 0x2e601e80b90ad6 0x5f62b386c50ba1) (w 0x2c2c0cb84690da9 0x2e44e78bfd00b2 0xb841468a53133e 0x331c04287890006)) (q (w 0x2032042c4cd0992 0x4a0c2c73f0552 0x124c1a64085810a 0x200401480bb0a66) (w 0x1fa40cb805507f6 0x1fcc3bc8733198e 0x13342648085192a 0x222014c00305c2))))) (q (q (q (q (w 0xc0e2805b07aa 0x163202dc029006e 0x1e4c3c7878b0f7a 0xb40be86370eee) (w 0x86c0848be1020a 0x2bc15182bd0426 0x494212812d018e 0x294418c85b50182)) (q (w 0xdc4cf805b029a 0xa40e2803d0996 0x132466380930006 0x2d345fe405b899a) (w 0x2942042c4cd0702 0xf42798a010ada 0xe0018029038a 0xc1e9817d133d))) (q (q (w 0x4c049805b010a 0x157c009400380aa 0x4e405c81868053 0xafc00b813b0026) (w 0xc16e84c90b9a 0x75a02dc47d099a 0x352409c8c8106be 0x11cc00984c90b62)) (q (w 0xd9a02dc02900b6 0xf6c01d808909de 0x2f2042cb630077 0x295a044c32902be) (w 0x24e265817d0612 0x14bc00b826b0235 0x300403c8019128a 0x24c1f580890173)))) (q (q (q (w 0xc16e82df0026 0x132402d84cd007a 0x2ee03280c48113 0x4c04980891991) (w 0x702044c00305ba 0x22418d83130ada 0x24e1a5833e8113 0x7f4210821b0a39)) (q (w 0x1cc1c3878e818b 0x286c03c822906d2 0x12fc3398c451196 0x46e15182bd05de) (w 0x3ce459807301e5 0x359458a844d12d1 0x22143d382b100da 0x227442f878f106a))) (q (q (w 0x19bc17782f1195e 0x79c0fa836901e6 0x24c062811b0536 0x133413b88f9018e) (w 0xc5c1c084c90996 0x26b45e1406d86f6 0x32bc502802d039e 0xbc41c1869504ae)) (q (w 0xb7416f805b05de 0xc105820f0112 0x46e10589de8127 0x2e408d80f306d1) (w 0xe040f380930cde 0x180c2d3806d062e 0x4c16f84cd007a 0x132c264800300b6)))))) (q (q (q (q (q (w 0x32bc1c140938112 0x31543c5411b85de 0x1cc3c9878f090a 0x49608d86731196) (w 0x49401689070171 0x169c03683810126 0xf416e80890c06 0x16c00982df099a)) (q (w 0x2e2036c4c90006 0x24e26484cd023a 0xda403983350171 0xc5c1c0806d0126) (w 0x16c00980030112 0x2be2036c4cd0992 0x6440354093870a 0x62c049806b9802))) (q (q (w 0x24e19480bd006e 0x13d45238cbf0aa5 0x1e2c37788f107d2 0x1cc3c9878f0f7a) (w 0x132c1b4809300d6 0x132401c83170702 0x261c0c74039899a 0xe412d80910716)) (q (w 0xdc5ef84f30892 0x1b40c58329017a 0xb7416f801300b6 0xc6c04484cd0006) (w 0xf430185a70626 0x1dec52480ba8073 0x24e31f84c080db 0xb7426580391992)))) (q (q (q (w 0x2e201cc4cd0006 0x15ac664806b80d6 0x4c02d84c90072 0x133400182dd05be) (w 0x3cc4f989cc8073 0x83c096818b039e 0x40415e842103ce 0x286c5ed844f082e)) (q (w 0x152c0168437015e 0x1c447c8cc509f2 0x132c266827714be 0x1e2a05cc3810992) (w 0x1e4c3c78c6f17e2 0x46c33a89b900e6 0xe042a1855b0982 0x17f401c856f0172))) (q (q (w 0xb7c26682dd0112 0x2ee001805b0026 0x246c0958aa90b45 0x26b407f8b9f047e) (w 0x3ce01b81390452 0x46e3c781910ed9 0x45608a819106a1 0xb209dca410afd)) (q (w 0x4ec124824f01e6 0x14a41d4811b022a 0x62c19480bd14a2 0x15bc09c80b90176) (w 0x4c02d855b0bfa 0xc16e803d05be 0x2e601c8089099a 0x2f40a0877f0299))))) (q (q (q (q (w 0x23ac1f540bb8652 0xc16f806a817b 0x1334264805b0026 0x21610d808480d7) (w 0xb40928c5d0696 0x14227805d15ae 0x3ce2658381099a 0x21626684cb0109)) (q (w 0x84432a803b13e5 0x884042842103ce 0x40425f82d900ba 0x132403888f9005a) (w 0x494260403b899a 0xd141c084cd0076 0xee26584c901e6 0xec0a68ca71705))) (q (q (w 0x1ac08384f90b32 0x169c05d80bd063a 0x132c05c86030d8a 0xf416f801300b6) (w 0x224266800305ba 0x14dc4ee403b8072 0x33c2f2406b863e 0x194387814d0e6a)) (q (w 0x1b431c896500d6 0x132c05d831d1992 0x132401e880b100e 0x1d64266877b101a) (w 0xf600182dd05be 0x206c01e8093052d 0x2241c080390076 0xc26584cd05ba)))) (q (q (q (w 0x1d62001c01300b6 0xab415a8755007e 0xee1c688088073 0x1cd201cc0390e55) (w 0xf639587410356 0xba02dc1a30ec9 0x8c009406b899a 0x2c94606831c80db)) (q (w 0x640308c42810b 0x112030c9ad13be 0xba044c03f09a6 0x2c2a049c03f0996) (w 0x24c01640b9807e 0xfc05c894f1952 0x2e401f8cc88173 0xfc26989168173))) (q (q (w 0x1c04136871a8177 0x2f638b87190e0a 0x13fa03cc0790025 0x31619c87af018a) (w 0x33e38c80630cf5 0xce4079cb990025 0x45a080c079040e 0x165c0f98783077a)) (q (w 0x456151803f05be 0x22c405e806300bd 0x26ec016854b0b0e 0x4bc08a815c80bf) (w 0x23e4063805f1436 0x9dc0a7800503f6 0x43208213000e 0x1e4654810118ba))))))) (q (q (q (q (q (q (w 0x2e426984cb0176 0x317410d8005000e 0x84c046405f8026 0x286c0ae816902de) (w 0x1c00283a70a9e 0x236269834b18ba 0x2f643f8abd10f5 0x1e3c42f826d10dd)) (q (w 0x1aec33c890f0066 0xf440bd80bd09ca 0x26ec27d808d0752 0x4151814f0112) (w 0x317413b84d30996 0x1400380b9007e 0xce009802d00be 0x81c19c80f30189))) (q (q (w 0x241c03c40338066 0x4a019c0330402 0x1904019405f98ba 0x10e1e08042811b) (w 0x2e6267808d00a9 0x2f633b83a9115d 0xac060832f0901 0x6c0fd807f02ce)) (q (w 0x2ec01884cf09a6 0x3bc05c803f0316 0x16448680008063 0x1fe07e82a3056a) (w 0x159c2aa89d1045d 0x14011808d1ae6 0xe8428840bb8026 0x8c0468d730176)))) (q (q (q (w 0x1b9a05dc0790026 0x1b7c29085230f92 0x222060c0fd0176 0x2aec48740318062) (w 0x912044c2b508ae 0x92462f40c59192 0x19e448782f3005a 0x331c22885c70de6)) (q (w 0x8c03f80311b06 0x3f458580c10996 0x2ec01f80130dbe 0xc426780328063) (w 0x2bc51840318172 0x9dc523814f0067 0x9dc05588f880ff 0x21cc13687928157))) (q (q (w 0x218c43f874b0177 0x1cfc34f87408183 0x256c09982b50072 0xba42d889bb0182) (w 0x28ba01cc0450b4e 0x79c32a40ef92da 0xafc5b48421049e 0x2e9c07780c101b2)) (q (w 0xb7c5f580630b52 0xb402280930072 0x31c07282210a96 0x2ac5188a1b15ae) (w 0x134c01f8cc50b4e 0x1fc13b80190996 0xb5a019c0330046 0x640198a3100e2))))) (q (q (q (q (w 0xce009803104ee 0xc4023827911f1 0x2e7201cc0130066 0x224373852103fa) (w 0x11402c89bb126e 0x132c0118001198e 0x1e4009805509a6 0xfc0198b0b01fa)) (q (w 0x159c36f8063805a 0xcc6b984030aa2 0xe601c807906ea 0x33c1e88567157d) (w 0xad449b826d0dbe 0xe64016800100b2 0x11442698bfd1ae6 0x8c66384cb1b06))) (q (q (w 0x33a4044c0fd0026 0x134c2658d83132a 0x2c2c01c84f90dce 0xcc01f801300f2) (w 0x79c5a18bee8073 0x90c12384f50492 0x24e291822b0806 0x164055c5a701dd)) (q (w 0x30605780e50b46 0x156c0498047015a 0x8c07e80390062 0x360c4ca80890026) (w 0x1e458584d30996 0x302049c03f0066 0xfc5858047168e 0x2b2a060c0fd0026)))) (q (q (q (w 0x24c47580c106ea 0x4c01180390062 0x132c6c189950112 0xcc03c8b0b09a6) (w 0x274436f4031807e 0x2c2c37380890062 0x132c6c1899500f2 0xc6269803f0066)) (q (w 0x18a01cc4f914ed 0x13e401c86df0eb6 0x1e400980330062 0xce1028c168063) (w 0xe61038aaf053d 0x243a031c21b0a35 0x29ec1ad40898a2a 0x257414a40938632))) (q (q (w 0x33e2288b7a8183 0x3661938451085d 0x1702072c2ad0525 0x339c2f340ef88ae) (w 0x40601f87b1007e 0x80c5ce8217131d 0x40601f87b10202 0x162a035c03f00d5)) (q (w 0xb7c5d341159842 0xbac01ec03d016e 0xc241828bcc822f 0x4965ad802c8237) (w 0x1e2a099c9230bb1 0x1ddc3c787930106 0x9b43ec40838e5a 0x1d1c06987e28277)))))) (q (q (q (q (q (w 0x4ee09d87768283 0x53619383b5149d 0x8c20aecb9d0025 0x4a0afcc8103ae) (w 0x24b400941678b4a 0x1b2c1358a9a82fb 0x6361348b3c830f 0xfc3ea82631775)) (q (w 0x6448d8c42831f 0x9ca0c8c00b000e 0x6c001846f0bbe 0x7060018bea837b) (w 0x2e0200dc1bd0036 0x17e43f441bd8006 0x293c09a870f024e 0x2774188896900ca))) (q (q (w 0x202c3ac80311012 0x6c3bd8023101e 0xbc6648101005a 0x177c2af881c8037) (w 0x1124228881b101a 0x1f3c330880c805f 0x203c40587590036 0x203c017877b0046)) (q (w 0x6e0de80231016 0xba2017c003156d 0x13e401941018006 0x4d610580c88067) (w 0x2adc6a48b1f0abd 0x34c34241bd8046 0xa8c10686fb0a3a 0x57c29a82c90892)))) (q (q (q (w 0x16744a28ab70abe 0x9dc00b826b037a 0x8e011801900aa 0x8e01184fb0379) (w 0x16cc5ef830901b9 0xf7c00184cb1416 0x6f62ef883e82bf 0xbe276815f005d)) (q (w 0x133426589071705 0x2bec00182e5041a 0x2adc276802f09e2 0xf24017c0130006) (w 0x36c5f5415f89da 0xc0af8381099a 0x20fc475876881b7 0x2f7c004800d001e))) (q (q (w 0xbc2ea80130b66 0xc0af89bd09da 0x65c380402f81b6 0x66c39640db8e0a) (w 0x35ca06dc0db035a 0xc2d4415f8006 0x13340018beb00ca 0x210c0018b72835b)) (q (w 0x281a0d6c1ad0996 0x1a9c379811f075a 0x70208fc0130786 0x132c06e41c1899a) (w 0x2adc0d683df0006 0x132469d40dd8006 0x3ec42a41c38006 0x22946198a6081f7))))) (q (q (q (q (w 0x2de407d85df10ca 0x924030802c81f7 0x18661c858100e6 0x148c1be84550161) (w 0x209c3d183270136 0x177c42a887310d2 0x24ec49186d900c2 0x2de407d86c91166)) (q (w 0x2da42c7854309f2 0xc240098ab71ae6 0xc245ef840109ea 0xf7c1c081c101ba) (w 0x132c1d4802f035a 0x4a017c0030992 0x34c39d4061931a 0x4a04dc6c70b12))) (q (q (w 0x167c00940b18b42 0x3ee27c801281bb 0x4a0d6c91b0025 0x16d400941c18b62) (w 0x74e2d980128393 0x4a0ebc27b0025 0x2bdc00941db9432 0x77e46c801283bb)) (q (w 0x4a0f1cac70025 0x296400941e98646 0x7ce57c801283e3 0x4a0fac36f0025) (w 0x2c7c00941ff8d82 0x8162ab80128403 0x4a103cb390025 0x31340094227981a)))) (q (q (q (w 0x8c65c68012845f 0x4a082c1050025 0x3144009423998a6 0x90e66180128477) (w 0x4a125cc810025 0x347c009414f829e 0x95e574801284ab 0x4a133ccef0025)) (q (w 0x51400942698736 0x9c65258012828b 0x4a139c5390025 0x184c009427794a6) (w 0x9ee356801284f3 0x4a142ca1b0025 0x4e400942979a92 0xa7e51880128273))) (q (q (w 0x4a0a5c14b0025 0x214009407180e2 0x1fe03f8012810b 0x4a07ac0f50025) (w 0xcc009401b8036 0x4e01180128067 0x8e59a82ab01f9 0x53a150c22b13dd)) (q (w 0x21ca13ec27d184e 0x264a153c86708a2 0xb743f342af8766 0x1f3c16e8b348563) (w 0x160a0d1c7550346 0xc3ed42b38586 0xada0d5c1ab056f 0xb843e741938326))))))))) (q (q (q (q (q (q (q (q (w 0x1f4a0b2c00302ca 0x6260c4825b0c5a 0x40c480ff02a1 0xc0c58165006e) (w 0x1f3c159877682a3 0x5443aa81ab0326 0x5440d1873082a3 0x1f3c0d882b682cb)) (q (w 0x5940a8873105c2 0x1f3c0d982b682a3 0x5960a8870b05c2 0x31c4485818f0f59) (w 0x1f6c3e784cb0586 0x6840d481a70e62 0x54438581650eaa 0x84c04341518316))) (q (q (w 0x6261098a0c82cb 0x12720a8c15116ed 0x19843bc418f81f6 0x1d5c3f987f50fe2) (w 0x2ed20c9c28d002e 0x19b441641a184ca 0x16a0d1c009001a 0x30dc407405b8362)) (q (w 0x59a0d3c03d00b6 0x108c6a380c30152 0x32bc1278d4a8153 0x6a626987768187) (w 0x1c6a0d5cc131089 0x73c27942418482 0x132c4df41cf879e 0x180c6b942b3874e)))) (q (q (q (w 0x41238bcf0466 0x40c15983790996 0x4240138025000a 0x105418d8ba30062) (w 0x2f82012c0af07fe 0x94265800104ba 0x2bc01881090206 0x73c07f8000804b)) (q (w 0x40c5948ba3004a 0x133c01880af0212 0x1d340f5895e804b 0xcdc3f38891103a) (w 0x110c2188016804f 0x2be1f480c7063e 0x392012c4d30049 0x37c44c40e581a6))) (q (q (w 0x17a441341039046 0xa9413687368213 0x20c44cc87eb194e 0x1a9c48088270212) (w 0x133c41180df1942 0x6740268710839f 0x17b4413404d839e 0x73e03684d4833b)) (q (w 0x136415804d0302 0x20f4119c5df104d 0x134159c003048f 0xade2f087ea809b) (w 0x13415ec4d30ef9 0xefc09a815c858f 0x20c407d82c70a62 0x1343be84d10212))))) (q (q (q (q (w 0x4d60ce87ea809b 0x19a465281e7120e 0x1df406f88990d4e 0x1c420cec82309a6) (w 0x1941d485210c42 0x1a4c47a839f0a1a 0xbec06f88990d46 0x20bc411830105fa)) (q (w 0x178441e4065809a 0x148448389270fd6 0x144c28681e70752 0x1a8c34988f5073e) (w 0xb1e18082fd05f6 0x20ac228807d1071 0xbfc163842b099a 0x2f6415b42c785f6))) (q (q (w 0x20aa15bcbb5107a 0x1c4417981b3099a 0x92412f8261100a 0x14340f38521056e) (w 0x1a4433c89fb0a26 0xb1c1d4839f0d2e 0x67440f80650efa 0xc0417e82fb1046)) (q (w 0x196036804d105e 0x132c415819f0579 0x33d41dd88391a6e 0xb74402867905f2) (w 0x4d441385df107a 0xbec18085130d96 0x20bc03287b303d6 0x17c41cf419d809a)))) (q (q (q (w 0x24ec17e819d103e 0x209c2ef883d0d92 0xbec18081eb0a26 0x13441780650f66) (w 0x93427b8710833b 0xb741cf8805103e 0x8f41248d210752 0x20f42b3819d0442)) (q (w 0x24ec09a88270bbe 0x144c36586c90c3a 0xbec03287b303d6 0x134417830105fa) (w 0x2264069873680cb 0x67603686c71046 0x1cdc154818d1009 0x19c3be87110d8e))) (q (q (w 0x19e3d982a300e6 0x1b415282bb1131 0x248c033881f09a6 0x1ecc0f585130d92) (w 0x20bc146830105f6 0x4d44da8065009a 0xbec4ea404d9afa 0x248c0ce40658602)) (q (w 0x19e3d980650d92 0x20bc039c255048d 0x1ca033c28d00ce 0x1ce0848831051a) (w 0x1b24491806d0205 0x1df4039882f00ca 0x1ecc084883100ce 0x1b2c33c8a2680cb)))))) (q (q (q (q (q (w 0x20d418082fb14c2 0x35a033c2ab009a 0x4340ae8737041a 0x170c2e285210892) (w 0x31c13580b10b4e 0x62c07d8293051e 0x1cda039c6631196 0x9ac0958291021a)) (q (w 0x112413880b1015e 0x25942e185c70b4e 0x3ec14688cb0cc6 0x18c290821d0316) (w 0x1cc0f380f302ba 0x20d412782ed0ce6 0x20bc07d82ab009a 0x20c43d9883900ce))) (q (q (w 0x2c4169806080c7 0x170c2be85a70ab6 0x3ec41c804d106a 0x2e2c2fe80b080e7) (w 0xa3c110826b00c2 0x14840ae81e706ae 0x58446589b900e6 0x19bc339867511b6)) (q (w 0x20bc07d806305e6 0x19441c82ab00ce 0x13441a8805049e 0x18e3d981091062) (w 0x18c11982dd1079 0x241c0094063826a 0x144c41c81e700aa 0x40c35188f514c2)))) (q (q (q (w 0xbec26784d30efa 0x20d441780630602 0x13343be4065809a 0x241c03140678206) (w 0x144c02b81e700e7 0x20ac455869113f6 0xc0417e82fb0992 0x207c0268835105e)) (q (w 0x20aa02bc13500ca 0x24ec49188ab00ce 0x13441a82fd05f6 0x13602b8065103e) (w 0x144c0f380730269 0xbec180804d0d92 0x4d2026cd7d105e 0x1346be8063023a))) (q (q (w 0x249c1b689e0809b 0x5c453288f880af 0x1d403f84d500c7 0xc403c85ed0fd6) (w 0xacc413804d0fa2 0xb74407404d80da 0x8440ef40659102 0x2aac0ee406781e6)) (q (w 0xddc00583ff0006 0x95c18e832d0662 0xc0c07d8389010a 0x1b419f407380ce) (w 0xe2403084cb0102 0x3ec039831900ce 0x10d460d40618006 0xc0c196847880e7))))) (q (q (q (q (w 0x13242e481048103 0x3ec03980dd03ba 0x2aaa039c00300ce 0x1ce03980af81f6) (w 0x1cc0ee85410461 0x3ec0408107062e 0x7cc028800300ce 0x132c083405180c2)) (q (w 0x14607d80510636 0xc6403685310209 0xc18d82070996 0x20603080510a9a) (w 0x1cc0ee806d1835 0x1ce040800300ce 0xd64103820b1759 0xc0c07d8317161a))) (q (q (w 0x1442a6800300ce 0x1ca028c08100c2 0x2d8a028c0510996 0x76c04385ad011a) (w 0x7ec1098219005a 0x17c3208b9f045e 0x130c036814e80bf 0x5bc02f807502aa)) (q (w 0x54c0ab82df02d2 0x8b40fd801080bf 0x2424124813080c3 0x78c030829880cf) (w 0x18bc14e898309f6 0x9ec320807f057e 0x384414806d00ea 0xc40388843005a)))) (q (q (q (w 0x59a030c01300aa 0x1ac41f488b30d32 0xc9c4338c2b01da 0x21543c2867b099a) (w 0x1bc141407180da 0xb414a8ca500d2 0x4bc3538ad70cd2 0x1341668a55085e)) (q (w 0x3294020828280d3 0x24043348aa7052a 0x3041784073809a 0x143c1fb85790142) (w 0x191427a880d0d36 0x16a42528167038e 0x13841f487630772 0x10b45bd84e5098a))) (q (q (w 0x1cc35386bb0d96 0x219c03483250656 0x1c4253808b0702 0x15d4036885510d2) (w 0x79c02a82cd0026 0x175c224824b10ea 0x83403087d90422 0x12743474069809a)) (q (w 0x1a45f985591716 0x4c02a857510d6 0x83410885d30496 0x144113847480d3) (w 0x174c0e98069031e 0x844106824b0bae 0x4c02a857500da 0x1a629a815c80a3))))))) (q (q (q (q (q (q (w 0x98c64e84d31781 0x87c124895f1702 0x270c39f836301a6 0x2154016800108ea) (w 0x10c38c40718fb2 0x8fc12c825b101a 0x1b443380710452 0x22c3c2404390ea)) (q (w 0x10a038c4cd0702 0x92c2e9807103a6 0x1a402a857500c2 0x2d5a021c01300a2) (w 0xb4040c7d91386 0x1f6439f80d317a6 0xb1415f82c9101a 0x23402185d6811b))) (q (q (w 0x154009805100d2 0x5ca021c06d10aa 0x104428780d3030e 0x423a89c30e7e) (w 0x21ac0368855005a 0x172410284f50fb2 0x1a4030857500e2 0x85c4c2853f0a42)) (q (w 0x15400980510086 0x1aec037807280e3 0xb6c3c2876316f6 0x1c1c4068719167a) (w 0x1cfc06984530102 0x1b442a88670002 0xb44e187d9059a 0x1334070838080df)))) (q (q (q (w 0x1c4014887500de 0x148410b8985005a 0x1a404680610086 0x15d402a801300a2) (w 0x162a021c06d10aa 0x199c12489350d6e 0x614069829312be 0x114c40687d91386)) (q (w 0x8e402540518e7e 0xafc125887500f6 0x14ec036885500a2 0x20a4021886f03ca) (w 0xe8c064404b8f76 0x77c1058aab03de 0x14ec036815d01f6 0x219c000804a80a3))) (q (q (w 0x133426582c08097 0x4a025c7bb0096 0x10c437804b00a2 0x139466686ba8097) (w 0x72c39f818508a6 0xea4017838f10ce 0x2dbc03e85870fb2 0x14ec406804b04ba)) (q (w 0x20a4021886f03ca 0x1192021c06d10aa 0x2acc54988b908ee 0xbc433882903ca) (w 0x21c1c883e08097 0x2a4c269825b006e 0xb244858c6114f2 0x12c01788670316))))) (q (q (q (q (w 0x219c26687848097 0x203439f8ab3032e 0x13cc29f84b280a3 0xb24080847d0bae) (w 0x219c09f8a9280c3 0x2c14028804b00c2 0x12e021818b1052 0xbc23e8afb00c1)) (q (w 0x6bc293406f8002 0xbdc13187190ffe 0x1bc39f8051058a 0x20a4021818b0096) (w 0x1cbc16d80548087 0x5d409084d3024a 0xbdc1318b05005a 0x1dea025c18b058a))) (q (q (w 0x36c39a870f032a 0x201c1128a0280df 0x2faa038c02f0316 0x13340378071032e) (w 0x2c8c0018189042a 0x1c626684cb0076 0x13cc0e984b702ed 0x133459140739416)) (q (w 0x1ce017807280f7 0x1cc03ec16d1405 0x62c0cb880700e7 0x13340378101005e) (w 0x2343bf8072811b 0xec037807100f6 0xbc2658101005a 0xee025818b099a)))) (q (q (q (w 0x1c611182df00a9 0x1542ef82df1039 0x69c02180710362 0xee025803b007a) (w 0x174c63081d30905 0x914107820d011e 0x1b44a1825b1846 0x2b4439c403d8316)) (q (w 0x96c03e80718efe 0x1334017810100de 0xec025818b007a 0x99c6848c10807b) (w 0x288c29f8367068a 0x1c425b84b301fe 0x404279818900de 0x1b4266802f0996))) (q (q (w 0x1be50581d30316 0x250c12d8c23037d 0x12c01d803d00de 0x2440cd86b88077) (w 0x5e4004800d100e 0xbc279806117da 0x4ac0518235099a 0x87410b812d0a8a)) (q (w 0x25fc2eb81d30a7e 0xb240c58a0b15f6 0x3c0d140098076 0x96c01b808f11fe) (w 0x40c581cf019a 0xf843a98276801b 0x21c12583910512 0xdc6118ca3011e)))))) (q (q (q (q (q (w 0x34269847f0592 0x11f40c58001160a 0xf601d800908ee 0x20b440381b30e25) (w 0x44115827c8097 0x27bc07181f71542 0x2dbc037c06d048a 0x3401e80e70096)) (q (w 0x11f40c58001160a 0xf601d800908ee 0xa8419e8b850021 0x12c071801304ce) (w 0x82c12d821501ce 0x2c1400684d3007a 0x11dc23f847d0002 0x1b40c5803b0012))) (q (q (w 0x6e40378bc28013 0x329c02a400d806e 0xee0008013006f 0x4040e281bd00c1) (w 0x11f42eb821718e2 0xb2401d8003005e 0x11b428e402f8086 0xee29a82bf03fa)) (q (w 0x177c5f5808b10a5 0x132c001804300aa 0x120a01ec4cd0026 0x3dc4db81e5062a) (w 0x17b464d404b84ca 0x2a12030c1d505b6 0xedc2ef84a31866 0x18426981b7024a)))) (q (q (q (w 0x8dc01f806d002e 0x15541d2802a80e3 0x1ed416981d70022 0x71c56281cf05ce) (w 0xbdc01f806d0b06 0x1c1c2d4402b91d6 0xaec0a084d3024a 0x148410e802b00e2)) (q (w 0x106c2e98be302e6 0x5c00480430822 0xfc22482c505ee 0x30bc2b988eb010a) (w 0xbc01e804b046e 0x177c315402b80da 0x1ee269858300e7 0x1c40e3805d07dd))) (q (q (w 0x824002807b0576 0x120c1b08363043e 0x15cc47580850056 0xfc0218449185e) (w 0x1b4017803d0096 0xae16282f7046e 0x177c5d3826d1101 0x71c1738c6b00bb)) (q (w 0x128c507407d8b06 0x6dc12881250356 0x18413f824109a6 0x24021807d00e2) (w 0x8dc01f8017058a 0x1b4017803d0096 0x12c03d82ba8097 0xac65b85d70a42))))) (q (q (q (q (w 0xfc162804305ee 0xa02015c06d005e 0x98c03984d300ba 0xfc00b80430056) (w 0xae036802f007a 0xae01582dd00a9 0x4c01580370059 0x1b410082968057)) (q (w 0x7c17a8a34806f 0x203c39a868b0f9e 0xa3c5218a208097 0x186177866f02c2) (w 0x1843ed8ac309c1 0x12c1778677126a 0x5c0f4805505be 0x10c15182bf173e))) (q (q (w 0x214224802b0012 0xf461781c10272 0x152c18c806d005e 0x9ac01b8013143a) (w 0x12e014841102fa 0x30c3a38a43188d 0x134c35440618a42 0x205c00d801f0d06)) (q (w 0x1d400b8061101e 0xac004805505be 0x5f4135855b0892 0x8fc0f4824b0a42) (w 0xf2c13c804b04e6 0x1b4017803d185e 0x28742a581c10272 0xa42088013006e)))) (q (q (q (w 0x524425401f8632 0x1e3c33284d311ea 0x1f8c0a0826d0526 0x1d1c43d888d1726) (w 0xfa4135817c8097 0x25ac0b0842d0522 0x1d0c0a4809a80c3 0x18415d80d309a6)) (q (w 0x22cc11b806d002e 0x9b40d487d480e3 0x1c43ed8731153e 0x243c33786751372) (w 0x5c02a81f50ab6 0x49c272407180da 0x1843bd86b109a6 0x1cd434587cf04da))) (q (q (w 0x13d40258071101e 0x152025c06d002e 0xafc025802d17a6 0xd741b0824b0546) (w 0x21413c801f0906 0xdc00985430796 0x7042248c2f0272 0x24021806d0052)) (q (w 0x7e015803d005e 0x2e9c3f380d3004d 0x1545e9802d0bbe 0x7c00b80090086) (w 0x173409c80850056 0x1b4017803d185e 0x13c52687e6804f 0xb4014c5df174e)))))))) (q (q (q (q (q (w 0x9c2c3854b047e 0x30bc0218205010a 0x1b400b802f007a 0x83410d82a3003e) (w 0x5842e681390426 0x1aac40e40278026 0x10c2ef88810e9a 0xac00f803d005e)) (q (w 0x9e013866f0546 0x4a01bc5df0085 0x20fc0368c2f010a 0xbc01e801f006e) (w 0xecc2828b688097 0x30cc0a688dd0b52 0x9b43ca84d310a6 0x2074069804b1122))) (q (q (w 0xdc440883f0e9a 0x1b400b802716ea 0xf401780090086 0x9e224801f0056) (w 0xde0768491055d 0x14144e885e30e51 0x214c6198037113e 0x10c136879509a6)) (q (w 0x9c15f84490012 0x1d3441f803d1102 0x1b44328891005e 0x2b413a4009803e) (w 0x52c26980b90536 0x2401d805303fa 0xf4617801f107e 0x9c15f806d005e)))) (q (q (q (w 0x152004c0430bbe 0x2415f897f0c5e 0x1a941c78462804f 0x23740348c328077) (w 0xea41e38571041a 0x14ec352803b0bae 0x20fc50581d300da 0x74c03686a508c6)) (q (w 0x2bc619403b9416 0xec44f83b311ba 0x1745f584d310a6 0x1d3440e87e70026) (w 0x9c03680171102 0xf4015801f0012 0x10c2ef8043005e 0x30cc04b80ee8013))) (q (q (w 0x2ab2009c8a50e9a 0x7e026849b0932 0x4c013c0fb0461 0x17b455b81ad0012) (w 0x21d40d880991ae6 0x13343a688651102 0x8dc41f86c709a2 0x1e3f3800b000e)) (q (w 0x30cc01489610bb1 0x2e14688750216 0x3ec4328183029d 0x134c0058007156e) (w 0x135c432805d0f2a 0x6c414688750216 0x24f411840078552 0xc7c0994013914a))))) (q (q (w 0x22940098ac90cce 0x2adc04c80fb0012 0x42c43286d701a6 0x13d40b88b2e8027) (w 0xa540a4822104d6 0x187433488f500ce 0x176415186a70d46 0x2244619804f0016)) (w 0x207426988530026 0x1743ca8ab7000e 0x35cc43a810b09ae 0x1e43280d3051a)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15033811097),(1,2072801),(3,76170222400684869493841945),(4,2039922),(6,480375747861562143590304587914),(11,14362787926),(12,1917106),(13,105563720745024),(14,1349335297463611990350640413746811213680492578),(15,2515308503280075556285756197109812),(17,102266795728953),(18,14161666199),(19,1135043461311684786),(22,1425454),(24,1695927),(25,129208119844999),(27,2292167330180540375683442506514464),(28,1040455771018674311),(30,16711950450),(31,1581239),(34,1008911880251703329),(35,102264380407942),(38,67),(39,1135033562148757543),(40,105563317551137),(42,2039994),(43,871586261218094943512927412312),(44,12483493912),(45,1008892082800304153),(47,842273747042017435),(49,8670992134575521939615),(50,1008909129190473792),(53,100615984775215),(54,215),(55,58639617658882097606271129),(58,12550856883),(59,193138595101796551330933850118),(60,1917111),(63,124259176767671),(64,4665404853169659186734289431765014),(65,5030631862444421202007187568058398),(68,279803768576604373966018437152),(69,129205166268447),(73,60755865068537200627622038),(74,708186330525489717430808944659),(75,6957173539756478022558477596229657),(76,115),(78,139103925919808),(79,2028471242300489109506482273075206),(83,12282109998),(84,134705342283925),(85,606658326991625831150218641433),(88,16376414386),(90,37222278560231238344995998788914118792),(91,1008911882130751521),(93,9150296695278270079001),(94,1445770385861312544),(95,12987070831177367224352),(98,15975668589031089176608),(101,1916992),(103,106390084357094681826557981),(104,129205569806511),(106,1139543212647907503),(108,103367622153040725921095702),(110,16376414418),(114,11437526309087280939033),(119,12618117929805699014681),(120,138555110105305),(122,100616455315603),(124,36573216146142265327476761),(125,15772475619),(126,1523832),(127,11745239175),(130,8671014676764995207368),(135,138552289910815),(138,132505111232687),(139,1008889883777048600),(140,1396214294534086678),(141,129205704024239),(142,129208119943343),(143,463044887513483506840194244633),(145,299615645461932311582196629529),(155,837756402578743323),(157,6715326464903554187289),(158,129205167054993),(162,8671010163818981941382),(167,124259176693906),(168,12214255649),(172,1917121),(173,36574286124867380379582496),(174,129208187412646),(175,1843386),(176,3383607),(178,833253901725696136),(181,710614156725252678529719926816),(184,1058448728715944075),(185,16376283314),(189,8486511197881273352294),(191,12986944724889504055321),(200,128655881101459),(201,554661821994100195746759786551),(208,1139543212648366273),(211,1008911880117485601),(214,873801144060690566),(218,85770296369245),(225,1843286),(228,16980549845),(231,15034073246),(232,1271282688770091462077457424766480533688680471),(235,12550824083),(240,13825949774),(248,15168348338),(255,134155586945236),(256,15168381141),(280,138555109949618),(285,9298276034512613212343),(289,16913465539),(297,26296202859679909463449626),(308,134155586715830),(310,436899197472727065),(312,134156191064274),(315,13087752374),(320,12953305118),(322,102816619511962),(335,12550856854),(336,15772016779),(339,1117015858930720855),(344,869297544634531894),(348,5030631862445970836599073125040158),(349,963870386419859479),(387,128652659474566),(390,9150449853955188408377),(400,3579060206902842753046),(414,1035945575865450695),(425,29319698112917294823981078),(444,128656552321162),(462,15705309280),(483,1085484072456282306),(486,8855446081008154804368),(501,1917123),(526,1139543212648317134),(593,138553498763357),(595,963870381855465495),(599,2515266406971510306941989988876316),(608,15772114990),(637,15705358563),(643,206716307021912),(648,139104396075216),(661,26296534905579584641818650),(663,16644915320),(675,544988887400325145),(701,15237447501882203758617),(712,1819518576525467666),(748,12618009843414642122777),(749,1058470170803527819),(771,873798943695364234),(775,12483428368),(781,12987052816778924843040),(787,3514649),(788,3547417),(805,12550824111),(812,14942313105852063088706),(813,1825580289944514897476308764278790),(817,3449143),(820,3547447),(828,3547457),(842,1116998272919207993),(847,3579078226246335963158),(867,11678245017),(879,16107651184),(880,12618009843415447429145),(883,15436562534),(893,15704719384),(994,12550791307),(1092,9150593984536695742522),(1115,3383583),(1119,4464580488031405129753),(1125,3449209),(1130,299616552525258935523852427281),(1134,29319661219450040407744537),(1143,3088743),(1148,12282380438),(1157,106114617442457),(1161,1117015867454570701),(1178,3514721),(1185,1008911879848984609),(1186,15704965174),(1187,1008892636516057146),(1201,16926990787607296603275286),(1205,3383639),(1211,3514655),(1218,1058448728581857446),(1225,29319698112943136233275424),(1226,864793393640513569),(1231,1917114),(1233,15503745190),(1245,1117015867252736089),(1256,16174735535),(1257,13872496542762075086873),(1262,8486466157489234174016),(1267,2398328961401299927062),(1274,12416573606),(1280,16175169744),(1283,13872496542762007986201),(1301,1896081970556502072),(1302,1072180897788982561040507330582),(1319,29319698144468883111936022),(1322,26599578080272879938953242),(1328,13208413754460270772294),(1334,824246153117778006),(1347,1544765462205054998),(1350,2398328948755641090070),(1363,10551929453568162258970),(1371,2064618),(1374,299615645461891771489036132384),(1375,596758433233301074223644999712),(1380,571996609764109550677863374870),(1386,1116992773347090489),(1387,1058448728716075162),(1388,188570606698528),(1413,12886425664),(1434,12483739702),(1442,571996609764109550677930729494),(1462,12617969311018801094687),(1471,138548666392600),(1472,16913006656),(1474,7305658338148569120903),(1483,8523413693231168536710),(1491,16912678936),(1495,36574175471427282584936465),(1506,11812593799),(1507,127005338452103),(1525,16912728094),(1534,12483543070),(1547,127008761045158),(1551,1058472916629209118),(1554,1135020366399242287),(1557,12987016787981637378080),(1561,9298194954321929101383),(1570,711654513434615946),(1585,936862535504175239),(1589,106115422732318),(1594,100617059246230),(1619,15772115119),(1635,14362820694),(1640,1441218407722131481),(1660,106114617417881),(1665,1693488165703065656),(1668,128658095603887),(1671,299615645461932311582263738393),(1691,1441218405574565920),(1692,37783396393906147640672288),(1695,16913465464),(1721,2064570),(1729,15033909344),(1731,36573585126071831024295968)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2084754 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x220426684cb1849 0x1b465387cb000e 0x2c2003cab71ae6 0x6407d815d1a06) (w 0xa44149826b03ce 0x14ba005c6631196 0x114407e8009194e 0x4e04c84d1002e)) (q (w 0x3ec01981f9172d 0xae266839c8053 0x13340158ca71b05 0x26400440138026) (w 0x4c363802b9376 0x3d2009c4d1099a 0x7ac072402f8406 0x1b401884d48067))) (q (q (w 0x2fc143801e8077 0x232c35885c509c2 0x94c31c88b70692 0x37c5538a5506a6) (w 0x76026801c8087 0x1962025c04d095d 0x13432d4053809a 0x18602681d080bb)) (q (w 0xa12026c04d00ed 0x60409b405f80be 0x1a6036814480cf 0x44c04a801500b9) (w 0x46c1f540158082 0xb6c3b14041808e 0x1c64ca8d8280bb 0x5fa026c1ed0099)))) (q (q (q (w 0x5ca039c3a9126a 0x1aec2d386690232 0xaa03bc4e102b6 0x1ee0e1802b80da) (w 0xc03d84571a7d 0x1c3f3407b8056 0x1ea03ec0030bbe 0x2e9c04c802b007a)) (q (w 0x12a015c02b0006 0x1cc33b403d86fe 0x12e2b38d37157e 0x1e40b88a6d11f1) (w 0x1b466380750076 0x16002806880e7 0x3f401f82b51615 0xb4017804680d3))) (q (q (w 0x1b7c30380890072 0x1e407d8005083a 0x264a002c4d303c2 0x761d4801d091a) (w 0x159c20e8abf09ea 0x1b9c1938d0f0dbe 0x1e6c3fb87ed000a 0x134c03c85ed03c2)) (q (w 0x1cc01f80691616 0xbe015803b01fa 0x2afc1d48061149d 0xc9c68786df0ace) (w 0xad403c80050dce 0x20a4421880d0fe6 0x1cc01f802f0f46 0x26401d84d301fa))))) (q (q (q (q (w 0x1e2002cd730056 0x1b403f807500c6 0x1fc03a8062805f 0xbc002403980da) (w 0x19e466840058076 0x2afc1d4817f0d76 0x47a017c2b50ace 0x2ac1384047856a)) (q (w 0x18615a80f907d2 0x18e15a8d390a8d 0x360c02380390f0d 0x203c43f806d10ae) (w 0x141ce8005007e 0x1a601f80b6800b 0x1144a1806b014d 0xc640ff406b807e))) (q (q (w 0x134c03680fb020a 0x1a6034800480e7 0x12411d821902c9 0xb7c14f8607045a) (w 0x6c4416806900be 0x1144a181a700d6 0x1601f80050316 0x1160368061183d)) (q (w 0x22fc0a381430099 0x2042918baf154e 0x21bc3d187f302d6 0x2cd45fe804b04da) (w 0xe64022817b1ae6 0x3f404c81cf0576 0x14036801715aa 0x2c35940458056)))) (q (q (q (w 0x1b7c0918c2b0dce 0x35cc59a804b01a6 0x3f402284d303c2 0x1400b802b15aa) (w 0xb3c543404580da 0x18e418f8aa70bb2 0x34c07d800b1592 0x28b4375400b855a)) (q (w 0x148c36f40498de6 0x171c29081a10097 0x1fcc005817b0092 0xac036828104da) (w 0x2e15680d31ae6 0x1b9c024c0fb1689 0x34c2ec80d9063e 0xeac029404d855a))) (q (q (w 0x274c206826f0b22 0xa440bf84e10a0e 0x19a435886eb0222 0x1a9c4b580970c52) (w 0x134c0f08321009a 0x17bc06982ad0016 0x3f45858d73166a 0x5c04c802b008a)) (q (w 0x2e4cf806d000a 0x1dc35883e90af5 0xd3c00f404589c2 0x2fc2838a070516) (w 0x1bac088811309c2 0x1a9c4b586290d62 0x7e06985d9149e 0x20c15c813d0059)))))) (q (q (q (q (q (w 0x21bc55e84c080a7 0x1240bd805304da 0x25c01785d9063e 0x2ec031813b000e) (w 0x5c04c802b0576 0x2b5400582cd00da 0x22444e402f800a 0x2144653841d005a)) (q (w 0xea4288889c80a7 0x223c19388dd006e 0x177c452805301f6 0x5c43987e510a2) (w 0x2243f1405380da 0x1f54653841d005a 0x159c00e8abe80bf 0x1f7c1938d0f0fc6))) (q (q (w 0x1f9c02f84f501f6 0x18c3cc87dd0faa 0x151a00ec06d002e 0x7404b86e10912) (w 0x1b400b8063059a 0x124435401d8056 0x25c2ec80d9063e 0x7442187d901a6)) (q (w 0xbc269805300c6 0x1b400b80990056 0x1456a800b059a 0x34c13589e6803b) (w 0x1b400b89450032 0x7600e800515aa 0x6b2017cc6b0ef5 0xce41d280270bb6)))) (q (q (q (w 0x52013c0fb0092 0x189c4bb8935019e 0x13c01989630cce 0x9c0bd80d1005a) (w 0x20a440682dd10ea 0xab4017826d0f46 0x73c15d80bb0276 0x1b400280170056)) (q (w 0x5600e800b059a 0x206c2ef82dd1149 0xac43e7402790e6 0x277416e8c32805f) (w 0xab400f831f0092 0x5c2ef802f01a6 0x2a1c2ec401f80da 0x124118831f04d6))) (q (q (w 0xce15680d301f6 0x1ac416d81b509c1 0xcc43580d912d6 0x203406982dd10ea) (w 0x134c00f88430fb2 0x740138099002a 0xac00280170016 0xb6c251401580da)) (q (w 0xab4022809d1702 0x9c2ef802f01a6 0x1400b800b003a 0x2e00a806d0056) (w 0x5400581591019 0x142c515400b803a 0x1e1c55389630c72 0x21dc193884509a6))))) (q (q (q (q (w 0x10b418f84930092 0x17b42ef809701de 0x34c1568867073a 0xac005887f0fb6) (w 0x1b400280170132 0x206c16d80fc8017 0x2c0d881a50ee2 0x15c02586e6802b)) (q (w 0x171c2d3852100e6 0x25ac35886eb13a6 0x35cc26981e1009a 0x69a00ec2ad17fa) (w 0x14200fc2dd05be 0x54400385df00ba 0x7c00581a5000a 0x5440158015003a))) (q (q (w 0x6640368005002e 0x2c0d880cb0016 0x1944a3805a800b 0x219c6c185ed0bbe) (w 0x1f62002c00b000a 0x11c5f5400780fa 0xfc5c084cd02be 0xc69f80070006)) (q (w 0x210a003c0050386 0x57c03e8beb0116 0xa3426584cd0006 0xc55b8005000e) (w 0xb7c3994005800a 0x1cfc34f872b0bda 0x145d380050056 0x1c01882ba800f)))) (q (q (q (w 0x1cb4036874109aa 0xc5d34007800a 0x162003c005000e 0x2e00280070072) (w 0x22402c811d0059 0xac07d841d0e8e 0x1cd426681170e82 0x1400384d30e76)) (q (w 0x2afa00ac00b0d2a 0x1d1c2b38d37017a 0x543a18327006e 0x1b439e874b0056) (w 0x1cd426681170e82 0x1c39f84d30e76 0x2c34a80050e62 0x1e002873f16fe))) (q (q (w 0x1400382dd00b1 0x1437d8005174e 0xa4a002c0990012 0x452003c0c503ce) (w 0x242c002400b84ba 0x140c5890a802b 0x200200bc0050002 0x2cd200ec7cd0326)) (q (w 0x19c01880230a56 0x73c0368cc70036 0x1e33480068037 0x13941a48021013d) (w 0x24d42178b6d0526 0x2b64254814702c2 0x361c546866f0cee 0x186a00fc2ab1a6e))))))) (q (q (q (q (q (w 0x1a9c35d8b6d0916 0x222406f8043000e 0x1fa43fb8801061a 0x404c87f50f9a) (w 0x860368cc7000a 0x2c13481c9078d 0x9dc12e80d51a12 0xec2f680208017)) (q (w 0xd24202803c8043 0x10bc5b684e50c36 0x7c00386a70d76 0x1fcc43982a70556) (w 0x21a443387d9094e 0x4010880d0f46 0x58c0368cc7000a 0x1c402a803b0036))) (q (q (w 0x2c173400797fa 0x73c002800119f2 0x52005c007007e 0xd4c1e08719039a) (w 0x17b425382a710de 0x5c66380050002 0xfc00e80670016 0x33e46c1806d000e)) (q (w 0xa0400380050002 0xa2003c055000e 0x14000899f00da 0x1ba005c00709a6) (w 0x44e8825d04ee 0x561718005000e 0xc9c2e388ef14c1 0x1b9c36f80230a46)))) (q (q (q (w 0x5e58580fd03c2 0x1400080eb18e9 0x96c006401b800e 0x1b7c46a82a10c1e) (w 0x2c2c07e899f0dce 0x169c13b80050002 0x4c00b84f504d2 0x1c269800b002a)) (q (w 0x360c00d806d198e 0x6ec48580008017 0x1e00280070016 0x640d682d3178d) (w 0x7e44d18c1701f6 0x1c00280010f8a 0x3665384fa8017 0xf1c50085fd0461))) (q (q (w 0x3c0eb81f10162 0x1f1412e8bc5060e 0xf346314013994e 0x244c100848106f2) (w 0x9406e80a9025a 0xd410981d9016a 0x1b40088bc501fe 0x40038ca7039e)) (q (w 0x4c1f58191000a 0x73c3e2800d194e 0x2c00380050002 0x1f1402080108027) (w 0x560028001000e 0x1c653800f0321 0xcf2007c0050002 0xd44fa8b850126))))) (q (q (q (w 0x53c00a80e903ee 0x4c269800d001e 0x1c002800100da 0x3e04c80090016) (w 0x34036864b029d 0x1400080070016 0x75c16f82308027 0x264004800d0026)) (q (w 0x4003800b001e 0x3c4094400d800a 0x2cc052820f02e6 0x13ec56b8985188a) (w 0x2f1400881ad0462 0x2416182590486 0xb7404c800b0f8a 0x4003800d05b6))) (q (w 0x6ec4854007800a 0x14000800d000e 0x2ada002c15f0003 0x140008003194e) (w 0x132c001810e800b 0x2fac002802d0002 0x84cd0006 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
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
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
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
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s2084754 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4063,(R u1 Z15 1),(R u1 Z15 1)⟩,Z960,Z2117,(R u94 Z3223 94)⟩,⟨⟨Z393,Z4140,Z393,Z393⟩,(R (R Z1286 u81 81) u90 90),Z2270,Z3635⟩,⟨Z560,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2551 18) 34),Z3895⟩,⟨Z724,(R u34 Z1917 34),(R (R Z2884 u55 55) u64 64),Z3969⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4080,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1023,(R u98 Z2161 98),Z3385⟩,⟨⟨(R u1 Z426 1),Z4165,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1393 u95 95) u123 123),Z2338,Z3719⟩,⟨Z610,Z1751,Z2647,Z3913⟩,⟨Z788,(R u111 Z1986 111),(R (R Z2960 u123 123) u125 125),Z3995⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4103,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R Z1178 u71 71) u119 119),(R u111 Z2209 111),Z3488⟩,⟨Z498,Z1430,(R Z2377 u109 109),Z3774⟩,⟨Z628,Z1795,(R Z2694 u114 114),Z3931⟩,⟨Z814,Z2031,(R (R Z3092 u59 59) u64 64),Z4028⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4121,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1218,Z2242,Z3572⟩,⟨Z532,(R u94 Z1542 94),(R (R Z2458 u47 47) u64 64),Z3831⟩,⟨(R Z668 u109 109),(R u98 Z1839 98),Z2768,Z3950⟩,⟨(R u18 (R u1 Z840 1) 18),Z2058,(R u63 (R u61 Z3128 61) 63),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4067,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z969 u81 81),(R u34 Z2128 34),Z3319⟩,⟨⟨(R Z401 u71 71),Z4151,(R Z401 u71 71),(R Z401 u71 71)⟩,(R u18 Z1303 18),(R u61 Z2282 61),Z3658⟩,⟨Z564,(R u98 (R u65 Z1695 65) 98),Z2594,Z3900⟩,⟨(R (R Z771 u71 71) u95 95),(R u98 Z1937 98),(R (R Z2909 u119 119) u128 128),Z3973⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4084 u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1064,Z2172,Z3439⟩,⟨(R u65 Z441 65),Z1400,Z2343,Z3726⟩,⟨Z615,Z1765,Z2664,Z3917⟩,⟨Z792,Z2011,Z2966,Z4013⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4108,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1182,Z2223,Z3496⟩,⟨Z513,(R u84 Z1440 84),(R u127 (R u111 Z2414 111) 127),Z3791⟩,⟨Z633,(R u34 Z1800 34),Z2732,Z3937⟩,⟨Z818,Z2041,Z3111,Z4032⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4125 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1228,Z2253,Z3579⟩,⟨Z543,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u111 Z2463 111),Z3854⟩,⟨(R u94 Z700 94),Z1852,Z2782,Z3955⟩,⟨Z934,Z2064,(R u63 (R u61 Z3138 61) 63),Z4050⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4071,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R u84 (R u82 Z1000 82) 84),(R u98 Z2145 98),Z3325⟩,⟨⟨Z405,Z4157,Z405,Z405⟩,(R (R Z1364 u31 31) u59 59),(R u61 Z2293 61),Z3683⟩,⟨Z588,(R u98 Z1730 98),(R (R Z2619 u55 55) u59 59),Z3904⟩,⟨Z780,(R u98 Z1944 98),(R u61 Z2919 61),Z3978⟩⟩,⟨⟨⟨Z172,Z4093,Z172,Z172⟩,(R (R Z1072 u81 81) u86 86),(R (R Z2196 u47 47) u59 59),Z3452⟩,⟨(R u65 Z449 65),Z1407,Z2367,Z3758⟩,⟨Z619,Z1780,(R u84 Z2680 84),Z3923⟩,⟨Z796,Z2017,Z2992,Z4019⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4112,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1192,Z2229,Z3506⟩,⟨Z521,(R (R Z1468 u30 30) u31 31),(R u127 (R u111 Z2427 111) 127),Z3813⟩,⟨Z646,(R u34 Z1813 34),(R (R Z2747 u119 119) u125 125),Z3941⟩,⟨Z822,Z2047,(R (R Z3118 u123 123) u128 128),Z4036⟩⟩,⟨⟨⟨(R u7 Z318 7),(R Z4130 u109 109),(R u7 Z318 7),(R u7 Z318 7)⟩,Z1248,Z2259,Z3615⟩,⟨Z547,(R (R (R Z1630 u30 30) u31 31) u64 64),(R u111 Z2470 111),Z3863⟩,⟨Z706,Z1881,(R (R Z2804 u86 86) u114 114),Z3959⟩,⟨(R Z940 u20 20),Z2076,(R u61 Z3182 61),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4076,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 (R u82 Z1010 82) 84),(R u98 Z2154 98),Z3335⟩,⟨⟨(R u1 Z420 1),Z4161,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1381,Z2330,Z3691⟩,⟨Z597,(R u98 Z1736 98),(R (R Z2641 u119 119) u123 123),(R Z3908 u109 109)⟩,⟨Z784,Z1958,Z2947,Z3983⟩⟩,⟨⟨⟨Z185,Z4099,Z185,Z185⟩,Z1130,(R u111 Z2201 111),Z3463⟩,⟨Z459,Z1426,Z2371,Z3763⟩,⟨Z624,Z1791,Z2690,Z3927⟩,⟨Z808,Z2025,(R (R Z3016 u90 90) u114 114),Z4023⟩⟩,⟨⟨⟨Z277,Z4116,Z277,Z277⟩,(R u84 Z1213 84),Z2235,Z3557⟩,⟨Z528,(R (R Z1499 u95 95) u125 125),Z2446,Z3826⟩,⟨Z656,(R u98 Z1828 98),(R (R Z2752 u119 119) u125 125),Z3946⟩,⟨Z827,Z2054,(R Z3123 u128 128),(R Z4040 u109 109)⟩⟩,⟨⟨⟨Z353,Z4136,Z353,Z353⟩,Z1277,Z2266,Z3619⟩,⟨Z555,Z1659,Z2525,Z3873⟩,⟨Z715,(R Z1903 u109 109),Z2878,Z3965⟩,⟨(R u84 Z950 84),Z2093,(R (R Z3203 u30 30) u64 64),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4064,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z961,(R u34 Z2119 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z394,Z4143,Z394,Z394⟩,(R u18 Z1290 18),Z2271,Z3639⟩,⟨Z561,(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2557 18) 34),Z3896⟩,⟨(R u7 Z735 7),(R u34 Z1922 34),Z2901,Z3970⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4081,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1038,(R u98 Z2163 98),Z3432⟩,⟨⟨(R u65 Z434 65),Z4166,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1394,Z2339,Z3721⟩,⟨Z612,Z1752,Z2652,Z3914⟩,⟨Z789,(R u111 Z1989 111),(R (R Z2961 u123 123) u125 125),(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4104 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2211,Z3491⟩,⟨(R (R Z510 u66 66) u90 90),(R u84 Z1437 84),(R Z2378 u109 109),Z3784⟩,⟨Z630,Z1796,Z2700,Z3934⟩,⟨Z815,Z2033,(R (R Z3093 u59 59) u64 64),Z4029⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4122,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u84 Z1225 84),Z2243,Z3575⟩,⟨Z539,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R (R Z2459 u47 47) u64 64),Z3832⟩,⟨Z671,(R u98 Z1840 98),Z2776,(R Z3951 u109 109)⟩,⟨(R u18 Z894 18),Z2059,(R u63 (R u61 Z3135 61) 63),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4068,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u84 (R u82 Z997 82) 84),(R u34 Z2134 34),Z3321⟩,⟨⟨(R Z402 u71 71),Z4153,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u18 Z1308 18),Z2283,Z3661⟩,⟨Z565,(R u34 Z1720 34),Z2604,Z3901⟩,⟨Z777,(R u98 Z1938 98),(R (R Z2910 u119 119) u128 128),Z3975⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4085,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1065,(R (R Z2191 u47 47) u59 59),Z3445⟩,⟨(R u65 Z443 65),Z1401,Z2344,Z3733⟩,⟨Z616,Z1766,(R Z2673 u20 20),Z3918⟩,⟨Z793,Z2013,Z2977,Z4015⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4109,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1184,Z2224,Z3498⟩,⟨Z517,(R Z1443 u90 90),(R u127 (R u111 Z2416 111) 127),Z3792⟩,⟨Z634,(R u34 Z1810 34),Z2733,Z3938⟩,⟨Z819,Z2043,Z3112,Z4033⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4127 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1235,Z2254,Z3591⟩,⟨Z544,Z1606,(R u111 Z2465 111),Z3858⟩,⟨Z702,Z1854,Z2787,Z3956⟩,⟨Z935,Z2065,(R u63 (R u61 Z3139 61) 63),Z4051⟩⟩⟩,⟨⟨⟨⟨Z88,Z4073,Z88,Z88⟩,(R u84 (R u82 Z1007 82) 84),(R u98 Z2148 98),Z3327⟩,⟨⟨Z406,Z4158,Z406,Z406⟩,(R (R Z1366 u31 31) u59 59),(R u61 Z2295 61),Z3684⟩,⟨Z590,(R u98 Z1731 98),(R (R Z2620 u55 55) u59 59),Z3905⟩,⟨Z781,(R u98 Z1948 98),(R u61 Z2930 61),Z3979⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4094,(R u84 Z173 84),(R u84 Z173 84)⟩,(R (R Z1074 u81 81) u86 86),(R u111 Z2197 111),Z3458⟩,⟨(R u65 Z450 65),Z1410,Z2368,Z3760⟩,⟨Z620,Z1781,Z2681,Z3924⟩,⟨Z797,Z2019,Z2994,Z4020⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4113,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1196,Z2230,Z3524⟩,⟨Z522,(R u94 Z1478 94),(R u127 (R u111 Z2428 111) 127),Z3816⟩,⟨Z647,Z1824,(R (R Z2748 u119 119) u125 125),Z3943⟩,⟨Z823,Z2051,(R (R Z3119 u123 123) u128 128),Z4037⟩⟩,⟨⟨⟨(R u7 Z320 7),(R Z4131 u109 109),(R u7 Z320 7),(R u7 Z320 7)⟩,Z1260,Z2261,Z3616⟩,⟨Z548,(R (R Z1631 u31 31) u64 64),(R Z2487 u128 128),Z3864⟩,⟨(R u94 Z709 94),Z1888,(R (R Z2805 u86 86) u114 114),Z3960⟩,⟨(R Z941 u20 20),Z2077,(R u61 Z3183 61),(R Z4055 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4077,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 (R u82 Z1011 82) 84),(R u98 Z2157 98),Z3337⟩,⟨⟨(R u1 Z421 1),Z4162,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1389 u95 95) u123 123),Z2331,Z3697⟩,⟨Z598,(R u98 Z1739 98),(R (R Z2642 u119 119) u123 123),Z3909⟩,⟨Z785,(R u7 Z1965 7),Z2948,Z3985⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4100,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u7 Z1135 7),(R u111 Z2203 111),Z3464⟩,⟨Z460,Z1427,Z2374,Z3764⟩,⟨Z625,Z1792,(R u84 Z2691 84),Z3928⟩,⟨Z809,Z2026,(R (R Z3017 u90 90) u114 114),(R Z4024 u109 109)⟩⟩,⟨⟨⟨Z288,Z4118,Z288,Z288⟩,(R u84 Z1214 84),Z2236,Z3559⟩,⟨Z529,(R u94 Z1529 94),Z2448,Z3828⟩,⟨Z658,(R u98 Z1829 98),Z2753,Z3947⟩,⟨(R u18 (R u1 Z833 1) 18),Z2055,(R u63 (R u61 Z3125 61) 63),Z4041⟩⟩,⟨⟨⟨(R u7 Z358 7),Z4137,(R u7 Z358 7),(R u7 Z358 7)⟩,Z1280,Z2267,Z3620⟩,⟨Z557,(R u34 (R u1 Z1663 1) 34),(R (R Z2537 u81 81) u114 114),Z3874⟩,⟨(R u94 Z716 94),Z1905,(R (R Z2880 u55 55) u64 64),Z3966⟩,⟨(R u84 Z951 84),Z2100,Z3220,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4065,(R u65 Z24 65),(R u65 Z24 65)⟩,Z962,(R u34 Z2122 34),Z3317⟩,⟨⟨Z398,Z4145,Z398,Z398⟩,(R u18 Z1296 18),Z2273,Z3641⟩,⟨Z562,(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2560 18) 34),Z3897⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1932 98),(R (R Z2906 u119 119) u128 128),(R Z3971 u109 109)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4082,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1048,Z2166,Z3434⟩,⟨⟨(R u65 Z437 65),Z4167,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1395,Z2341,Z3722⟩,⟨Z613,Z1754,Z2653,Z3915⟩,⟨Z790,(R u111 Z1995 111),(R (R Z2964 u123 123) u125 125),Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4105,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u111 Z2214 111),Z3493⟩,⟨(R (R Z511 u66 66) u90 90),(R u84 Z1438 84),(R Z2379 u109 109),Z3787⟩,⟨Z631,Z1798,(R u61 Z2705 61),Z3935⟩,⟨Z816,Z2034,(R (R Z3094 u59 59) u64 64),Z4030⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4123,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u84 Z1226 84),Z2247,Z3577⟩,⟨Z541,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R (R Z2460 u47 47) u64 64),Z3848⟩,⟨(R Z694 u30 30),(R u98 Z1841 98),Z2778,Z3952⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2060,(R u63 (R u61 Z3136 61) 63),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4069 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u84 (R u82 Z998 82) 84),(R u34 Z2135 34),Z3323⟩,⟨⟨(R Z403 u71 71),Z4154,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1341,(R u61 Z2284 61),Z3670⟩,⟨Z572,(R u34 Z1723 34),(R (R Z2615 u55 55) u59 59),Z3902⟩,⟨Z778,(R u98 Z1942 98),(R Z2911 u128 128),Z3976⟩⟩,⟨⟨⟨Z141,Z4086,Z141,Z141⟩,Z1069,(R (R Z2193 u47 47) u59 59),Z3449⟩,⟨(R u65 Z446 65),Z1404,Z2345,Z3745⟩,⟨Z617,Z1778,Z2678,Z3919⟩,⟨Z794,Z2014,Z2978,Z4017⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4110,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1190,Z2226,Z3500⟩,⟨Z518,Z1447,(R u127 (R u111 Z2418 111) 127),Z3799⟩,⟨Z643,(R u34 Z1811 34),Z2736,Z3939⟩,⟨Z820,Z2044,Z3113,Z4034⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4128 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1238,Z2255,Z3613⟩,⟨Z545,(R (R (R Z1628 u30 30) u31 31) u64 64),(R u111 Z2466 111),Z3860⟩,⟨(R u94 Z703 94),Z1867,Z2793,Z3957⟩,⟨Z937,Z2067,(R u63 (R u61 Z3140 61) 63),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4074,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 (R u82 Z1008 82) 84),(R u98 Z2151 98),Z3328⟩,⟨⟨(R u1 Z411 1),Z4159,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1367 u31 31) u59 59),(R Z2298 u47 47),Z3686⟩,⟨Z595,(R u98 Z1732 98),Z2630,Z3906⟩,⟨Z782,(R u98 Z1949 98),(R u61 Z2931 61),Z3980⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4095,(R u84 Z175 84),(R u84 Z175 84)⟩,(R u18 Z1089 18),Z2198,Z3460⟩,⟨(R u65 Z452 65),Z1413,Z2369,Z3761⟩,⟨Z621,Z1782,(R u84 Z2682 84),Z3925⟩,⟨Z804,Z2020,Z2997,Z4021⟩⟩,⟨⟨⟨Z247,(R Z4114 u109 109),Z247,Z247⟩,Z1197,Z2231,Z3536⟩,⟨Z524,(R u94 Z1479 94),(R u111 (R Z2430 u109 109) 111),Z3817⟩,⟨Z650,(R u98 Z1826 98),(R (R Z2750 u119 119) u125 125),Z3944⟩,⟨Z825,Z2052,(R (R Z3120 u123 123) u128 128),Z4038⟩⟩,⟨⟨⟨(R u7 Z322 7),(R Z4132 u109 109),(R u7 Z322 7),(R u7 Z322 7)⟩,Z1273,Z2262,Z3617⟩,⟨Z550,(R u94 Z1646 94),Z2488,Z3866⟩,⟨(R u94 Z711 94),Z1894,Z2859,Z3963⟩,⟨(R u84 Z948 84),Z2080,(R u61 Z3185 61),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4078,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u84 (R u82 Z1012 82) 84),(R u98 Z2158 98),Z3339⟩,⟨⟨(R u1 Z423 1),Z4163,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1390 u95 95) u123 123),Z2332,Z3706⟩,⟨Z600,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2645 u119 119) u123 123),Z3910⟩,⟨Z786,(R u7 Z1971 7),Z2958,Z3987⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4101,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R Z1151 u31 31) u55 55),Z2205,Z3465⟩,⟨Z471,(R u84 Z1428 84),Z2375,Z3765⟩,⟨Z626,Z1793,(R u84 Z2692 84),Z3929⟩,⟨Z811,Z2028,Z3071,Z4025⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4119,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,(R u84 Z1215 84),Z2239,Z3560⟩,⟨Z530,(R u94 Z1530 94),Z2450,Z3829⟩,⟨(R Z666 u109 109),(R u98 Z1836 98),Z2755,Z3948⟩,⟨(R u18 (R u1 Z836 1) 18),Z2056,(R u63 (R u61 Z3126 61) 63),Z4042⟩⟩,⟨⟨⟨(R u7 Z363 7),Z4138,(R u7 Z363 7),(R u7 Z363 7)⟩,(R (R Z1282 u81 81) u90 90),Z2268,Z3632⟩,⟨Z558,(R u34 (R u1 Z1666 1) 34),(R (R Z2538 u81 81) u114 114),Z3875⟩,⟨(R u94 Z717 94),(R u34 Z1911 34),(R (R Z2881 u55 55) u64 64),Z3967⟩,⟨(R u84 Z952 84),Z2106,(R u94 Z3221 94),Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4066,(R u65 Z25 65),(R u65 Z25 65)⟩,Z963,(R u34 Z2126 34),Z3318⟩,⟨⟨(R Z400 u71 71),Z4149,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u18 Z1297 18),Z2275,Z3652⟩,⟨Z563,(R u98 (R u65 Z1694 65) 98),(R u34 (R u18 Z2561 18) 34),Z3898⟩,⟨(R u111 Z757 111),(R u98 Z1936 98),(R (R Z2907 u119 119) u128 128),Z3972⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4083 u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1063,Z2170,Z3437⟩,⟨(R u65 Z440 65),Z1398,Z2342,Z3724⟩,⟨Z614,Z1763,Z2655,Z3916⟩,⟨Z791,(R (R Z2007 u71 71) u119 119),Z2965,Z4009⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4106,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R Z2220 u123 123),Z3495⟩,⟨Z512,Z1439,(R Z2380 u109 109),Z3789⟩,⟨Z632,Z1799,(R u61 Z2708 61),Z3936⟩,⟨Z817,Z2040,(R (R Z3096 u59 59) u64 64),Z4031⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z4124 u109 109),(R u7 Z310 7),(R u7 Z310 7)⟩,(R u84 Z1227 84),Z2252,Z3578⟩,⟨Z542,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u111 Z2462 111),Z3849⟩,⟨(R Z695 u30 30),Z1850,Z2781,Z3953⟩,⟨Z917,Z2063,(R u63 (R u61 Z3137 61) 63),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4070,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 (R u82 Z999 82) 84),(R u34 Z2137 34),Z3324⟩,⟨⟨(R Z404 u71 71),Z4156,(R Z404 u71 71),(R Z404 u71 71)⟩,(R (R Z1363 u31 31) u59 59),(R u61 Z2286 61),Z3680⟩,⟨Z587,(R u34 (R Z1729 u2 2) 34),(R (R Z2616 u55 55) u59 59),Z3903⟩,⟨Z779,(R u98 Z1943 98),Z2912,Z3977⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),Z4091,(R (R Z164 u2 2) u20 20),(R (R Z164 u2 2) u20 20)⟩,(R (R Z1070 u81 81) u86 86),(R (R Z2195 u47 47) u59 59),Z3451⟩,⟨(R u65 Z447 65),Z1406,Z2354,Z3756⟩,⟨Z618,Z1779,Z2679,Z3922⟩,⟨Z795,Z2016,Z2990,Z4018⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4111,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1191,Z2228,Z3505⟩,⟨Z519,(R u61 Z1466 61),(R u127 (R u111 Z2425 111) 127),Z3810⟩,⟨Z645,(R u34 Z1812 34),Z2745,Z3940⟩,⟨Z821,Z2046,Z3117,Z4035⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4129 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1247,Z2257,Z3614⟩,⟨Z546,(R (R (R Z1629 u30 30) u31 31) u64 64),(R u111 Z2468 111),Z3861⟩,⟨(R u94 Z705 94),Z1877,(R (R Z2802 u86 86) u114 114),Z3958⟩,⟨(R Z938 u20 20),Z2068,Z3177,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4075,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 (R u82 Z1009 82) 84),(R u98 Z2152 98),Z3333⟩,⟨⟨(R u1 Z414 1),Z4160,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1375,Z2329,Z3688⟩,⟨Z596,(R u98 Z1735 98),Z2636,Z3907⟩,⟨Z783,(R u98 Z1950 98),Z2946,Z3981⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4098,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1129,Z2200,Z3462⟩,⟨Z455,(R u84 Z1425 84),Z2370,Z3762⟩,⟨Z622,Z1789,(R u84 Z2683 84),Z3926⟩,⟨Z806,Z2021,Z3003,Z4022⟩⟩,⟨⟨⟨Z275,Z4115,Z275,Z275⟩,Z1202,Z2233,Z3543⟩,⟨Z525,(R u94 Z1481 94),Z2435,Z3823⟩,⟨Z652,(R u98 Z1827 98),(R Z2751 u125 125),Z3945⟩,⟨Z826,Z2053,(R (R Z3122 u123 123) u128 128),Z4039⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4135,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1274,Z2265,Z3618⟩,⟨Z554,(R (R Z1657 u95 95) u128 128),Z2513,Z3868⟩,⟨(R u94 Z713 94),(R Z1900 u109 109),Z2875,Z3964⟩,⟨(R u84 Z949 84),Z2089,Z3194,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4079,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u84 Z1021 84),(R u98 Z2160 98),Z3352⟩,⟨⟨(R u1 Z424 1),Z4164,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1392 u95 95) u123 123),Z2333,Z3716⟩,⟨Z601,Z1746,(R (R Z2646 u119 119) u123 123),Z3912⟩,⟨Z787,(R (R Z1979 u47 47) u55 55),(R (R Z2959 u123 123) u125 125),Z3993⟩⟩,⟨⟨⟨Z194,Z4102,Z194,Z194⟩,(R (R Z1177 u95 95) u119 119),(R u111 Z2207 111),Z3467⟩,⟨Z486,(R u84 Z1429 84),(R Z2376 u109 109),Z3773⟩,⟨Z627,Z1794,(R u84 Z2693 84),(R Z3930 u109 109)⟩,⟨Z813,Z2029,Z3091,Z4026⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4120,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1217,Z2240,Z3561⟩,⟨Z531,(R u94 Z1536 94),(R (R Z2456 u47 47) u64 64),Z3830⟩,⟨(R Z667 u109 109),(R u98 Z1837 98),Z2767,Z3949⟩,⟨(R u18 (R u1 Z838 1) 18),Z2057,(R u63 (R u61 Z3127 61) 63),Z4044⟩⟩,⟨⟨⟨Z392,Z4139,Z392,Z392⟩,(R (R Z1285 u81 81) u90 90),Z2269,Z3633⟩,⟨Z559,(R u34 (R u1 Z1668 1) 34),(R (R Z2539 u81 81) u114 114),Z3881⟩,⟨Z719,(R u34 Z1916 34),(R (R Z2883 u55 55) u64 64),Z3968⟩,⟨(R u84 Z953 84),(R Z2112 u109 109),(R u94 Z3222 94),Z4062⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
