import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2404124 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 13825949774) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628540203047) (lf 15638012103) (lf 1657386792259289136)) (node (node (lf 17043571204103) (lf 131957099724906) (lf 17043571204103) (lf 17043571204103)) (lf 97318524477583) (lf 132505178595533) (lf 3326211)) (node (lf 14161436819) (lf 12685058197) (lf 8120901705) (lf 3440993)) (node (lf 102815008776331) (lf 35738222010417) (lf 827491) (lf 126454307012636))) (node (node (node (lf 4764917767) (lf 126456722931776) (lf 4764917767) (lf 4764917767)) (lf 3825606697) (lf 129206375243915) (lf 8121131093)) (node (lf 113809185431691) (lf 62126769446953) (lf 120410953392339) (lf 3178789)) (node (lf 14429642899) (lf 101167352037526) (lf 12765570287405265141786) (lf 3482023)) (node (lf 846763051944411276) (lf 614467) (lf 127558852821158) (lf 126454441230366))) (node (node (node (lf 11342585993) (lf 1982659) (lf 11342585993) (lf 11342585993)) (lf 10994466657705893576714) (lf 15906513101) (lf 136905641238745)) (node (lf 7600842263877932630150) (lf 132504104607913) (lf 7852466261) (lf 3326265)) (node (lf 12416376981) (lf 12953526455) (lf 761933) (lf 3408255)) (node (lf 10671538318) (lf 1876169) (lf 132506789404841) (lf 14630469667))) (node (node (node (lf 11476885643) (lf 128657491050586) (lf 11476885643) (lf 11476885643)) (lf 12684992683) (lf 936862535504150670) (lf 7852630109)) (node (lf 936845489248256136) (lf 8929061900174174208146) (lf 12617996333166656798742) (lf 3490127)) (node (lf 50029859676187) (lf 846779546229620890) (lf 6375989279) (lf 15369109520)) (node (lf 1859747) (lf 118211393151111) (lf 15772442795) (lf 16241770542)))) (node (node (node (node (lf 1597575) (lf 1876154) (lf 1597575) (lf 1597575)) (lf 100616656707719) (lf 15638143177) (lf 1085497268139327664)) (node (node (lf 43433863553039) (lf 136355548954736) (lf 43433863553039) (lf 43433863553039)) (lf 96768768655502) (lf 132505178595473) (lf 3514795)) (node (lf 12147990677) (lf 1499191) (lf 136903762043081) (lf 3539297)) (node (lf 120409073868939) (lf 1441187618913452080) (lf 1876195) (lf 136349911810076))) (node (node (node (lf 13355786375) (lf 136352327729216) (lf 13355786375) (lf 13355786375)) (lf 12416524455) (lf 8634058123378647646346) (lf 136905641320629)) (node (lf 96217938927759) (lf 97318524526737) (lf 133604958691475) (lf 3326245)) (node (lf 12282159239) (lf 66524279136309) (lf 120410684874907) (lf 3252619)) (node (lf 8117414155484147122316) (lf 1663171) (lf 1908841) (lf 136350046027806))) (node (node (node (lf 1812062219) (lf 126457662455886) (lf 1812062219) (lf 1812062219)) (lf 129204361732267) (lf 8707854109071898132620) (lf 136905574121656)) (node (lf 82209907429036952849072140) (lf 8855234388183685070992) (lf 16443416787) (lf 3506497)) (node (lf 14564139159) (lf 16711622839) (lf 121510666338508) (lf 3539327)) (node (lf 4362346527) (lf 1630279) (lf 136905372803273) (lf 15436374118))) (node (node (node (lf 86321394720907) (lf 15436914790) (lf 86321394720907) (lf 86321394720907)) (lf 15906250925) (lf 1712209) (lf 208914994790492)) (node (lf 3422740499) (lf 4094074931) (lf 119311441649815) (lf 3293523)) (node (lf 10404368996933625331722) (lf 4362575917) (lf 5973352481) (lf 16241524752)) (node (lf 1482915) (lf 8486430125394151096454) (lf 7584194667) (lf 113261912113206)))) (node (node (node (node (lf 1335443) (lf 1982650) (lf 1335443) (lf 1335443)) (lf 127005338427527) (lf 1663051) (lf 16443662563)) (node (lf 25840603750407) (lf 35737416622121) (lf 1080978823360118928) (lf 3211535)) (node (lf 30238650327059) (lf 1396146124410372118) (lf 16711885001) (lf 3211625)) (node (lf 8043618172539877081226) (lf 106115557171377) (lf 1892455) (lf 12483543070))) (node (node (node (lf 11208417415) (lf 14631329882) (lf 11208417415) (lf 11208417415)) (lf 11879653513) (lf 6241787981) (lf 1117027413064843444)) (node (lf 113810124955787) (lf 132503030849705) (lf 8043744303020015894674) (lf 3522863)) (node (lf 118208171532435) (lf 66524816023605) (lf 1810525) (lf 3539321)) (node (lf 17044242358287) (lf 696393) (lf 66527500755017) (lf 1523875))) (node (node (node (lf 5033385995) (lf 136353267253326) (lf 5033385995) (lf 5033385995)) (lf 8633913990596238000266) (lf 44535523106831) (lf 1121530463204868280)) (node (lf 97316511015049) (lf 100617462112403) (lf 16443482325) (lf 3195205)) (node (lf 14564139145) (lf 12953526441) (lf 778331) (lf 95667175669776)) (node (lf 1335331) (lf 47834057990151) (lf 9150634525732254580904) (lf 16107462768))) (node (node (node (lf 112711552835723) (lf 1982565) (lf 112711552835723) (lf 112711552835723)) (lf 1433647) (lf 5436465169) (lf 3129438)) (node (lf 10134659219) (lf 7852236853) (lf 118761685926038) (lf 3178841)) (node (lf 120407194837147) (lf 106115557187741) (lf 1585318751787155488) (lf 100066027552796)) (node (lf 1482925) (lf 5973286983) (lf 1080994218402152620) (lf 126456051843126)))) (node (node (node (node (lf 2617319431) (lf 113262583201856) (lf 2617319431) (lf 2617319431)) (lf 8486322021408760414342) (lf 120410416455883) (lf 16309313715)) (node (lf 81605370651179753903570950) (lf 62125695688721) (lf 50033618231379) (lf 3359007)) (node (lf 47832447049751) (lf 100617327796375) (lf 51133398212635) (lf 3506539)) (node (lf 103914386186381) (lf 12953551024) (lf 1612345298024710182) (lf 113260301500446))) (node (node (node (lf 1188989886728839174) (lf 15704342595) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 8560118009301034123400) (lf 14832738507) (lf 1693419988130267224)) (node (lf 113811198697607) (lf 106114751766673) (lf 1744981) (lf 3309875)) (node (lf 118209782210711) (lf 106115288719541) (lf 6241869853) (lf 3391869)) (node (lf 87421510402190) (lf 1679555) (lf 108807456308923179341512744) (lf 1335363))) (node (node (node (lf 13624254603) (lf 16242098262) (lf 13624254603) (lf 13624254603)) (lf 4094042157) (lf 12322848423038629232654) (lf 1925339)) (node (lf 114910844559497) (lf 133603213631667) (lf 48934106587159) (lf 3211591)) (node (lf 972878684649324680) (lf 9150449853405433594024) (lf 6376087631) (lf 13087408144)) (node (lf 811043) (lf 113812943986823) (lf 1630362445917470794) (lf 12483674158))) (node (node (node (lf 918828891648401546) (lf 128658296356966) (lf 918828891648401546) (lf 918828891648401546)) (lf 1360113478899417126) (lf 7583965257) (lf 3227907)) (node (lf 12013723795) (lf 16443154611) (lf 5973401685) (lf 3490139)) (node (lf 120407060603019) (lf 106115557073053) (lf 133606435250403) (lf 113260167282716)) (node (lf 1368103) (lf 7047159881) (lf 62129454063665) (lf 136351656640566))))) (node (node (node (node (node (lf 1138823) (lf 14362820694) (lf 1138823) (lf 1138823)) (lf 56628003266567) (lf 13490512009) (lf 132506789224625)) (node (node (lf 43431850270727) (lf 16242262122) (lf 43431850270727) (lf 43431850270727)) (lf 792729753094504590) (lf 114912858316945) (lf 3350935)) (node (lf 7748434236364146507923) (lf 16443220149) (lf 12691900403601495457864) (lf 3473761)) (node (lf 120407194820747) (lf 35738222010401) (lf 860261) (lf 128653330300956))) (node (node (node (lf 9597689991) (lf 128655746220096) (lf 9597689991) (lf 9597689991)) (lf 7046832169) (lf 129207314800843) (lf 8121131061)) (node (lf 87420906365063) (lf 62126769446929) (lf 133605092925651) (lf 3195173)) (node (lf 10671546503) (lf 100617260679318) (lf 14832853195) (lf 3506545)) (node (lf 990878240020267148) (lf 680003) (lf 1044962122311188646) (lf 128653464518686))) (node (node (node (lf 13490069641) (lf 16644595832) (lf 13490069641) (lf 13490069641)) (lf 10994736873683535806474) (lf 14027432077) (lf 136905641107641)) (node (lf 7600842271574581174410) (lf 132503030800529) (lf 7852499029) (lf 3350935)) (node (lf 14563860629) (lf 136902151184567) (lf 761885) (lf 3441023)) (node (lf 87421510402190) (lf 1745101) (lf 136904835915977) (lf 14631067738))) (node (node (node (lf 13624369291) (lf 131956025983066) (lf 13624369291) (lf 13624369291)) (lf 15906218155) (lf 114363102478478) (lf 7852630077)) (node (lf 936845489248239752) (lf 8929061901273685835922) (lf 12617996332616565440534) (lf 3178833)) (node (lf 50029859659795) (lf 1548349) (lf 6241853521) (lf 126453501706256)) (node (lf 10773348927599370633250) (lf 127007486173319) (lf 15772246187) (lf 12483739702)))) (node (node (node (node (lf 1204363) (lf 15436562534) (lf 1204363) (lf 1204363)) (lf 127005875314855) (lf 14564270217) (lf 132506990543024)) (node (node (lf 25840603750411) (lf 16644980856) (lf 25840603750411) (lf 25840603750411)) (lf 96218677297294) (lf 132505178579089) (lf 3547567)) (node (lf 14295474325) (lf 1396146674501828646) (lf 14564384969) (lf 3309923)) (node (lf 8043618172539944263826) (lf 1441187618913452064) (lf 1908965) (lf 10603487262))) (node (node (node (lf 10134610055) (lf 13826023502) (lf 10134610055) (lf 10134610055)) (lf 11342766217) (lf 8634058124478159274122) (lf 134706483601589)) (node (lf 113810124972175) (lf 132503030849709) (lf 133605361377491) (lf 3309867)) (node (lf 14429642887) (lf 35737953558569) (lf 14698569883) (lf 3375481)) (node (lf 990895282651824268) (lf 1728707) (lf 66528037642343) (lf 11678277678))) (node (node (node (lf 2885804043) (lf 128656685744206) (lf 2885804043) (lf 2885804043)) (lf 102816082649227) (lf 1695823) (lf 136905573990584)) (node (lf 82209907429036952849072136) (lf 8855301943827363070096) (lf 14295916693) (lf 3522881)) (node (lf 12416360585) (lf 12953526453) (lf 995415378645057692) (lf 85771570872336)) (node (lf 2214830097) (lf 47834058006599) (lf 136905372803241) (lf 15704342563))) (node (node (node (lf 112709673787531) (lf 15704342629) (lf 112709673787531) (lf 112709673787531)) (lf 12684992653) (lf 5436465229) (lf 208914994790460)) (node (lf 5570224147) (lf 7852171315) (lf 118211661586583) (lf 3342675)) (node (lf 87421711769747) (lf 4362575901) (lf 1585318752055656528) (lf 136349106503696)) (node (lf 1417385) (lf 8486466154191170060422) (lf 7584194637) (lf 117659958689846)))) (node (node (node (node (lf 1597587) (lf 16644522104) (lf 1597587) (lf 1597587)) (lf 127005875298439) (lf 50033081294923) (lf 134706483716307)) (node (lf 43432789794823) (lf 62125695688745) (lf 1080978823360086160) (lf 3244303)) (node (lf 47830836371475) (lf 101717107957927) (lf 1117012018962530504) (lf 3342697)) (node (lf 1286173) (lf 106115490054320) (lf 1612345848116297798) (lf 105563719991326))) (node (node (node (lf 13355901063) (lf 1597541) (lf 13355901063) (lf 13355901063)) (lf 15637815465) (lf 7315529805) (lf 2039929)) (node (lf 113811198697611) (lf 106114751783057) (lf 8929188018558074372242) (lf 3178801)) (node (lf 118209782145171) (lf 66524816023593) (lf 6241869909) (lf 3187075)) (node (lf 10551960966121102983190) (lf 696397) (lf 66527500754985) (lf 12885426211))) (node (node (node (lf 9597722763) (lf 119861129461846) (lf 9597722763) (lf 9597722763)) (lf 1417261) (lf 12322848423588720623686) (lf 1990891)) (node (lf 114910844559503) (lf 133602945179827) (lf 14832803989) (lf 3260741)) (node (lf 101165137297544) (lf 136902151184553) (lf 778327) (lf 100065222246416)) (node (lf 319523) (lf 56630151012359) (lf 9150666052578913616040) (lf 1982499))) (node (node (node (lf 95118293082253) (lf 1982693) (lf 95118293082253) (lf 95118293082253)) (lf 26941189349415) (lf 62127843434513) (lf 3162371)) (node (lf 10403094675) (lf 12416622771) (lf 118761685827734) (lf 3211609)) (node (lf 102814874558611) (lf 103916399665309) (lf 1859683) (lf 12483526684)) (node (lf 1876141) (lf 7047028807) (lf 1067481769849749676) (lf 128655075131446)))) (node (node (node (node (lf 1543626759) (lf 119859653066816) (lf 1543626759) (lf 1543626759)) (lf 1384489) (lf 129206509478091) (lf 16309182643)) (node (lf 81605370723237347941498886) (lf 35737416605713) (lf 50033618214931) (lf 3408159)) (node (lf 47832446984199) (lf 828762948696850582) (lf 12765570287955625001034) (lf 3285391)) (node (lf 121508719730843) (lf 12953518256) (lf 128108608413863) (lf 117658348077086))) (node (node (node (lf 9731907719) (lf 15705071722) (lf 9731907719) (lf 9731907719)) (lf 1400875) (lf 15906480331) (lf 1693419988130267192)) (node (lf 113811198828687) (lf 132504104607917) (lf 5973385299) (lf 3424567)) (node (lf 118209782145159) (lf 12416639157) (lf 6241869909) (lf 3416479)) (node (lf 87421510402190) (lf 1745091) (lf 108807751456828358694338600) (lf 1597603))) (node (node (node (lf 10403045515) (lf 14630559834) (lf 10403045515) (lf 10403045515)) (lf 7315267629) (lf 114912858267791) (lf 1925307)) (node (lf 792713258540826760) (lf 133602945163411) (lf 48934106488855) (lf 3359055)) (node (lf 118759605059720) (lf 12685107379) (lf 6376087583) (lf 113259361976336)) (node (lf 1368227) (lf 127008023060679) (lf 1630362445917274154) (lf 105564793733166))) (node (node (node (lf 1171471) (lf 131956831289446) (lf 1171471) (lf 1171471)) (lf 1360113478899417102) (lf 5436416017) (lf 3260675)) (node (lf 14161207443) (lf 12685090997) (lf 5973401673) (lf 3318163)) (node (lf 120409073885339) (lf 864795044787683500) (lf 8634112179769926238370) (lf 117658213859356)) (node (lf 30239724216359) (lf 5973286921) (lf 1657386792527921232) (lf 12886425664))))) (node (node (node (node (node (lf 1204359) (lf 14631256154) (lf 1204359) (lf 1204359)) (lf 56628540137479) (lf 14564335817) (lf 132506990739664)) (node (node (lf 25840603766799) (lf 136355146301546) (lf 25840603766799) (lf 25840603766799)) (lf 96768768688294) (lf 132505178595529) (lf 3449251)) (node (lf 10537312403) (lf 16443154581) (lf 136903762043093) (lf 3490145)) (node (lf 120409073901723) (lf 35738221944865) (lf 893029) (lf 131951865233436))) (node (node (node (lf 10134560903) (lf 131954281152576) (lf 10134560903) (lf 10134560903)) (lf 7046897705) (lf 120410416439435) (lf 13724918087123332661300)) (node (lf 96216999387271) (lf 91882494582086001678942224) (lf 118211795902611) (lf 3260709)) (node (lf 12282224791) (lf 1515577) (lf 121510733373595) (lf 3309941)) (node (lf 990895282651873428) (lf 811075) (lf 127558852591782) (lf 131951999451166))) (node (node (node (lf 110512261177481) (lf 117661569302606) (lf 110512261177481) (lf 110512261177481)) (lf 102816082665643) (lf 15906611405) (lf 136904835801273)) (node (lf 7600842271574581174406) (lf 132504104607889) (lf 14564368595) (lf 3375425)) (node (lf 12416376969) (lf 12416639145) (lf 121510733455517) (lf 3473791)) (node (lf 2214846493) (lf 1876181) (lf 136904835915945) (lf 1335397))) (node (node (node (lf 13624500363) (lf 16242131034) (lf 13624500363) (lf 13624500363)) (lf 12685025453) (lf 114363102445710) (lf 7852499005)) (node (lf 1204243) (lf 1482805) (lf 119311441748167) (lf 3162451)) (node (lf 50029859659787) (lf 4362575925) (lf 6241853473) (lf 128652524994576)) (node (lf 1384611) (lf 127008023044231) (lf 1062978719843958954) (lf 105565330604086)))) (node (node (node (node (lf 1335435) (lf 15704997994) (lf 1335435) (lf 1335435)) (lf 100617059360903) (lf 15638012041) (lf 132506722107568)) (node (lf 43432789794827) (lf 1450033) (lf 132505178546321) (lf 3383707)) (node (lf 954862087519248530) (lf 1396146674501828630) (lf 16711885015) (lf 3424615)) (node (lf 8043618172539944263818) (lf 1441187618913386528) (lf 1941733) (lf 10940039198))) (node (node (node (lf 11208351879) (lf 14362894422) (lf 11208351879) (lf 11208351879)) (lf 15637749927) (lf 1679437) (lf 1117027414004498644)) (node (lf 113811198713999) (lf 106114751783081) (lf 120410953375891) (lf 3440943)) (node (lf 14429905047) (lf 66524816023607) (lf 14698504347) (lf 3424633)) (node (lf 1302559) (lf 1859779) (lf 62129454243913) (lf 12215148598))) (node (node (node (lf 5033287691) (lf 131955220676686) (lf 5033287691) (lf 5033287691)) (lf 129204361715851) (lf 44535523139655) (lf 1121530463204868280)) (node (lf 79724190736521) (lf 1378130076700524562) (lf 14832836821) (lf 3547567)) (node (lf 14563844233) (lf 136902151184565) (lf 121510666338460) (lf 86871082516496)) (node (lf 4362346525) (lf 56630151028807) (lf 132506789159081) (lf 15704809578))) (node (node (node (lf 95118293049483) (lf 15705350250) (lf 95118293049483) (lf 95118293049483)) (lf 15906349229) (lf 5436465225) (lf 208914994659388)) (node (lf 3422773267) (lf 4094107701) (lf 118761685926086) (lf 3424599)) (node (lf 87421711769739) (lf 106115557187765) (lf 1585318752055656480) (lf 86871887822876)) (node (lf 1482921) (lf 1646665) (lf 7584194605) (lf 119858981978166)))) (node (node (node (node (lf 873787397950750854) (lf 12885450816) (lf 873787397950750854) (lf 873787397950750854)) (lf 6715398561535624495238) (lf 58829979639883) (lf 134706483585203)) (node (lf 43433863536647) (lf 35737416622097) (lf 1080978823225868432) (lf 3490065)) (node (lf 47832446984211) (lf 101717107957911) (lf 1794139) (lf 3391851)) (node (lf 86322065875085) (lf 106115490054320) (lf 1612345848116297766) (lf 10603749406))) (node (node (node (lf 13356032135) (lf 1876163) (lf 13356032135) (lf 13356032135)) (lf 15637881001) (lf 7315628109) (lf 66528306077785)) (node (lf 96217938911367) (lf 132504104607919) (lf 8929206032956583854226) (lf 3211569)) (node (lf 100615985488007) (lf 11511056563710617616424) (lf 6241869901) (lf 3219847)) (node (lf 10551960966121102983182) (lf 11953940565911115726914) (lf 66528037642313) (lf 12886237248))) (node (node (node (lf 10403029131) (lf 15369683030) (lf 10403029131) (lf 10403029131)) (lf 4094009387) (lf 12322848423588720623630) (lf 1990875)) (node (lf 97316510998665) (lf 102816485367955) (lf 16443416725) (lf 3293509)) (node (lf 118757323341960) (lf 16711688377) (lf 778319) (lf 12483428368)) (node (lf 352291) (lf 98530627489893313900199942) (lf 59930564976683) (lf 1982627))) (node (node (node (lf 112710479126669) (lf 16643981413) (lf 112710479126669) (lf 112710479126669)) (lf 26941189316623) (lf 7583965261) (lf 3187075)) (node (lf 12013707411) (lf 12685058227) (lf 118211594469526) (lf 3359067)) (node (lf 120407060603027) (lf 103916399599773) (lf 13060754226330580041762) (lf 105563585773596)) (node (lf 1876149) (lf 5973352521) (lf 1974385) (lf 131953610063926)))) (node (node (node (node (lf 4764852231) (lf 12885729344) (lf 4764852231) (lf 4764852231)) (lf 3288670247) (lf 113813212455051) (lf 1099011914909499570)) (node (lf 87420906365067) (lf 62126769446957) (lf 12470386349580669698066) (lf 3490079)) (node (lf 10671546515) (lf 101167352135846) (lf 12765570287955625000986) (lf 3375473)) (node (lf 103914386137229) (lf 1597507) (lf 127008828350631) (lf 119857371365406))) (node (node (node (lf 11342520455) (lf 16107724912) (lf 11342520455) (lf 11342520455)) (lf 58827026571307) (lf 13758980237) (lf 1693419988130136120)) (node (lf 6420178585566483398790) (lf 132503030833297) (lf 7852433491) (lf 3522871)) (node (lf 7896026205551422750854) (lf 136901614297269) (lf 6241869853) (lf 3359103)) (node (lf 10671571094) (lf 1679561) (lf 136905372803303) (lf 13825761358))) (node (node (node (lf 11476787339) (lf 15369715802) (lf 11476787339) (lf 11476787339)) (lf 7315365933) (lf 113813078204559) (lf 1794235)) (node (lf 936828446616682632) (lf 6863008549520194945170) (lf 12617996333166656897094) (lf 3440975)) (node (lf 118759605043336) (lf 12685107355) (lf 6376054863) (lf 117657408552976)) (node (lf 1400995) (lf 118210990497927) (lf 1630361895557480490) (lf 13087653934))) (node (node (node (lf 17043571204107) (lf 16242229350) (lf 17043571204107) (lf 17043571204107)) (lf 1360113478899384334) (lf 7583965201) (lf 3285391)) (node (lf 12013756563) (lf 12416622741) (lf 8120901719) (lf 3375457)) (node (lf 102815008776339) (lf 851282596235411612) (lf 8929260084949279064226) (lf 119857237147676)) (node (lf 56628003282983) (lf 14027399367) (lf 1657386792527921200) (lf 1523779))))) (node (node (node (node (node (lf 1335431) (lf 1523813) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 15638077641) (lf 132506990739632)) (node (node (lf 43432789811215) (lf 16242311280) (lf 43432789811215) (lf 43432789811215)) (lf 96768768688270) (lf 114912858284177) (lf 3482023)) (node (lf 99516339626131) (lf 9002857885867424759956) (lf 14564384981) (lf 3514795)) (node (lf 120409073868947) (lf 35737953509409) (lf 958565) (lf 16241623068))) (node (node (node (lf 11208302727) (lf 16241918016) (lf 11208302727) (lf 11208302727)) (lf 11879653543) (lf 129206509461643) (lf 136905641320661)) (node (lf 113809185431687) (lf 106114751783085) (lf 133605361361107) (lf 3309861)) (node (lf 14429708439) (lf 35737953558581) (lf 14698569931) (lf 3342709)) (node (lf 990895282651873420) (lf 1630403) (lf 127008761233574) (lf 16241639454))) (node (node (node (lf 900812294115631238) (lf 119860592590926) (lf 900812294115631238) (lf 900812294115631238)) (lf 96218878664843) (lf 14832738445) (lf 136905574121688)) (node (lf 1187857) (lf 8855301943827497320616) (lf 14832804051) (lf 3473729)) (node (lf 14563860617) (lf 136901614297257) (lf 121510733389981) (lf 3506559)) (node (lf 2214846481) (lf 1026937276964864194) (lf 128108608430249) (lf 1876131))) (node (node (node (lf 7453250302387237781643) (lf 136354072559706) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879686285) (lf 113813011087502) (lf 7315628093)) (node (lf 1812127763) (lf 3825639475) (lf 119311441748119) (lf 3277139)) (node (lf 10404098780955983101962) (lf 35738221912093) (lf 6241787937) (lf 131951059927056)) (node (lf 1417379) (lf 7896134315035445444742) (lf 1941613) (lf 13087719478)))) (node (node (node (node (lf 1597579) (lf 16107651184) (lf 1597579) (lf 1597579)) (lf 127005875364007) (lf 8560262142083443769480) (lf 1085497268139327664)) (node (lf 43433863536651) (lf 35737416622125) (lf 941365585509941392) (lf 3293449)) (node (lf 1237015) (lf 1396146674501730326) (lf 16711885013) (lf 3457383)) (node (lf 8043618171440365453450) (lf 1441187618644951072) (lf 2007269) (lf 100066161770526))) (node (node (node (lf 13355835527) (lf 14630469699) (lf 13355835527) (lf 13355835527)) (lf 12416589993) (lf 5436448843) (lf 1103514964915290292)) (node (lf 96217938911371) (lf 97318524493969) (lf 133605092909203) (lf 3457327)) (node (lf 100615985488019) (lf 66524279136297) (lf 990912328639266970) (lf 3449251)) (node (lf 18144022454287) (lf 630857) (lf 62129454243881) (lf 1523747))) (node (node (node (lf 2885902347) (lf 16242032718) (lf 2885902347) (lf 2885902347)) (lf 8633913991695816810658) (lf 44535523139599) (lf 136904768684216)) (node (lf 97316511015053) (lf 102816619602099) (lf 16443449557) (lf 3178821)) (node (lf 14564139157) (lf 16711622837) (lf 121510666272924) (lf 10939924496)) (node (lf 4362346513) (lf 56630687948871) (lf 8855486620552901755048) (lf 16107044899))) (node (node (node (lf 112710479093899) (lf 16108003440) (lf 112710479093899) (lf 112710479093899)) (lf 8707709976289488486540) (lf 7583965263) (lf 208914457788476)) (node (lf 5570256915) (lf 7852204085) (lf 972895731106496662) (lf 3490135)) (node (lf 102815008792731) (lf 106115557187757) (lf 1585318752055590944) (lf 10940022812)) (node (lf 1876137) (lf 5436416071) (lf 132507057627309) (lf 15369420854)))) (node (node (node (node (lf 1105927) (lf 13087801408) (lf 1105927) (lf 1105927)) (lf 8486285992611741450374) (lf 50033081278475) (lf 16309313747)) (node (lf 43433863667727) (lf 62126769446959) (lf 1728595) (lf 3244315)) (node (lf 30238650327047) (lf 101717107859607) (lf 51133398278171) (lf 3457387)) (node (lf 103914386186389) (lf 12953551032) (lf 1612345848116068390) (lf 13087522846))) (node (node (node (lf 7305658333200028598407) (lf 15436636262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637749897) (lf 14027432139) (lf 66527500640313)) (node (lf 113810124955783) (lf 132503030849681) (lf 8929206034056095482002) (lf 3277107)) (node (lf 118208171532423) (lf 11511308765289750364200) (lf 761947) (lf 3375485)) (node (lf 10551960966121102950414) (lf 1646787) (lf 66528037642281) (lf 1597475))) (node (node (node (lf 11476770955) (lf 131955757547606) (lf 11476770955) (lf 11476770955)) (lf 3020251149) (lf 12322848423588720590862) (lf 1990843)) (node (lf 114910844559501) (lf 102816619585683) (lf 1761367) (lf 3342661)) (node (lf 118759605059732) (lf 16711622825) (lf 778271) (lf 105562780467216)) (node (lf 417827) (lf 118211393167559) (lf 58830516477995) (lf 16644333688))) (node (node (node (lf 112711552966797) (lf 16644874360) (lf 112711552966797) (lf 112711552966797)) (lf 25841409253391) (lf 5436448785) (lf 3195139)) (node (lf 10403111059) (lf 12148170901) (lf 1777753) (lf 3391835)) (node (lf 102814874558603) (lf 106115557138589) (lf 13060772240729089523746) (lf 13087506460)) (node (lf 1026919682631073954) (lf 7047094345) (lf 62129722499121) (lf 16241836086)))) (node (node (node (node (lf 2617434119) (lf 15369502784) (lf 2617434119) (lf 2617434119)) (lf 3825541159) (lf 120410282221707) (lf 2007157)) (node (lf 96216999387275) (lf 35737416572945) (lf 12470404363979179180050) (lf 3522847)) (node (lf 12282159251) (lf 101167352135830) (lf 12765570287955624935450) (lf 3457393)) (node (lf 121508719730837) (lf 581699) (lf 127558852821190) (lf 15369224222))) (node (node (node (lf 13490004103) (lf 1982531) (lf 13490004103) (lf 13490004103)) (lf 58827026554891) (lf 14832771277) (lf 1693419987324829752)) (node (lf 7600770206283894702214) (lf 106114751733905) (lf 6241853525) (lf 3277113)) (node (lf 10134659209) (lf 106115288719529) (lf 761941) (lf 3383707)) (node (lf 10671571086) (lf 1745097) (lf 132506789404873) (lf 14362632278))) (node (node (node (lf 13624270987) (lf 126458467762266) (lf 13624270987) (lf 13624270987)) (lf 11879686315) (lf 114363102478534) (lf 133056612221114)) (node (lf 936845489248256140) (lf 8929043885775664726162) (lf 12617996333166656897046) (lf 3457359)) (node (lf 1269787) (lf 12550758555) (lf 6376054815) (lf 119856431841296)) (node (lf 1466531) (lf 127008023109831) (lf 15906726059) (lf 119858445107246))) (node (node (node (lf 43431850270731) (lf 136354877866086) (lf 43431850270731) (lf 43431850270731)) (lf 1360112928808026126) (lf 101553901283135817486237712) (lf 3293443)) (node (lf 14161240211) (lf 16443187381) (lf 8120901717) (lf 3408225)) (node (lf 120407194820755) (lf 1581121) (lf 8929278099347788546210) (lf 15369207836)) (node (lf 56628540153895) (lf 14564270279) (lf 1657386792527724592) (lf 1597626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x223614c82a30fb5 0x22343a882970ead 0x22362aa84528ea3 0x223e1cf83a50b25) (w 0x22460e981d90b29 0x118a449c405078d 0x9ea44ac46707fa 0x1cfc34c4897810a)) (q (w 0x226639f86c48d33 0x1cb2365c68b0d95 0x15e42cf489b8e5e 0x227e28583c6913b) (w 0x1cb6396872f0e01 0x19c2450c5ab0c71 0x1bf2346c68d0e7a 0x1cfc39e48a38e7e))) (q (q (w 0x19c4453c6fd114b 0x1d32455c5711153 0x1c3a456c7a508fa 0x2294395470f8d0e) (w 0x22be11685d2914b 0x224a458c02b08c9 0x22d623288b3886e 0x1cf445bc73f0e39)) (q (w 0x120c24383c69173 0x22f620e83c69177 0x1a5245fc68b0d3d 0x80413c46958e0e) (w 0x230e14b838e9183 0x1d22462c7470ce1 0x1a7e34f86710d16 0x13ca463c3c908c9)))) (q (q (q (w 0x154c42948c98256 0x22d423348cb8aa2 0x15442ab879c916b 0x233e31b8600919b) (w 0x1bf438e838f0ae2 0xf7c3b148d18d8a 0x4e40e148d38eba 0x235e196830a91ab)) (q (w 0x2366200859b0ba1 0x18c246dc41d08bd 0x16dc2fe48dd85fe 0x101427948df8526) (w 0x12041e348e187fa 0xb72471c3fd07d2 0x16f430348e585e6 0x23a6286864e91cf))) (q (q (w 0x702475c34b03ed 0x49c0de48ed824e 0x49409387ea91df 0x2ec0df47eb837a) (w 0x20b43df801491e3 0x23d61a2815291e7 0x1b2447bc7070e09 0x1b7e39086de8d93)) (q (w 0x1b8247cc2c10735 0x1a1435d46e18e0e 0x5d40bc80148d0b 0x1bd639f86f48d77) (w 0x1aec40248fb8dfa 0x5235dc7ff0f62 0x5dc3e1c8310f86 0x1aee35d817b02e6))))) (q (q (q (q (w 0x52418c8ef1195 0x523dac8170f6a 0x5b43d8c7ff0f62 0x9941be48fd82d6) (w 0x24061cb839b11ff 0x1aa41da86830dad 0x24161ef845e9207 0x23aa3a1c7430ce1)) (q (w 0x141c44f48eb86a2 0x1f7c05d8846913f 0x1f0c0588846920f 0x242e34386ae9213) (w 0x62a363c6c704fa 0x520c5c18d0016 0x1f1e1e3818d8f8e 0x1bb2486c55110b9))) (q (q (w 0x1eb400a46ed8e5e 0x1c843a2490f8fce 0x9f4357c6710d5e 0xd0409281529223) (w 0x1a2e34586b09227 0x91c14346b184fa 0x245e1538398922b 0x1ce248cc20f0645)) (q (w 0x1a2434e491b8e76 0x2476286864a8d3b 0x1a2634487050add 0x7da48fc0b1037d) (w 0xdbc4754921854e 0x1eb63f187ef0f5a 0x1a94166867d0d6d 0x21543df81f68cfb)))) (q (q (q (w 0x1efe36783b48d6f 0x1a0e0f186830d51 0x6f2354c0af037d 0x23ae0be8855823a) (w 0xc8a490c2ad1241 0x1f0a491c1db03be 0x24960c2818102fa 0x13d2493c0af0385)) (q (w 0x70a494c3a70756 0xad41ca492b8176 0x24be0bf81bc925b 0x1bf439fc73f0db5) (w 0x1bde39d86f69263 0xc72499c2bb0731 0x2f249ac1db03be 0x24de232845f00be))) (q (q (w 0xc7249cc3a707d5 0x24d4107892105ea 0x24d610785a49243 0x1cf249dc20f0515) (w 0x2266338838d1132 0x209a49ec6570f4d 0xeb42d3493f8cae 0x16ac2cb4941874e)) (q (w 0x1eac3ee80149287 0x24a449180148f57 0x20ac3de80148fbb 0x248e2ab87a68f7b) (w 0x68a4a2c2f70219 0x92c14349478a8e 0x18324a5c0b31293 0x129427848e391c6)))))) (q (q (q (q (q (w 0x76c10b494d8a0e 0x181c20385d0842f 0x1c1c3a3494f8c16 0x1a7e34f81b68e8f) (w 0x25462c5858f0c91 0x254e08f82d7063d 0x255620284090c19 0x1192343c6870e3d)) (q (w 0xa541c7471f87c6 0xa54363838e92af 0x15c02e80da8d8f 0x181c22085f280af) (w 0x25660f782350c1a 0x1d7a250c4a109dd 0x241c05582010d8e 0x15542a888471036))) (q (q (w 0x5ac0de46c780f6 0x256e11a840e920f 0x11924aec72b0c7d 0x16342f9495f88d2) (w 0x258e399867292c3 0x25960f180010d42 0x11a4b3c23d047e 0x19cc00049698816)) (q (w 0xff449c46738cea 0x25ae01984648ceb 0x19d6233867508c5 0xe524b6c25f04a1) (w 0x7b4160896f86fa 0x1554427497183d6 0x15442aa884692e7 0x25de24283c692eb)))) (q (q (q (w 0x15f24bcc2010b31 0x7022bec1e10b12 0x154c422497b816e 0x21162aa88cb0846) (w 0x18024bec32d071d 0x18fa4bfc47d0532 0x22dc36d49818b56 0x205c19688428db7)) (q (w 0x227c09084ee902f 0x1c8438b44ef8026 0x98413282868e2f 0x22de11382868e43) (w 0x36a38ac73b0e29 0x12142324983857e 0x2dc2a88908930b 0x217a484c9750896))) (q (q (w 0x1ccc37249878aa2 0x2ec3d546e58d9e 0x7e41874733816e 0x26262f4866e8f57) (w 0x70a4c5c655104d 0x17fa4c6c0b70062 0x1cbc386498f8bd2 0x85c114831e8e1b)) (q (w 0x26461ef84668e5f 0x264e4c585511035 0xf1a4cac05b08c5 0x2ec2314997899a) (w 0x266e1eb845e9333 0xf1a4cec3e109e9 0x1ac4398499f898e 0x16a430f86468d63))))) (q (q (q (q (w 0x2686119864e8e63 0x119a4d1c7170bb5 0x1ac44c049a58176 0x8a410b46b18402) (w 0x1cbe39783229303 0x269e1cd82fb0731 0xed400089630d9d 0x258e17a83968d9f)) (q (w 0x26a603683790341 0x1ac20f2c1e50029 0x2740df49ab8532 0x26be1bc81aa935b) (w 0x15ea481c90303c5 0x1141e3457b8b12 0xf0c2a7404583de 0x11f42b841ef8a9a))) (q (q (w 0x153e03184668a9b 0x13c2391c7070e45 0x227c46449b18956 0x19f633e81e29193) (w 0x18f2168c2d1063d 0x15b2452c671114a 0x1bdc3a048a99152 0x26d6338851b1367)) (q (w 0x16924dbc5510a6e 0xe2a4dcc40707fa 0x11142f949bb86d6 0x1154498856a8be7) (w 0x16f430649bd88de 0x126c24c86ce937f 0x181413485f28933 0xf7c27a449b8c1a)))) (q (q (q (w 0x270e29b851e9383 0x265245bc8b70515 0x2ac232499580c6 0x1c163918704938b) (w 0x16b62d684790bf5 0x6e2391c171037d 0x11b42b849c7813a 0x272e15f839a9393)) (q (w 0x138433887470ddd 0x27363a086708e8f 0x22a24e7c5431151 0xdc41cb49d18a6e) (w 0x1ce439d874093a7 0xed239cc6690ce2 0xec0a946d78dae 0x1d0639b866a8e77))) (q (q (w 0x15aa4eac0350b41 0x1bba39ec73d1146 0x4643a346ef8e0e 0x1af636686bc8e8f) (w 0x1b36338830d0e92 0x228e276803309e1 0x117a326c3490c99 0xfac4ebc463005e)) (q (w 0xc410b43eb88be 0x6ca4ecc31d063e 0x22e433849db8232 0x167c45785a69173) (w 0x191e2de8646915f 0x15ba4eec02d08c9 0x8b42e749df8dfa 0x1b5636a83b493c3))))))) (q (q (q (q (q (q (w 0x19c24f1c55b0ce1 0x24c42b7473d8e7a 0xed24f2c08708aa 0x143c32546e58dca) (w 0x1be638386f893cf 0x15ba383c1190619 0x229e29b89e3114e 0x26ce33889b30a39)) (q (w 0x13b24f1c3cf08a5 0x16f430249e987be 0x15f61d6857c93d7 0x15ea4a2c0f51289) (w 0x77c170457b83c2 0x8560ed821485c3 0x12c2316c58f0c59 0x163c31744b18756))) (q (q (w 0x15fe0f0857e8c5f 0xb7a1f3c3a707cd 0xeac25a42df83be 0x93e0ee824e896b) (w 0x12ca128c1dd04a1 0xeac25b44b38756 0x8660ed8218896f 0x2362171c1df05c5)) (q (w 0xe9c1f448d98b16 0xb760ef82dc87d3 0x18c246ec58f11b9 0xea4214458f8b1e) (w 0x10ae1d4842a8853 0x173a318c3a91165 0x162c2e945cf8b16 0x17c62c685f08ba7)))) (q (q (q (w 0x23922e8c58b0ba1 0x242446648b383be 0x1cce058873291cb 0x16e2484c1dd12d9) (w 0x75412145b98b06 0x16ee2c185ba8487 0xb32312c5870c49 0xe8c24f42cd83ae)) (q (w 0x12761d1849c893f 0xf52120c1d50481 0x7642ba43d5873e 0x15de0ec85768aeb) (w 0x25323d6c3410f59 0x15444e1494d8242 0x20c641888cc92db 0x23321c8c3911241))) (q (q (w 0x7544b346c78d8e 0x259e2a889d09243 0x238a24cc3a30931 0x155c45348e3874e) (w 0x19fe33f8000914f 0x2340c6810001 0x19e400046778cee 0x633d80008cf3)) (q (w 0x78a33dc6a103c5 0x1a940f146a18d46 0x78e35381e28d47 0xed2352c6d10769) (w 0x1d2433843b58da6 0x19c63a286708d4f 0x1a8233bc7350ced 0x1cd435246a18e6a))))) (q (q (q (q (w 0x19e639486788d4b 0x1a8a000c71b0001 0x1c6c1da46a38e36 0x1a3e37d868e876b) (w 0x19fa368c6fb0dd1 0x1bec36a467f8df6 0x1b0636186c08da7 0x52340c6c30d01)) (q (w 0x7a400a41db83b6 0x7860f0801483d3 0x520e8c1d10029 0x77c00a41dd83ba) (w 0x79e0f3801483bf 0x52361c7b90029 0x1e3400a46d58f8a 0x1bee3e480148dd3))) (q (q (w 0x5238dc7d50029 0x1dbc00a47298fa2 0x1d163eb80148e6b 0x523a4c7cd0029) (w 0x1c0fb40158e9e 0x3600681f6800f 0x7da008c01103ed 0xe942ba41f78f76)) (q (w 0x15de1d285768aeb 0x15da2bac5810ae9 0x20d40c645778b02 0x15ee1d6857a831b) (w 0x23622bfc5890afd 0xeb40f0474f845a 0x7463db81d083c3 0x1b521cec39d0d85)))) (q (q (q (w 0x20d40fb46c39066 0x1b563cb86e883ef 0x1c6a374c8370df5 0x20f439446fb9082) (w 0x1ca63bb87348e37 0x1d2239ac8430e89 0x1d6400a47459076 0x1d262af89da802b)) (q (w 0x1d1a3acc5551379 0x10544f147478abe 0x19ac1c0863a8edf 0x1a1c48d872b0bfa) (w 0x19ae33889cd0d1a 0x1dde006800703bd 0x1e362d885b31205 0x17fa3dbc68d0d89))) (q (q (w 0x19fc35c47b99172 0x1eee20c83ea8d73 0x1f1603d815f037d 0x119422f805f0851) (w 0x183413489608f93 0xda434147cd8c0a 0x1f5631386468fa3 0xf2e1e883cb0d9d)) (q (w 0x5b40df80530345 0x1b3e1bc839887a3 0xe3a3ebc0fb0961 0x140c748338f6e) (w 0xb6c097831e906b 0x210e2de849a906f 0x6ca3dcc5e90f71 0xe6246cc8c50d3a)))))) (q (q (q (q (q (w 0x115a4dec28d06c6 0x19b21e9c08307a6 0x1edc1c549c38e6e 0xc49c846493a3) (w 0xb40ed49db80be 0x1a8438885b893c7 0x27b605181c08e23 0x231e270807b118d)) (q (w 0x240a4f7c1350381 0xb22481c5ed0bd6 0xb261cd839704ca 0xe624f8c363072d) (w 0x17ea4f9c2bb06de 0x125c27849f59172 0xdc41a0839693ef 0x27ee01784f493f3))) (q (q (w 0x26d2372c6e50939 0x11bc39e49b5882a 0x27f609384f08e7b 0x56a4ffc07b0375) (w 0x88431d4a01846e 0x19a2501c5b70c02 0x125c2764a058bd2 0x12d2503c51b0792)) (q (w 0x282627984ed01f6 0x282e1ed85bf0b3d 0x167a506c2c50731 0x101c3034a0f87b6) (w 0x3ac24f4a118c16 0x3224fc4dd09c2 0x10f406e4a1386ee 0x285e1e484f2942b)))) (q (q (q (w 0x168250cc6830e25 0x163a50dc5a70802 0xf942794a1d8606 0x288617a82de943f) (w 0xc7a511c6c5071d 0x17ac2fd4a2581fa 0xef42df87cc8bd7 0x28a608789f6944f)) (q (w 0xf1a515c2d90639 0xe6a2a2c5470a8a 0x4dc50f4a2d858a 0x1a2634488c4945f) (w 0x852518c3430729 0x28ce2d0859f006a 0xc8c19082f305c1 0xc9427b864a946b))) (q (q (w 0x28e6192838e946f 0xf1a318c4c50c61 0x14141e34a3b8b92 0x170c50745098a12) (w 0x144428783c6941f 0x28fe1aa839a947b 0x224e266843f1125 0x193a520c62f0c95)) (q (w 0xb5c1914a4386aa 0x291e2d48596948b 0x1a1c33487310bf5 0x1bfe37f891b0e06) (w 0x56a381c33d0c95 0x11a430647318082 0x292e0af81bc9493 0x289a381c6290e05))))) (q (q (q (q (w 0xd243254a27880a 0x293e03980da949b 0x283a528c36f0729 0x2ac0df4a0f8af2) (w 0x29561ef859e94a7 0x1ad2483c131120d 0x13ca350c2a50d42 0x119a35ac3e11162)) (q (w 0x187c32848b18142 0xcc014815894af 0x1c142ff4a599272 0x1cce08e873294b7) (w 0x270252ec05d08c5 0x1cb42b64a5f8266 0x298635286d88e5b 0xa7614e82a10d05))) (q (q (w 0xe5a531c119036d 0x1c943124a658686 0x195c3ec4a678da6 0x10e44cb47d98fc2) (w 0x16962d485a494d3 0x29ae17884c114cd 0x29b6257813309e1 0x29ae3378a6b0cd1)) (q (w 0x6fa537c43b0c09 0x117a399c1bd0e66 0x12044bb441b8836 0x12142e487cc92ef) (w 0x12144cd4a71878e 0x29ce25784f09337 0x29d61de83c30a25 0x29de2338063037d)))) (q (q (q (w 0x1f2253cc4090a25 0xbd416e4a7b87ae 0x29fe136839894fb 0x119a537ca6f0f99) (w 0x10043e64a818822 0xef432a86530f92 0x10e44cf4a83890a 0x2a160688046933f)) (q (w 0x27a2543c4c50969 0x2a261ef84f301f6 0x2a2e07f80f71381 0xd5e2e283570c9d) (w 0x117a546c2270429 0x17e41c74a8f8876 0x226c36285710c7e 0x23143a1868d11ee))) (q (q (w 0x2a4e0b581ba9523 0x68254ac12f0379 0x1b8438c4a9786ee 0xf1c22286048e33) (w 0x2a661a9864e8c0b 0x192454dc4cf0c5d 0x11f452d854c953b 0x2a7e181864894b7)) (q (w 0x702550c1250381 0x18844814aa38156 0x16a43004aa58c46 0xc407d81da954f) (w 0x2aae1f084f29553 0x772556c16b121d 0x120c2144aaf80c2 0x5b4556448388ce)))))))) (q (q (q (q (q (q (q (w 0x2ac60598462955b 0x2ace19883650715 0x2ad60b181650cfd 0x2ade147829103c5) (w 0x1fbc008800d121d 0xb41408a8c9573 0x2ae60038ab8951b 0xa1a55dc0a50511)) (q (w 0x180c1444abd856e 0x2b061558286957f 0x12c2561c0b308cd 0x8641454ac5898a) (w 0x24241454ac7916e 0x94414249098512 0x2b2e15b82889593 0x1192566c5df0c15))) (q (q (w 0x13143eb4acf8176 0x2b4621b84288faf 0x23ee2b688fb0a35 0xe6a55cc7ef1571) (w 0xd2c1cb4ad386a2 0x1b3e15c86ce95ab 0x2ae256bc377072d 0x6aa56cc37906ee)) (q (w 0x86256dc1a701e6 0xbc2794add845a 0xdb455c4adf8382 0x9943054ae186de) (w 0xd2c1a88ab895c7 0x5842ad81b495cb 0x2b9e1b1838c8ab7 0x248a574c1cb0ed9)))) (q (q (q (w 0x1182466c8cd0caa 0x1192491c3e1014e 0x9f2575c3e1014e 0x13ca576c68b03f2) (w 0x253a577c4ed1552 0x1742578c1eb0556 0x19544b946458c8a 0x2a1c2794af392ea)) (q (w 0x77a543c3e1133a 0x21144844af581f2 0x4dc0198031134a 0x1192422c8cd0006) (w 0x1844844ad195a2 0x18c42794af78516 0x4c4497463188ca 0x13c41ff83e8925f))) (q (q (w 0x9544b24af989ea 0x2bee107832084ab 0x2bf605d81270385 0x154c57e865510b1) (w 0x216257ec8cd15e6 0xa2a57fc6550aa6 0x2692580c1dd03b6 0x2692581c3a70752)) (q (w 0x2bfc1f0899d0a52 0x60c0bf8b01108a 0x2c0c05d8afd030a 0x702294c8cd15e6) (w 0x21164668af30176 0x118c1ef8065158d 0x49c42249a588ca 0x1544294855310a6))))) (q (q (q (q (w 0x2c453b4529919a 0x4dc09887c2908b 0x6f454588e490a7 0x233442288530382) (w 0x29de465897507be 0x167c2d3822d0429 0x2bce21d8462842b 0x6ec07f816d0f85)) (q (w 0x1df4055812713fa 0x27f60e781cd0ebe 0x13c457ec0ff11c9 0x49c418850d0382) (w 0x232c466832d10ce 0xdfc36388ec9063 0x1d7c2748aa286ff 0xf841bf81cf13fa))) (q (q (w 0x6f457e84f486ff 0x20c41bf81270382 0x261c4658975119a 0x3f4397437f94ee) (w 0x7040de88e5016e 0x25d429488cd0272 0x218a363ca771196 0x8d4433860d1356)) (q (w 0x20c61928353045e 0x20c44d5c37d072d 0x2192418c1ed03d6 0x1c342cc85730c3a) (w 0x9f400886ad0606 0xe6c1cb828d0576 0x27f63ef82c90402 0xa64358850d10cd)))) (q (q (q (w 0x190c2c746b189ee 0x219430e84cf05fe 0xbfe38685990ae6 0x9f414686450c19) (w 0x1ac443182ff0d5a 0x13dc41889fd064a 0x13c41e483d708b6 0x5ac07e80ff09ea)) (q (w 0x214c3af81bd124a 0x2c447280ab016e 0x25d448688cd00f6 0x14a43ef82011196) (w 0xdfc4c98a77130e 0x233447686c70fda 0x13ca17fc5511196 0xdfe1f0899d098a))) (q (q (w 0x1c7a294c0b713dd 0x4c40de4599816e 0x1ab61ef85a68c8b 0x852358caff05fd) (w 0x2dc37d46c787be 0x1ac449786550162 0x19544b988cd05fe 0x4dc37d47df85fe)) (q (w 0x1f7c0df81c10306 0xbfc32a86b1125e 0xb8418f42ff919a 0x28d410b81ed0452) (w 0x80c0fe89648d63 0x80e14c875483fb 0xf523efc95110ed 0x12521cfc39f14c2)))))) (q (q (q (q (q (w 0x1a2c13c4495887e 0x162c52a88689063 0x18c44e048538b12 0x2592318c3df1322) (w 0x29421d2c3a50b02 0x109437d48cb8576 0x102420084f2919b 0x1ac40168a3491cb)) (q (w 0x243627b8a168d63 0x2496016802f0b4d 0x29ea4b2c47d110d 0x23ca4b9c3bd11c2) (w 0x2bd24bac135025e 0x261e190831d026a 0x11924c2c3d91309 0x121624287cd0802))) (q (q (w 0x24e24c9c5bd0b41 0xffc49c49ef8802 0x285e0b681be93fb 0x1d321afc35f0515) (w 0x1d6a530c089012e 0x29865308799010a 0x180253bc3cf08ad 0x25c34f4a7b88e6)) (q (w 0x1e4c0e3875695fb 0x2c162a1856c95ff 0x906120867f0d55 0x2c1e3b482b3104d) (w 0x21cc00680070df5 0xab415380069613 0xa1413082509617 0x1c0ee8284961b)))) (q (q (q (w 0x1c0ed81f7001a 0x1c3d84b0f801a 0x2c3a588c809001a 0x2d40e04b0f83ee) (w 0x5fc42a4b138246 0xa1402d89e2962b 0x4458849e3850e 0xd8432b82de9623)) (q (w 0x2c3e0088b0e962f 0x1e7c003800d0da9 0x1ed258cc79f0022 0x207c003800d0022) (w 0x83409483229637 0x2c7e05a87b4963b 0x1834590c44112c1 0x2bc58f4b238c0e))) (q (q (w 0x1cb6396863c963f 0x2c960be81810f69 0x2a52593ca1b07cd 0x169a594c32301fa) (w 0x8a41424b2b8af2 0x131c2584b2d845e 0x2cc601f8154965f 0xa0e11782290505)) (q (w 0x2cce238847d1099 0x1dca472c8e50ba1 0x1cfc22a4b358a72 0x2d41148218966f) (w 0x114a59cc287050a 0x1841284453882a 0x2be2141c1bf0506 0x5f43224b3b895e))))) (q (q (q (q (w 0x2a405780148c8b 0x4e43ee4b3d816a 0x2d061068322967f 0x4e404e80a30fb9) (w 0x4dc01781c29687 0x14dc2a1877c968b 0x2d261b68396968f 0x104e20b84130931)) (q (w 0x1e220bc23102a5 0x1e60d081a5088e 0xe6a5a5c0310381 0x8441444b4d86a6) (w 0xc41444b4f924a 0x10244f04b518056 0x193a5a9c6490c96 0x18bc26783bf13c2))) (q (q (w 0x6401c462f96a6 0x1a3c0f1401987f6 0x32406582570032 0x12441de84928033) (w 0x3261e1848e8073 0x32e05080a70da9 0x94212bc46f0add 0x7ac596828900ba)) (q (w 0x17f2114c22f0452 0x123e14b83fb8b56 0x147a248c04302a9 0x12341e34493882a) (w 0x27d62f489f48d1f 0x118a596c5370f39 0xd0c52844238846 0x2d5e1a1831c96ab)))) (q (q (q (w 0x7cc5acc26d129d 0x2d76130828496b7 0x2ca25afc3430c9d 0x4041704b29825e) (w 0xa1a30ac2f90c2a 0x2d8620385cf0c06 0x23ca5b1c2f90639 0x1c742fd4b658fba)) (q (w 0x2da602e828496cf 0xc8418e80f905c1 0x2db632987a696d7 0x9b4142820f129d) (w 0x2c625b7c1eb04c2 0x26925b8c37906ee 0x2da414449a58166 0xb0415d8b1896d3))) (q (q (w 0x2dac1ad831c96e7 0x27bc5b0846486b7 0x12161de848496eb 0x2dde1de84291129) (w 0x25225bcc5cb1645 0xd544e94b7b815e 0x2dfe201804696fb 0x2e06279815b006a)) (q (w 0x2e0e0e481cf0e99 0x2e16450868d0e55 0x2e1e16082bb1571 0x2e263fa846f0fd1) (w 0x2e2e15c82bf1571 0xd3c5c6c10902b9 0x48c4874b8f947a 0xeb42bf4b91823a))))))) (q (q (q (q (q (q (w 0x2aa61d58aa88aff 0x17ca3ebc4e70fad 0x162c4f045f38b1a 0x25d609c897493c3) (w 0x2bfa572c34115c9 0xea45344aff9706 0x267e1d5899e94d3 0x2e42065c0ab0195)) (q (w 0x443bb4b83824a 0x2e4609189ec8eef 0x1dba5a0c13b1681 0x157c531476f8ab2) (w 0x7660ec83a48abf 0x1b921d2c0091191 0x161c53346e58746 0x269600189a49193))) (q (q (w 0x2d4a120c1d50481 0x7ac5bc4a6392a2 0x7d60fa8b8e94cf 0x240a3ddc3bd0f75) (w 0x161455249038b0a 0x7f60e981fc954b 0x3123c6c5830f19 0x1dda061c0c30006)) (q (w 0x155412b40c583ee 0x1dde0f98af084af 0x26d239ec5550e79 0x22dc5ba49b58ab2) (w 0x11c4044845695e3 0x26a2a9c553079e 0x10a25a9c6790d26 0x2c42292c0630a4a)))) (q (q (q (w 0xac4fd4b119012 0x41c0b5807893f7 0xe5a03cc00b06ee 0xf9a083c34d153e) (w 0xf9e44e857913aa 0x2b7241ac0031069 0x1de244ec0350b36 0x9424eac74b08e2)) (q (w 0x2dd61428b6904c6 0x1ed25bcc3bd12c1 0xa225c7c00f0026 0x85a5c9c07b03f2) (w 0xd6c5cac2e1000a 0x16343034b9785ea 0x1864492458b8b16 0x2e6e01583209733))) (q (q (w 0x206a5bccb790ba1 0x5ac54a4b9d8caa 0x298e1078a62973f 0x2c7c09782db0645) (w 0x2c6c12381e69743 0x2e3e5c782d305b6 0x19d25d1cb771271 0x178c2144ba580ca)) (q (w 0x278e03089e2974f 0x286e2d08a1b0ba5 0x2ea60978a251529 0x16ea5d5c1250379) (w 0x89c1ad45bb9432 0x2eb61138b6a9433 0x26764ce82170641 0x2ebe4c3820d03b5))))) (q (q (q (q (w 0x2ec609781351601 0x2ece05c80b30da9 0x222a5dac0b912d5 0x2c025dbc87d0b56) (w 0x2c2c0068bb98022 0x2eee15382ad03ee 0x2c2c00680110dd1 0x1cd2585c2ad054e)) (q (w 0x21dc003800d0022 0x2c9e59385a690ef 0x28925dec71d131d 0x109c33a4a25825e) (w 0x289449544278006 0x2c0c05d8baf1762 0x296e2f48a5a944b 0x2447989751251))) (q (q (w 0x18ae315861c92eb 0x2efe144874f08c9 0x2f061b7836d161d 0x2f0e40286551021) (w 0xc7a5aac2bb16a9 0x445844bc5825a 0x440f04b0990e6 0x2f1e2c48007001a)) (q (w 0x3125e4c20f1435 0x440ed4bcb859e 0x29461538a50979b 0x2f3e3b48473109d) (w 0x14f63c3853d10c9 0xd825e8c5ab0c75 0xc821b9c373059e 0xa7436b4bd38066)))) (q (q (q (w 0x2e6e0168b9a97ab 0x2f5e20384050c9d 0x1d321b9c17706e5 0x2de45914bd98532) (w 0x2f6e099831e96f3 0x2f2a5eec20f0639 0x2f7e18f83210416 0x172c54eca9d16bd)) (q (w 0x270e34689c296bf 0x17143248a9b0c9d 0xd1c5e34a9b86a6 0x13244514be1867a) (w 0x2ec5df4a099412 0x340038744977f 0x772436c86d0022 0x1fa25f1c011000e))) (q (q (w 0xc823f4c8490402 0x16f45194be58252 0x2fa62c58b0e97cf 0x525f5c1610ee5) (w 0x1c3744bed801a 0x2fbe434800d0022 0x2e5e1cb8b9713b1 0x1832418c8310d4d)) (q (w 0x4c0c84bf18912 0x4641874bf3801e 0x2fde26788dc97eb 0x2a625fcc02b0379) (w 0x1d42a445c58b8a 0xb1a54cc1a50342 0x2fee06f80dd0462 0xe62419c32d1065)))))) (q (q (q (q (q (w 0x2a455e4bfd8566 0x300615c839897ff 0x1f42601c53f0da5 0x11d42f547d186ca) (w 0x301614e87268bd7 0x1b5a121c04b0485 0x189229fc5410a7e 0x9f2177c2ef180a)) (q (w 0x2722121c2790486 0x150460149c98a02 0x21560b588549807 0x1c7a602c07b08c9) (w 0x2a40df4c07814e 0x302e12682869813 0x15ba4a4c09f1291 0x2cc1434c0d8a6e))) (q (q (w 0x24964928b26981f 0x26b2608c0b91211 0x109423149ad82da 0x127260ac0a11827) (w 0x16f43244c178976 0x155c0e489d09833 0x274617f868c8aaf 0x2b5260dc38b0d8a)) (q (w 0xc0c1be4ad586ee 0x18a41a6864a983b 0x303623e8c0c983f 0xbfc23e85430d11) (w 0x308e1a68ad69843 0x25a2612c1170ce5 0xc040ab8153004e 0xb456e4c2785f6)))) (q (q (q (w 0x225424a84629853 0x255422283c6892b 0x44461248958c16 0x3096280856a92ab) (w 0x19fa149c2931549 0x225233fc0910116 0xbfc3534895899a 0x1a9437985029857)) (q (w 0x18342f78a3a8d4b 0x122c34746f38c16 0x2bd251dc6f30d1f 0x2bec18e8b6916a2) (w 0x2da45644c2d841e 0x23ce08f88f29593 0x16fe2df848d0c19 0x30be2d588b90c01))) (q (q (w 0xd242e185110c9d 0xbd417d831c8a23 0x30c61038b6a8b87 0xc6a619c14701b9) (w 0xc6e17a81ed184e 0xb32613c9671035 0x14dc4334c358d72 0x25f614a897c986f)) (q (w 0x5a633c869702d1 0x7e413a82890fb1 0x30d213ac28d00f6 0xe3a076c1d701da) (w 0xa7e19581d7853e 0x25e245bc0b3116d 0x2e41454979879e 0x10362068046986b))))) (q (q (q (q (w 0x2ccc3ad846f0ecd 0x30e6043869e9667 0x270a61dc471108d 0xb0c30649c38a6e) (w 0xa1a61ec4890b96 0x31061228c3f8552 0x310e15782070511 0x2f8a622c2971131)) (q (w 0x192a5f1c1f7001a 0x136428e4c47869e 0x80448844d98df2 0x231426c88d89223) (w 0x16a452444d99152 0x31260ed831c9493 0x1d7a625c41512d9 0x2bb41904c4d8a6e))) (q (q (w 0x1a9e34f86a7021e 0x18e2576c20b16d5 0xc82627c5870b06 0x9f41c781f9064a) (w 0x314e2de864e98a3 0xeb61d683a70b3d 0x36a2cfcbcb13b1 0x1f4429f4c558082)) (q (w 0x1c0088bec98af 0xc002819097db 0x316e023815c98b3 0x54a62ec10b0345) (w 0x5d43de4c5f8212 0x77c6244c6182f2 0x8ae11583209893 0x2f12398c3450e61)))) (q (q (q (w 0x20ca631c33b05a6 0x1040a94c65852e 0x19e434b816698cf 0x1d2a34bc0ef02cf) (w 0x1b52634c1cd039e 0x11b46124c6b823e 0xd3c314864a984b 0xcb427e863e98db)) (q (w 0x1334269815498df 0x48c05181b898e3 0x212c2f4884c8373 0x1c008872898e7) (w 0x5b44e34c75801a 0x143c0858156938f 0x1c008871a98ef 0x7343bc4c79801a))) (q (q (w 0x31ee0b687448ef3 0xc3a63ec53710c1 0x8ac0ad4c7f821e 0x8561e482148457) (w 0x1dd2640c6290c91 0x9b43034c83838a 0x32160bb87b48c0f 0x1dca643c25f17c5)) (q (w 0x2f444424c89838a 0x1d2a43cc8791102 0x1e923a5c1c5038e 0x2ba43a64bd197b2) (w 0x25c3c84ae98e96 0x80c4074bd99002 0x213414c875a8407 0x1e640e3875a909b))))))))) (q (q (q (q (q (q (q (q (w 0x323639b89889917 0x1362647c36f1801 0x1c3e144d997d6 0x31e2648c011001a) (w 0x2174648486f90de 0x31e63b08bec90bb 0x1e22648c0850ea9 0x2140db4c938a86)) (q (w 0x325e2a18784992b 0x326615c82c510dd 0x2a7264dc2bf1699 0x7b411382331456) (w 0xcfc47c4a2b867e 0x327e2e18b6a993b 0x312650c6531045 0xae41c94ca38fbe))) (q (q (w 0x329e1bb8b08994b 0x1d0c34f86ed118d 0x296a463c8ab08d2 0x313463e88630532) (w 0x2bf44004a5b8a6e 0x32ae32d88829953 0x2be2656c4cf09e1 0x2be619084f5006a)) (q (w 0x3292657c46f1155 0x296c2b64cb186f2 0x32ce64881b694b7 0x296e52d8709117e) (w 0x22a265ac43f0a91 0x21434f4cb7968e 0x32ee1bc8a129973 0x1da2297c1790a5d)))) (q (q (q (w 0x1da265ec84f08e2 0x2bb265fc8ab08fa 0xdb45844aed83da 0x25445aa859e9983) (w 0x259c42e459f8686 0xefc2048a4096ab 0x27641678a9d0b9e 0xb3c58444098686)) (q (w 0xcfc0f68b5e9483 0x18bc1ad8a3096bf 0x2cda1adc1ed1456 0x13ca518c6fd08e2) (w 0x1c5e64b3787be 0x25725e6c00d03ee 0x330e2d5895d8d1a 0x264445ac3a91169))) (q (q (w 0x2cd4402499187be 0x1a343308b66998b 0x11bc2d58b850e7a 0xb042e08b2296cf) (w 0x2d7c2cf4cc783d6 0x2b541bc886c8b3f 0x440ed8b5696bf 0x7dc06280071993)) (q (w 0x332e56a8379001a 0x2b54666c3791621 0x19541cb8cb7199f 0xafc32a8a5a99a3) (w 0xc84087839b0582 0x296e3298cd10416 0x1d2c3b08ad517d9 0x2b54588474b838e))))) (q (q (q (q (w 0xe5c1cd82650ec3 0x2fb415f875497db 0x7140e3839b0ee6 0x231c6544a5b94b6) (w 0x22d645a8466918f 0xde45844bed80f6 0xe5a654cad5072e 0x231c42c4cd186f2)) (q (w 0xbd418f8bc5021e 0xe6c1328ca906fa 0x2b5458448c7872e 0xe6c132878719a7) (w 0x2bb446381c5072e 0xc0c53248c794b6 0x16f460c8a9d14b7 0x25446658396953b))) (q (q (w 0xb4608f82d09997 0x2e02666cccd072d 0x13f44014b81825a 0x307266bc81319ab) (w 0x307651f8a6504ca 0x13c40ab84cb1289 0x20124a2c12d178a 0x136632a8b4709b2)) (q (w 0x17143258ccb1839 0x2e0260ec8c709ee 0x200c09683210416 0x2e0627b881309fa) (w 0x2b541cd82bf1621 0x251466b4cd99962 0x231c27b8b8119b2 0x18bc5b548c7983a)))) (q (q (q (w 0x16ac4bf462f92a2 0x4b44ce8af892ff 0x2be601a8216933b 0x16b25c0cbad0735) (w 0x1afc35183b50bda 0x25743108623066a 0x16ac2f5872b1142 0x25ba19ac68d0e3a)) (q (w 0xed60f681eb057e 0x17b64ec8b9516d5 0x1d9c351c5e907f5 0xb4c66646bf8eca) (w 0x32524b7c27113b2 0x231434e8755038e 0xe6c1138321021e 0xb4c588496f92de))) (q (q (w 0x25ba5cac27113b2 0x192a4b7c8c719b2 0x2764286899d0c2a 0x267632a88048c2b) (w 0x9c430a84d91005 0x1366463896f15d2 0x7cc15d8b590729 0x276426c82d31622)) (q (w 0x1d5230ac8c704e2 0x1c7430a880f12fe 0x202c26c88130d1a 0x7ac4d544d9918e) (w 0x25bc26c861583da 0xe6c1328b9489b3 0x25bc26c83b5072e 0x17a444143b5918e)))))) (q (q (q (q (q (w 0x32a40f68b8089b3 0x18545cb496f876a 0x25bc1da88c704e2 0x31d21dac3410f22) (w 0x43c65c4615857e 0x2a745168bdf0ed6 0xd0432b87df1196 0x231e2f487388fbf)) (q (w 0x13dc325861f110e 0x19745a388831152 0xed432d834116fa 0x324c4f889889197) (w 0x2214346873713a6 0x196c3ef88cb1112 0x1f7e1da83410cae 0x1022465c6570769))) (q (q (w 0x9c44a8859f06b6 0x232c44583b50682 0x28ac63a435b8fbe 0x299451f836d06de) (w 0x10261a08b7d12a2 0xd0420489d30f11 0xd6e1da835b038a 0x13dc27e894510b1)) (q (w 0x2d1c1ad86571152 0xed41a089d30cba 0x82c11985a086b7 0x10263bf8c748417) (w 0x22ac3b4847d192d 0x30843bd459f9152 0x167c27e875d10ae 0x1d761b883928b3f)))) (q (q (q (w 0x18523bdc36f1949 0xe5c1cd836d06de 0x27e43c346158efe 0xed41ad8657038a) (w 0x18564e9861486b7 0xd6e1da835b1279 0x247a1dac6190415 0x2e6c624477f82da)) (q (w 0x1e260de81c102da 0x20dc3c481351891 0x2b5c15f81f68f13 0x32c44d687890736) (w 0x2740c181be8fbf 0x312410989868307 0x24f609a89ec9197 0x25165a181390381))) (q (q (w 0x25be6658227147d 0x8ae0ad822b008d 0x299451f896f11fd 0xedc1dd822b0a26) (w 0x2e6c62482d30fba 0x16c41b831f0642 0x8ae09281bd0382 0xedc57680471225)) (q (w 0x312435882e105ee 0x16c5d4831f1736 0x8ac09281bd0382 0x1f7c32a818e8457) (w 0x2ea437d42e1906e 0xb840de81c100b6 0x70402d822b1722 0xd6c1388125037a))))) (q (q (q (q (w 0xb8632987448457 0x181e15d86070731 0x16c0608a8b0fb9 0x1f7e02d818e8d63) (w 0x2a5241bc4ab13f5 0xde4499417f82fe 0x244e0b681bc91ff 0x4e40de86b10381)) (q (w 0x8ae1a0822a8d63 0x70a499c12f0df5 0x10e4292496f8162 0x261e05d8bb28a4b) (w 0x25d24d5c2bf1931 0x21a45854975801e 0x15762ae8a7690d3 0x1eea229c55908a5))) (q (q (w 0x7c403c47bb8772 0x27660f68a9a80f3 0x30324e4c5551391 0x162c4a749f18aa2) (w 0x16ee2c185ba929f 0x238a18dc2fb0635 0x7cc37948e38b16 0x27e60f98a3a8de7)) (q (w 0xa0a2b0c56115f9 0x75400c428383d6 0x25d600989748033 0x124a2aac5551849) (w 0x162c44a44938ab2 0x225615e89f88ab3 0x2c222a8c5511385 0x11c422a49c38672)))) (q (q (q (w 0x3261df80c893f3 0xdb451dc2c11611 0x29de4f983970736 0x195c53b833f1385) (w 0x286253bc22b13e6 0xe5c1cd82c906da 0x286653b822b04e2 0x6fc0de809d1265)) (q (w 0x28641cb835d127a 0x1bea1aec22b06b6 0x195c1ae49338302 0x2f8a115c3410456) (w 0xafc584435d84c6 0x29de5d488ca9433 0xfea545cbb712b9 0xcfc5844a958d0e))) (q (q (w 0x2a761b78cc09537 0x3322576c3770725 0x7dc6518007001a 0x2544319836d1456) (w 0x2192515c2650686 0x13f442c4afd92ce 0x2d0e35188689617 0x2d6610789411859)) (q (w 0xe5a5bccb79129d 0x2a7415382ad1386 0xdbc54d4b81855a 0x2e044d383990736) (w 0x270a1b7c22b0fb2 0xe5a4e1c2a7055a 0x16245e383910672 0xe4615382ad1792))))))) (q (q (q (q (q (q (w 0x4944458ae90b3d 0xd041cb837d0636 0xe6a18dc2b3054e 0xc6e18d859f8682) (w 0xc6c4e18ca7072d 0x2a6a4e1c2a7055a 0x269c1cc839b06f2 0x1f641b7831b1386)) (q (w 0xab4584431b8456 0x270e059842686df 0x2fa2545ca8b110d 0x32743ec82b5134e) (w 0xe645b787d89537 0xc6c54d81f30576 0x186418e41f38456 0x1954431431b841e))) (q (q (w 0xd04616431d92ce 0x21b25b7c20f1282 0xab415383771686 0x2d0e1cd8397051a) (w 0x2c3248bc379122d 0xe44107839916d2 0x2b141df8c5a961b 0x2c7430e86550962)) (q (w 0xc0c169830105a2 0xe6c15982ad072e 0x1a1c5a14b1d8682 0x21bc43b837d0ce2) (w 0xe5c15682a7163a 0x2c342bd83410736 0x8ac32b87d90ca6 0x2d6c5bc4b1d83e6)))) (q (q (q (w 0x2d0e15a892d12e2 0x2c8c5bc822d1591 0x2d445cc8322845b 0x8b25adc20f0512) (w 0xad44968b4306f2 0x24b632986570fb2 0x24b43ec82b516b1 0x8ac0f98b1d0682)) (q (w 0x1a9e04286a683e7 0x2c2258ec22b0fc1 0x1a8c4374b43840e 0xab4146886910da) (w 0xb6458e46a3854e 0x21a60f98341178a 0xb3c4348a511685 0x2f1416c812d0642))) (q (q (w 0x17b2167c1f30682 0x1a8a16ccb6b044e 0x304c3a245ed9172 0x18042f48c7308d2) (w 0x1afc2d583fb14f6 0x1a3438e887d110e 0xacc14685ed05a2 0xc8432f8281041a)) (q (w 0x7cc1cd8b1d025a 0xd041678813059e 0xe6c63185ec8d47 0x1a8c0f9822b0fb2) (w 0x1a8e11587d88bdb 0xb3c40983410bd9 0xdf417a8bc48bdb 0x7cc1cb839b04ca))))) (q (q (q (q (w 0xa4c2fd42f5859e 0x223c448863b0c02 0x250c42442938b56 0x10441e4845d08b2) (w 0x7e418b85e509e6 0xa1c142826d00f6 0x1f6415382490732 0x19c436f870f0456)) (q (w 0x2c2454584f70afa 0xcfc19c81f30bda 0x194c44382f5064a 0x7b461842f58bda) (w 0xddc1b782d88673 0xbd41cb839b06f2 0x1b3c58842d9859e 0x194c1a082d885eb))) (q (q (w 0x17b4329888b0bda 0xdbe32e886485b3 0xdf619f82ad1859 0x15fc2f083910509) (w 0x83c4a0837d1792 0x2c321c8c6a305b2 0x2f241c885790cae 0x1a8c107894106fa)) (q (w 0x13dc4fb42d985b2 0xe460b0878686fb 0x2a6a19cc33f0671 0xb3c19c894f14fe) (w 0xb6435182b504e2 0x128c656861c859f 0x239430688e1078e 0x2dd418b83131252)))) (q (q (q (w 0x8b419f87770bde 0x194c32b892d0af6 0x162c13881f3059e 0x7ce16c86a3056a) (w 0x7ca116c4af14bd 0xb6435182b516de 0xea405e846683e7 0xb3e00483a7001e)) (q (w 0x21da038c0710891 0x215a16cc6b709fa 0xe6a189c88909fa 0xb5c5ed4317855a) (w 0xcfe15f83928673 0x2f6a22ec20716d1 0x27c605457985b6 0x2c7c0e78b3c8afb))) (q (q (w 0x2ea44c08b288bc3 0xb5c099872e8bcb 0x4942f081c085af 0x254c4c08a448bdb) (w 0x1bec0c081bc8d47 0x69a35bc1250d46 0x259c3c386bb00d2 0xd8c4548531139e)) (q (w 0x1aee3ec8c45197e 0x1e9a351c11f0d45 0x1bec35d86bf8392 0x1a8c0f988270d6e) (w 0x259c32e88628d6f 0x1d9c4d687a48d77 0x7340e781c90f0a 0x1a8c35b871b0d76)))))) (q (q (q (q (q (w 0xd82351c1f3104e 0xa34520889906c6 0x252c4ca88b71882 0x32bc234809f109e) (w 0x7cc41388ab197e 0xc9454546b78496 0x1a8c35b86fb12a6 0x1e9c47585ec8d6f)) (q (w 0x7cc41386b70392 0x2d92351c8870d46 0x2f541fd46b7825a 0x17ac3e9883f10fa) (w 0x13fc2c3863509b2 0x17a433544d98a02 0x2acc26c8bb71106 0x209c346871d0d8a))) (q (q (w 0x13622c3c1f30cb6 0xbb448144d98c46 0x19b443c87cb1072 0x136446386691406) (w 0x1cac38e850109fe 0x1594413868d0e6e 0x7cc2c3865b0ad2 0x136632b86a3110e)) (q (w 0x1ebc48145879022 0xccc19885fd0ffa 0x1c7436288c30c6e 0xa5c28084ff0d1a) (w 0x18de05481c08c6b 0x19ae19181011469 0x1a1c46f85e91941 0x1ecc4108671066a)))) (q (q (q (w 0x202a351c815103a 0x22a438e8667091e 0x7cc351868d188a 0x11e4552448f8612) (w 0x22445c283fb0c02 0x1a3438e85ab111e 0x1ba21fdc7430e1a 0x1d8c3d085e5135a)) (q (w 0x2ac55046bb8f02 0x330c19983fa8e1f 0x73c0e486bb07f7 0x1a8c14b848f039a) (w 0x123e3ec830903e6 0x161a213c0a1084d 0x2a52247c4d9091e 0x330c33885e90442))) (q (q (w 0x1ecc4108823066a 0x2672110c815103a 0xe1c1fd433592ce 0x49431b43879986) (w 0xe1c3b187a107f7 0x88419a81cf0392 0x161c184848f0ca6 0x1c6a110c1f309b2)) (q (w 0x1e942f28335935a 0x73c0e487850ece 0x1e921c3c31d039a 0x73c0e4876707f6) (w 0x8844128387063a 0x1aea110c58703e6 0x7340e781c9185e 0x1fec31a82970ad2))))) (q (q (q (q (w 0x7cc26c82210fb2 0x20642348ab0863b 0x26dc4da89f50822 0x206c41185ab0a6e) (w 0xa7451c43879042 0x16040fc86d70642 0x22442c989430bd6 0xa7655985ab111e)) (q (w 0x7242f689f50f45 0x202c2d5829d0ad2 0x1d0c362871d0e1a 0xf2428084ff0d1a) (w 0x200c09684f709e6 0x1f741c381f309fa 0x125c536831d0ca6 0x200c09684f10956))) (q (q (w 0x161c11084f709fa 0x136440781f309b2 0xa760f988268443 0x321218ecb031601) (w 0x1e4c0e2877502e6 0x4b44794387964a 0x123e0928c6a87f7 0x200a26cc10502a5)) (q (w 0x161e27b84fd09e2 0x1e4a31ac05b1541 0x135c35b46a39906 0x1c6e1fd8b648d77) (w 0x1a8c0e681c90ed9 0x1e9c0e488268d47 0x20640e487988edb 0x20840e487a08eef)))) (q (q (q (w 0x55c4b481528f03 0x1f760e486d48f0b 0xe1e351838702e6 0x3723eec7dd0f69) (w 0x195c44548398086 0x88611088130442 0x147217bc2f70351 0x231437c88a906fa)) (q (w 0x29b40a7810286fb 0x4cc16d84af0af2 0x2364087837c8a3b 0x215e5fb861c9093) (w 0x1e9a434c7b712ad 0x259a43cc6571756 0x219432b88919616 0xe4442448b98cae))) (q (q (w 0xe4645c8879168e 0x1a9a461c06514b9 0x1a9e14a8869064a 0x132c1ba84c70351) (w 0x13c43988bcb096a 0x1da4034812d0e5e 0x209c353800b10e6 0x7cc3ec896709ee)) (q (w 0x6a61c888b910f2 0x321bac09f1579 0xfa44a588b70556 0x13cc25a83bf078a) (w 0x259c27b812d09e2 0xdcc45c800b0442 0x195c1c881a90496 0x1aea0d4c65710ca)))))))) (q (q (q (q (q (q (q (w 0xb5e0d4889105ae 0x1edc1c7828d11c5 0x13cc2528373904e 0x4cc4b384f709e2) (w 0x81c4728339064a 0x224435d8133148a 0x6a411081f305ae 0x6a632b88650cae)) (q (w 0xccc0eb42d79022 0xce619d800c83af 0xe4640184fd12cd 0x4b42c3861b0e5d) (w 0x259c0d482d70722 0x10445588800878b 0x13c424b89b7136a 0x13dc66b812d08d2))) (q (q (w 0x203429b89670d12 0xb5c32981a9078a 0xf16158845c85af 0xdca1f4c1a90721) (w 0x19ac5ed874f064a 0x161c27984a50202 0x1aec099896709ee 0xb5c0d481f307d2)) (q (w 0x147435d41018442 0x6a416b81010722 0x4ce1f785968203 0x4060d481011009) (w 0x5620d4c8110cba 0x6a216bc3ff0806 0x103a080c1010caa 0x117a022c5cd008a)))) (q (q (q (w 0x5cc65b41a992ee 0x4040bb8cb686e7 0xfa644888648723 0xe441f483730d75) (w 0x4b427843738202 0xe461b984f71616 0x1e9c5a3884910c9 0x12dc35b818102ee)) (q (w 0xdcc27e839101fe 0xdce32f810102be 0x61e0c381890df5 0x20420c4c5430ee9) (w 0x196c0808373030e 0x30ec3af41879022 0x18c02d867486e7 0xb5e16b89388723))) (q (q (w 0x20121f4c657030d 0xfa440184fd12ce 0x4b429b837c88bb 0x201422e810102be) (w 0x215c5ed410187d2 0x61c32a810086fb 0x4045d5876c8203 0x18d437d418783e6)) (q (w 0x209c0e6878687d3 0x7cc08083e902d6 0x5dc1c343e9830e 0xfa43b643878d46) (w 0x1e421f4c10103e6 0x7cc22ec7fb0392 0x195c0808bab094b 0x105417044b587d2))))) (q (q (q (q (w 0x32c3de83cf08b2 0x19c40e086df00f6 0x1f0c0e78015091e 0x179438d87b50dd2) (w 0xb860f981ad0c6a 0x7cc08083870949 0x4041f484b505c2 0x5c40e6872885c3)) (q (w 0x5fc5d586350f6a 0x5fc35f829c82ff 0x19540f9810105c2 0x5d43ee429d85c2) (w 0x174459142e182f2 0x15f402b82470086 0x2bfc15b83c506ea 0x1744304405783e6))) (q (q (w 0x68c2a483bd087e 0x2a641bd807304da 0xc7c25482070676 0x195c16d81030646) (w 0x1f7408f8105030e 0x2bfc35182b700ae 0xa7408081f31756 0x72c3ab40578442)) (q (w 0x2a4081cc690eea 0x17b407b816b0382 0xfa64f187dc830f 0x15ac4b6842f0f19) (w 0x1bf437b86230c42 0x1a344e688a512ba 0x2c6c252c2530a6e 0x12de40a87b31036)))) (q (q (q (w 0x1e543c584a51631 0xcec25b81c90f3a 0xc8c18f8207064a 0x3f407b80ff0b0e) (w 0xe1c15b8bf307d2 0x57c0c38aff0f02 0xa7408081f300ae 0x72440f40578442)) (q (w 0xb8425a41878f3e 0x40402b817f0d46 0x122460a405783e6 0x5fe1068c108203) (w 0x2a1a14ec65710b1 0x2ec18e42e1800a 0xe1e02f8464863b 0xfa65dd89150019))) (q (q (w 0x117a252c2d30c55 0x13b225ac3a70752 0xc8a25bc3ab074e 0x14760ed81df024a) (w 0x22ba2bec5f30c15 0x63428e83b7074e 0x784356418d83c2 0xede1ef8a8915de)) (q (w 0x27b22c3c9450d61 0x49c31b45cd826e 0x17b60988a728bcb 0x286a30dc12312f5) (w 0x7842cc81db03ca 0xdac4c4462b8b32 0x16841138a668c6b 0xb7232fcbe70b7a)))))) (q (q (q (q (q (w 0x1872335c8b312c6 0x200a263c4c709a2 0x92c563429d853a 0x1a9e21484668d1b) (w 0x182a358c13715bd 0xac27946b796ea 0x32465a46bb805e 0x23fc162857c8193)) (q (w 0x1bd450384528afb 0x1afe17f84150e7e 0x23dc374c2ff1189 0x2b543a58b728e37) (w 0x72441147298582 0x1dd60e4881a8edb 0x31421f84c70f8d 0x1c5e3800d1422))) (q (q (w 0x2c8c11a857d0022 0x28b42c589a70be6 0x131e32982c50d9e 0x1d6a2bec6bf13bd) (w 0x206a3c5c819039e 0x1d923c6c75f039e 0xbfc2be4795839e 0x1dd63ba879c8afb)) (q (w 0x2cca3b6c76d0f45 0x37a19ac46f066a 0x26f44c4479f8566 0x1c7439b85ff0f67) (w 0x1ac43d847b78bd2 0x73c2be46b1935a 0x17b435847c788e2 0x58c37246b18cae)))) (q (q (q (w 0x26d445488490976 0x2c4240ac2ff09ae 0x11b440a4849912a 0x1e440e4857d08d6) (w 0x1fec3e387550d62 0x200440281ef0a62 0x195c4038653101a 0x2c44160860a8d63)) (q (w 0x32447f8ad50be6 0x194c0f786b1098e 0xe143fd40c98cae 0x1cdc3db898f1312) (w 0x11bc2be86bf0e3a 0x200440680c9101e 0x195c3298531100a 0x11543e284928193))) (q (q (w 0xbfc20a873f0dea 0x10fc3948558870b 0x7bc2a484c711fe 0xbfc45444c7899a) (w 0x28c09883348afb 0x57c59981bd037e 0xcd637a8493070a 0x1faa2f9c7b3131d)) (q (w 0x1ac617f88131066 0x27e41e9807f02cd 0x2bd203fc2ff08e2 0x1d544d681bd026e) (w 0x15ec405861d00fe 0x3bc35888430c82 0x1cfc37a851f02be 0x15b447d86fd092e))))) (q (q (q (q (w 0x1ebc27b853109ae 0x20340d684150ffa 0xa34329849b0326 0x195c40488930ab2) (w 0x5ac3d8407f85fe 0x1d540de89c71722 0xf4e3fd81cf024e 0x15b403f83350df9)) (q (w 0x13dc29881ef07a6 0x194c40688050192 0xbfc32b87fb1002 0x14c40e488a880ff) (w 0x1e443fd80c909ee 0x1fe17f865700fe 0xaec5888ad503dd 0x194c24d85590466))) (q (q (w 0x7be32b88091126 0x203c23783850f6d 0x2034402853103de 0x15b20f7c6530cae) (w 0x1d5404389f91262 0x14c42638559058a 0x1054404889309ee 0x1e44329880d100a)) (q (w 0x324400807f03de 0x1d5219ac2ff0cae 0x2f6404387d90f3e 0x1524223875900f6) (w 0x7bc3c88335101e 0x2034449841500fe 0x133440488051002 0x194c29880c909ee)))) (q (q (q (w 0xee42a4407f8cae 0x152203fc07f0776 0x15ba043c3bd077e 0xbfc23880891462) (w 0x7be1608b4c8193 0xbfc10086af04fd 0xcbc0ff830e8583 0xe1604e8744866b)) (q (w 0x2d321dcc9ad0e89 0x218a1ddc3531342 0xc5a1e9c84708de 0xf741d2431786a2) (w 0x131e15b85be8937 0x1526082812102a9 0x156640d81cd0ef9 0x1d4a2dfc7791031))) (q (q (w 0x2792320c7630402 0x20c34b46af88e2 0x115428d84930092 0x15bc37e873f0dea) (w 0x20e17f841508e2 0x2aea34bc2ff0d5d 0xb0c58842118422 0x13fc37246af857a)) (q (w 0x1a5e0e386968d63 0x1afe43d82010fe9 0x208a37ac1410341 0x1ea2394c783039a) (w 0x7243c747598392 0x1df617f89b28ef3 0x1cb23cfc7d7063d 0xbfc0d9472d85fe))))))) (q (q (q (q (q (q (w 0x6de17f81b68367 0x15c226ec2ff09b9 0xbfc2b6457185fe 0x6d617f81b48adb) (w 0x146a28fc2ff0a3d 0xbfc2b7451b85fe 0x15ae17f856a8adf 0x138a270c2ff09c1)) (q (w 0xbfc26f44e385fe 0x148617f852089bf 0x11523d9c2ff11a1 0xbfc22b445585fe) (w 0x116617f845888af 0x153234fc2ff0d3d 0xbfc366454d85fe 0x1ede17f88a48d9b))) (q (q (w 0x27323a1c2ff0e85 0xbfc33847c785fe 0x127e17f849e8ce3 0x22aa3ebc2ff11b1) (w 0xbfc4fa47eb85fe 0x1a2617f86888ffb 0x20ca39cc2ff0e71 0xbfc3dc481585fe)) (q (w 0x20ce17f88988f73 0x2442418c2ff1061 0xbfc61c484385fe 0x21ee17f8c6490f3) (w 0x8aa448c2ff1889 0xbfc1ad422b85fe 0x226617f8cc286b7 0x2d9a452c2ff118d)))) (q (q (q (w 0xbfc4fc48a985fe 0x22be17f8cb29157 0x2572459c2ff1609 0xbfc0f948b985fe) (w 0x15e17f805683e7 0x882434c2ff10d1 0xbfc657422185fe 0x231e17f8a90918b)) (q (w 0xdba17fc2ff185d 0xa1c3ec48d182c2 0x237e37784e091b3 0x1872471c2d31945) (w 0xd45e9479f8f3e 0x866016821891cb 0xd4e1a9834d161d 0x23ce1428c29050d))) (q (q (w 0x204247dcbeb0365 0x1aec1db490386de 0x245631b87d89223 0x2042496c53710c9) (w 0x28423249318cba 0x118c38f88cc9297 0x15bc21a85fe8e3f 0x10d623a86fd0e3a)) (q (w 0x1c2466c13b1555 0x14d42b740718bde 0x2d8c60c494f88d6 0x87c12a4953867a) (w 0x9ec073804f003e 0x1a2c0db81b504fa 0x240a027c2ed117e 0x172430640e78a6e))))) (q (q (q (q (w 0x27ac13489be84ab 0x25760b781bc92af 0xe32112c2250b75 0x13e365838f009e) (w 0x16ee365868b18a1 0x193c20089e10641 0x1006286834909e6 0x258e0de816b0df5)) (q (w 0x1bea4b4c9c71722 0x15aa4c0c0a3013a 0x25a43b4471b8e36 0x1e9c0e68787039e) (w 0x26b437d499d8392 0x1da44ce811d0246 0x7340e787a70f0e 0x13f438d499d8392))) (q (q (w 0x210c4ec887c9343 0xe5c14682651612 0x222c1aa8a3f1846 0x14bc43249b39342) (w 0xf4408584b30a6e 0x1fdc42c89b30a62 0x1f8465e8125024e 0x1ec05780b100be)) (q (w 0x209c00589ad142e 0x47437d44b3933a 0x260c58449b38246 0x6661bc83770332) (w 0x2042259c4b31365 0x26cc04e81bf0302 0x12cc3c381cb0ed2 0x260e11188308967)))) (q (q (q (w 0x42406d8cb11431 0x20424dec13f0282 0xd2c58449cd82ee 0xae415f815d139f) (w 0x37406d81ab1126 0x27664208873137a 0x277e28a86150321 0xb8c18384cf0c59)) (q (w 0x5744ef886502f6 0xafc584834b03ea 0x1d403981991082 0x273a0bdc787032a) (w 0x5ec1c989cf86a2 0x940cc89d900e6 0x273437d802b0252 0x1e1c3b4882701ee))) (q (q (w 0x5ee4e7839a804b 0x2a643c3419980e6 0x3e432e82e2939b 0x13344e6862d060e) (w 0x7d45c6835b034a 0x1f84584810906ee 0x66415982bf01aa 0x21040398075139e)) (q (w 0xafc62a41998f0e 0x6841bc83771612 0x6663c38199137a 0x7d60d1889302b9) (w 0x2a5a171c45f109d 0x33c15f8b090212 0x1bd4658435b82f6 0x6641ad807306f2)))))) (q (q (q (q (q (w 0x7143b48787004a 0x209c25987a7038e 0x268442c4025933a 0x11a421f83c711c2) (w 0x134c0a5888b01c6 0x69c0d083550a62 0xae403983791962 0x2c220ccc84110e6)) (q (w 0x6644e781091396 0x6840208ca686b7 0x6644e7835b02a6 0xcfe19f8b0886b7) (w 0x12ce4e78109033a 0x10406a8aed1611 0x273c1ad84b302a6 0x7143b487870332))) (q (q (w 0x209c0de87a7038e 0x334a0ccc025133a 0xd6e4e781530082 0xd6c0cb8109067d) (w 0x224c071433f939e 0x1b3c19f435b82aa 0x12ce6338b08867f 0x7143b4833f0f0d)) (q (w 0x944ce8827038e 0x14dc38d433f8332 0x21f2316c15b09ee 0x1c744218a7b0b4a) (w 0x23fc44389d10532 0x18b41a089cf0fee 0x8c3f0884f197a 0x2d405b802f005a)))) (q (q (q (w 0x25a437d88650ed2 0x16c03d816b02e2 0x5f440843418382 0x1e1c0e587691302) (w 0xcfc3d381c10682 0x944ce88270332 0x66606b81aa804b 0x204219fc8bf1855)) (q (w 0x2bc56043418cb6 0x68c0a680e28b4b 0x68a37ac0750c5b 0x225a38dc06902da) (w 0x2cc0ef48978532 0x2b4423348e1986a 0x70e1af81c292d3 0xd7e00680071771))) (q (q (w 0x94400180b31749 0xd3c328499d849e 0xeb62de83ac8ca3 0x288a416c4b71059) (w 0x2140da49bd93a2 0x202c42187e2939b 0x165c10087f693b3 0x23ee47d880493bf)) (q (w 0x19c24f0c00312d1 0xa8c2ff49e38d0e 0x26f434388ce93cb 0x92461f48cf8ce2) (w 0x27ae37784e28493 0x19c24f6c4890c15 0x2b5458b49a39346 0xf409488f493eb))))) (q (q (q (q (w 0x27de29b856c91eb 0x19ba455c4151155 0x105434b425b84b6 0x17062e0860c8d2f) (w 0x122e03a848b01c5 0x2a7a4fcc1050345 0xd346404a0385f6 0x281e38b8670869b)) (q (w 0x1d062f489d10e81 0x86614382190509 0x19f2508c47d0add 0xba433e4a1981d2) (w 0x28c623785709447 0x1ba2388c2230e21 0x2a342324a358dc2 0x268e20a89a29473))) (q (q (w 0x1b5a520c20304f9 0x1dba528c4f909f6 0x8bc643476f946a 0x1a2252ec399072e) (w 0x237c3744a5f8a86 0x6f2533c3cf11bf 0x126426e4a73955a 0x11941ff8a6889bb)) (q (w 0x195c44343ff88c6 0x177650385dc94ff 0x281e409832d0ff5 0xb1e0f381e5058d) (w 0x1fdc3d380250abd 0x9e614b82788abf 0xd0c5328a2b0735 0x26540308b609457)))) (q (q (q (w 0x92c4ce4a878176 0x2a1c46a89c315e2 0x2ec19e8a250006 0x2afa46ac1f103da) (w 0x2ec00188c315ba 0x94409881c2933b 0x118c56785e313de 0x2b740ee82890c06)) (q (w 0x7764ce80bb1606 0x178c44e81c304a1 0x2ec2318acf176a 0x119c2968ba68387) (w 0x180c144889d131a 0x26740ee81c30902 0x227456741c38176 0x23540e1828b16c2))) (q (q (w 0x7c40f680bb0b7a 0x46431888588387 0x28520eec873021e 0xaec51d452d886e) (w 0x23560ee887c8bc7 0x103a1fdc12907f5 0x102c4cb45c78b8e 0x6824c6c15302ae)) (q (w 0x8ac3ec499782e6 0x31615580c48457 0x263a4cec46f0f71 0x92c1454a15852e) (w 0x1a7c3d34a258162 0x2a1e1a489509477 0x1bea544c5370d2d 0x20aa545c7b10cae)))))))))) (q (q (q (q (q (q (w 0x143c3ea482b896a 0x11cc22b4a8d912a 0xcf43148c189523 0x18a43cf8702952b) (w 0xe6a19ec33d05a6 0xeb441e479f8566 0x9141a98394907b 0x702122c2871782)) (q (w 0xd4e05d88f101ee 0x2ec44e1824d1275 0xe5605d8b030272 0x27f21c8c0030721) (w 0x81c5644a9789d2 0x296c3174207961e 0x7cc1a1820f14c6 0x18bc64f8a648c5f))) (q (q (w 0x2eea317c1f30686 0x2d5c53182810c52 0xab4153862f11c6 0xd0c4a886330b3e) (w 0xea4233428183e6 0x10dc2324343874e 0xa0411543a788ce 0x85c57c89dc8503)) (q (w 0x8ac15a859e842f 0x28ac0f9422b8502 0x14a457f41f38456 0xa0627e856c8457) (w 0x26121d4c5cb0c19 0x16341ae4437814e 0x16364a5893686bb 0x167e15f83510725)))) (q (q (q (w 0x2c545c881830e89 0x123e094848e8307 0x1692168c33b05a1 0xef424d45a5848e) (w 0x276c25a83ea8937 0xd7e0fb835e87d7 0x2a32317c5830e21 0xc2c64711875a)) (q (w 0x1161df80448b1b 0x15a471c033152d 0xf0424d40578c66 0x11624680448783) (w 0x1002246c2b50fb1 0x1a5c0414401825a 0xd441a580068107 0x26fc3888b208937))) (q (q (w 0x5c40de469791ce 0x1cb627e872c8e23 0x297249bc28f0c5d 0x184c276495195aa) (w 0xa9c39083988c27 0x261635487d88e43 0x6440c580550355 0xfc42c086a48317)) (q (w 0x160644785970b2a 0x1656002800b017d 0x211c3ad81c7114d 0x11c4344475b8f32) (w 0x1b92447c1c70f33 0x69c35144bb8976 0x1d663ac882893b7 0x163a4eeca070fc5))))) (q (q (q (q (w 0x1c6422a44cf899e 0x48426c47198bb2 0x152644f8548940f 0x692515c36b0ee5) (w 0x14dc423418b8316 0x31615880c4908f 0x2ba2470c8e10515 0x9344704a5b95aa)) (q (w 0x2f74107811f15ea 0x224c302424d95f6 0x125c26f4605899a 0x2976237880e91c3) (w 0x298e09180230381 0xea2532c31715fd 0x11b429f43a98562 0xa92546c56d0ae2))) (q (q (w 0x11b4237853f04b6 0x25dc1c3899a84b7 0xabc58c42a587ae 0x190c30e43878552) (w 0xdf453682db0af2 0xb6c257822d0af6 0x1b6c300437d94da 0x11522aec5ab0aba)) (q (w 0xbf40aa4579882a 0x2fac402464382b6 0x266e23989e48db7 0xeda4f2c2970bfd) (w 0x1ad4482846500be 0x2a6e32a807e952f 0x2cea54fc1cf0ed5 0x14e41b94aab800a)))) (q (q (q (w 0xdce2be87eb13aa 0x10be21784330bb1 0x11064738441137d 0x9561e3897704a9) (w 0x1766251850709e1 0x27824eac4fd0fd5 0x2ec1458ac7006a 0x25be4ca896e93c3)) (q (w 0x2ffc589811d155d 0x1162557c6371812 0x1c344bc4ab18dc2 0x116416087430bae) (w 0x2c6a160c3cf146a 0xfc42b545d78676 0x1b7c47b81af08ae 0x11b433886e90d12))) (q (q (w 0x28d6370857892f3 0x2f9211bc2370819 0x14dc4d0440d8692 0x5c45fc87229577) (w 0x2b060f98826957f 0x1802564c1f30ff5 0x24fc56449e393c6 0x214027493f83e6)) (q (w 0x150c31a4ac9852a 0x8aa2a1c8830f0e 0x196c214422b83e6 0x2b460e487a48c6b) (w 0x275a56fc20d0819 0x2b2461549d78872 0x275e21f89d695db 0x2f5c32584d5078d)))))) (q (q (q (q (q (w 0xe9c5438a3d02b2 0xd240948009042e 0x824109802d15be 0x9e2068027006a) (w 0x248a10bc02b12d5 0x241d288bb0a5a 0x61c01d80a707c2 0x4a41bf81f3127a)) (q (w 0x103619d8c5e86ff 0x42c0aa84cd0331 0x1cc13280dd1176 0xf6428944cd949e) (w 0x23d439880370216 0x103426680070412 0xdfc29486a3030e 0x2411580a70076))) (q (q (w 0xde094802703e6 0x1dc1378445034d 0x5fe001817e830f 0x8261ec803f081d) (w 0x8ae00180b30d19 0x9be21f84450c1d 0x107403588c300cd 0x26f2035c0a1132a)) (q (w 0x233c3f5437f852e 0x8d450d43d9852e 0x5ac39a44458b42 0x57c47744cd82da) (w 0xff43098a0a8a5b 0xf1c50787cd078e 0x110428487d50c8e 0xff62de83ad0b16)))) (q (q (q (w 0x162e5e68bc71325 0x295435686031471 0xe9c1e345a187be 0x183e15d8a3e8c07) (w 0x185c0f081311381 0x17ce29b85f28c27 0x184a346c077135d 0x16244c880b70162)) (q (w 0xb7453e82f68b13 0xf7c429860285bb 0xddc1bc801085ef 0x78405a89088c07) (w 0x1cc609b81c08c27 0x11a439ac5370d11 0x21f410a84588f9b 0x1ba416084150dc2))) (q (q (w 0x15fc44187e1109e 0x1fdc32d80af0162 0x856432807b03e6 0xb7c07c817d0379) (w 0x192c445417d83e6 0xdb4179839690a7 0x210c46a417d82fa 0x2140f987f70d3e)) (q (w 0x27cc0bd436d8532 0x941b688870bc6 0x178e118839a86db 0x54c0ab840b008e) (w 0x1ba451a88648817 0x221c441865d179e 0x102c4e789f30cb6 0x2f4042836d109e))))) (q (q (q (q (w 0x5f43d387e10ed2 0xb5407c800b000a 0x323c4e7408581ea 0x5f43bd84b282fb) (w 0x3e416a80f5010a 0xbcc5108396810b 0x2160f9808505be 0x273c1cb89cb1539)) (q (w 0x944e640f5991e 0x1f8419f80f50ed2 0xdc44a8836081eb 0x3e4468878681f3) (w 0x21407a815f10e6 0x2e4449981be810b 0x85207ac8eb1302 0x26cc09388590cba))) (q (q (w 0x48e0de81bf0246 0x220c20a853d0191 0x1bec4bd884f0cb6 0x5bc0c088651366) (w 0x3d43b48123030a 0x2143d3802511d6 0x2dc39840858fc2 0x21604288108247)) (q (w 0x5f63eb80eb0a41 0xb8431884010441 0x44408987f710b2 0x21cc0b187d7021e) (w 0xb1a0c2c865004a 0x5740708209020a 0xf1c2be804309ee 0x1d403484b90a66)))) (q (q (q (w 0x11e42d48bfb0dae 0x9743c389e50bfa 0x21c441f825306ce 0x22442fa884110e6) (w 0x274421a86710d0e 0x1f841bf8325052e 0x8260428827004a 0x294435284c11409)) (q (w 0x14dc453824307ea 0x78c10f833313ee 0x242c37488f70412 0x10d43e3891b0ce2) (w 0xdfc44882ed13a2 0x244045868110ca 0x24c40c2867f0d56 0x17d403d8097109e))) (w 0xa5c41f8c2b009e 0x2144138871004a 0x104c7d30fc2 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,3033037474736217297269997036726999104165650446),(18,1982497),(19,136903090692231),(27,113811735502881),(28,131955422773392),(34,596752388456989396940082192529),(39,71946493676246668789299004826024402958),(43,126456119214201),(53,936862535705043083),(56,72845898136035275971076235),(60,7121258451406152687760),(63,1094496220117393614),(65,2170445636063934524385666412019729),(66,16241926318),(67,14832845001),(97,927837191354318991),(98,8892357563211104788655),(100,3394556734618204373009),(101,932325396946477086),(115,1982557),(118,2435204432949642608646),(122,133053457621137),(124,8412584595155921903770),(128,1085487920612253835),(129,105563586428961),(131,136904768495797),(145,118211392823431),(153,13208337187767570735142),(179,163418362162067680691423887366),(180,222849155601896803509655912454),(189,133053860413612),(190,104575441037370805442527251),(191,8634008573885799587975),(193,1053962719999434858),(194,73148867505738973404454931),(195,61964385023750113577902234),(196,105563586011200),(197,544759510679549846363074363538),(198,614090803557945502307043065990),(204,66498631664601462463430801),(212,72846193301955953345216706),(217,1288047087694594070),(218,1288047087694594062),(219,1288047087694561294),(220,87421510361223),(225,75264524651106718908276895),(232,80273610948643),(235,11806461178465904492561),(236,29922832695026112912244742),(237,873790146729820294),(238,73148535414770310765076503),(239,873796743799586950),(240,124804368777350),(241,14905419600110310195234),(242,873791246241448070),(243,873793445264703622),(244,873797843311214726),(247,136905372475561),(249,1581239),(250,4624906907208693505893335041147016),(251,107214464712872),(254,2089335797133173826439968242941962),(257,1080966174814380079),(259,579424854020289055635369484460),(260,8929160976065159372831),(261,1040455771018895529),(264,1040428282691068039),(267,114363102060679),(268,8486322025807343861928),(272,1117024664419754118),(274,297137347494716231541116469282),(276,1053944579802652841),(277,8486434621845811880075),(278,8966158069548157690003),(283,128102769434758),(288,19948973322278186973741062),(290,616563055457122893113695993998),(292,1058442131310518414),(294,581901641568037320048244023430),(295,1053944579064430763),(296,1053944578930204810),(298,616566985757421332853243265200),(299,1585329197416046624),(301,4549869300210659228695084278820079158966943760),(311,1085495068377850032),(314,3288653839),(316,11142342363015744405542),(320,1585333595462623264),(321,70729023469513376347185294),(329,62481180615026832144998639187232489519),(334,1753174),(335,11806208971389213605905),(338,596756015640326154993389813899),(352,32342566095827116572925966),(356,8855306451275415355536),(358,168228769128466),(359,932352336927637648),(360,12282405011),(363,69521130730622216217723014),(364,9150548929847785488473),(366,544749839051600474697813344396),(369,1089985472590561358),(375,2434178864563237361124119297794082),(378,7121280980949899911313),(379,571993285735001815661434486886),(383,544997684231667760),(393,1117024663345430617),(395,12953444521),(397,8966158076143683952815),(398,7637740263871517638790),(410,11437526317883373985814),(412,8412548564159477121163),(414,9187573047676252905653),(415,287),(416,1982699),(417,13893132430),(422,1121529913448865973),(425,113811198828691),(427,136904701575337),(429,4624936617769341175586257139499144),(430,130304208887976),(431,8412526041763293757582),(439,16241877082),(441,8043708243432174190624),(442,1085463728873414795),(446,8966171580347039801491),(447,508942495779250208),(450,70728027169676516144496746),(451,6641625099887354978334),(456,1035945575932190859),(458,8670902060383414247575),(462,80273610948675),(463,247614002861602096447494873094),(466,1026938926232289415),(467,113813212414094),(468,1121528812326477993),(470,136905372786883),(474,8966158051954092548265),(475,69823436044572409723961478),(476,70728027219216661935603818),(477,136903694753961),(480,14430052487),(482,1085468127255666827),(485,16617114724944771795730637837180223498),(488,990879339733221515),(489,1080983771161509969),(490,12027664488512367419398),(492,4464621016580431929376),(499,73450914556265487358607560),(500,68915892971990466314748043),(501,8486466158589753491595),(509,100615448510550),(510,9187573055923462791344),(511,8412710712440176369806),(516,810742502202245148),(517,7121271957256628469894),(518,824258248148435080),(521,2028466291749516073564784185065478),(523,828759649557856404),(525,1058460275534569670),(529,1058466322915647630),(531,8671005660219421368459),(532,1053962173263995018),(533,1053962173398212746),(535,1630361895557537869),(538,1855545174051389472),(539,1085481323139833991),(544,1121528813870227632),(546,9150666051479267647654),(553,12322906976431257542726),(554,1504246261309063182),(555,1504246261309030414),(556,1504245711217672206),(558,105565599809569),(577,579421832554398342737652990090),(578,1085496166949920910),(581,8892253978219175354504),(582,132504104607790),(583,100615448510494),(584,972888030498160785),(585,12765628834750780792858),(586,8855432564711244300430),(588,2028466291749516060052333485178886),(589,1026926830329102471),(590,1522263958689046546),(591,103375627981416972908396614),(592,8080646800016091431062),(594,8966135550450710536373),(600,981902380739747986),(602,13960339651),(603,14497276099),(605,30226429398166052455120914),(611,1085494517279613073),(614,9150301219222755262584),(615,136355885293748),(620,828748653166485640),(622,465522895143708307142464802077541291606022),(623,1540279456911474710),(624,1540279456911376406),(625,1540278906820018198),(631,8412683686993852940435),(644,9187505488733838868674),(648,136904701452471),(653,1558296054712647754),(654,7158160946752088260742),(655,1558296054712582170),(656,1558295504352788506),(658,128657693171867),(660,113811735699591),(662,14429708315),(663,8117553796212875042955),(671,1837523629790265410),(673,14020615495782413246529),(674,8412710713539151020189),(676,68916704736826545214218376),(678,1585329197147226129),(679,932353984919879819),(680,7785373756),(681,12322888959833657434129),(682,1585333595462557769),(683,35738154893343),(684,981890282352754721),(685,10551947455322220896270),(686,299615645461887276137289482254),(687,10552627581337849225230),(688,355810211233259542),(693,193520221225040),(694,193520221224992),(695,193520221159456),(696,193519952724000),(698,23757373539),(699,23757406307),(700,12322906976431257542670),(701,15705358563),(702,6174736416),(703,16242262243),(704,7261399775152598243166285933936678),(707,69823399006950929938399366),(708,601708682934576767230818246815),(709,75264524642111064458494120),(710,7674777888649368551563),(711,136355885252788),(714,927828394523099279),(716,1040445877024710791),(719,106115489931409),(720,72846304045475188767637681),(722,1085463729074856075),(726,1657386792527913033),(732,13282160193960348811304),(733,1072111387911702669827462397966),(735,927847086824210465),(736,1085494517749383337),(737,103916131229862),(738,1121523315305357481),(739,69823436013043914066174088),(742,118208171483271),(743,1080992019110232232),(744,1117020816129196200),(745,1117024664621220008),(747,7084382990852389404736),(748,133605092925590),(750,58830449360938),(752,7084337941660231131169),(753,106115221495945),(754,118209245339793),(757,202317723664461),(758,1094493471136538771),(760,131957302050988),(761,114861530536284879497945168),(769,8412584596254762442899),(770,72846340947973834647601346),(771,132506721984685),(775,136905372475565),(777,579424551788798115483334361226),(778,869297544768921628),(781,13892837511),(786,1675405039931916340),(789,5030631862747612108302154076405898),(790,544759209185919669107931881612),(791,277330306866150144393750085666),(794,981896882577432714),(795,96217938968721),(800,8486322008206566809616),(801,118759403733128),(802,118210050646163),(803,1121530463808970968),(806,1121530463204868279),(808,1121530463204868277),(815,75264524655623515695136942),(821,869296994879168658),(824,424),(825,14351864145614343323654),(826,8486466158039661658246),(827,14499438098204019736582),(828,14647012050793696149510),(829,14315123789751604543522),(830,30225064181457168097361938),(831,122406174417886809864421391),(832,15089733908562725388294),(833,15089887040847405711394),(834,3449143),(835,3481969),(836,6174670880),(837,3547439),(838,8117490736470296862868),(839,8892357580805304238225),(842,3514641),(843,75264598474126657527873681),(844,3383583),(846,3514655),(847,17594266599438),(848,2271877479334687806636249575604240),(849,105563720744993),(851,70730204160229230425260170),(852,96217939001483),(854,1040455773166624934),(855,1085469776858718353),(856,299611715936460192578043183122),(858,972895730972352647),(859,72846414644858892733243558),(860,11326598117525976858630),(861,118761685377159),(862,3547447),(863,8855473083357954695207),(864,3350841),(865,80273610948709),(867,69823804979453883109982342),(868,2892097),(869,3547457),(870,30790016974870),(871,106114483200145),(872,3318099),(873,14942313105852063088706),(874,711649014735487006),(875,15052993570294320398402),(877,981886983817388059),(879,3481935),(880,3514703),(882,30226318708694410943070226),(884,428),(886,3449175),(887,3514711),(889,75264524556531677361733805),(890,544759209186050283942687490193),(891,3416411),(892,3514715),(893,133050705985670),(895,106696891032379381192032336),(897,1121529912375042229),(898,3023201),(899,11437373169657520209951),(902,3449191),(903,113811735699601),(904,120407194837142),(906,3416427),(907,3481963),(908,32644945174223510810738702),(909,8117283551094550700171),(911,73148535468849800378728590),(912,106114617548942),(913,120407194837134),(916,1053947876390813729),(918,4464634533977860276256),(919,8486326530506415587462),(921,113810125045806),(922,6107562016),(924,7785513052),(925,828744804741554311),(926,62128581705807),(927,3383631),(928,63779258589244),(929,420),(930,1053922586415644778),(931,396364600662482975),(932,10551929453568162258970),(933,7121217923956435329055),(935,136355079839911),(936,864786795631353905),(940,1116998271308333089),(941,8043708244531685752910),(942,869297544769175709),(944,869296994207989917),(950,1053947876525031457),(951,3948067152569081397327),(954,981890282486972449),(955,927847086958428193),(956,819741997962543137),(958,50583642456090),(959,113810125070475),(960,1035933478015516705),(962,6789158506335818612870),(964,73449401707052269091135626),(965,927847086018904097),(966,981890281547448353),(970,1053921484755968033),(972,50582836740113),(975,106115221545105),(981,1396207697464320022),(982,106115557171254),(984,102264380407942),(985,124523824041323385426673696),(986,864771402066083904),(987,66528238829624),(988,62129588273200),(989,8486488679886492393677),(990,927821796849270862),(991,14315123807345938333762),(993,981864992377716826),(994,10670530575),(995,416),(996,8634058125577939419334),(998,14026498080),(1000,15089887047995372142626),(1002,9187573055923462799573),(1003,17594266632214),(1004,1425454),(1006,7084261373319203307553),(1007,8043618171440365453455),(1012,8486430115490425069607),(1013,5906235424),(1022,62129588469840),(1034,544971292731113504),(1035,1116999922856960055),(1045,13960241230),(1046,14497112150),(1048,26391433527334),(1049,35738154827808),(1050,981886983818403975),(1051,1094495120403849351),(1052,936859233143603340),(1054,136904701403248),(1057,463901001410535438),(1058,113812742332555),(1059,119860592615502),(1060,616566985167044446154762027153),(1062,8855364976073895190575),(1065,1099011364482383992),(1066,10671595667),(1067,74962366951659658565591218),(1070,981883686357368922),(1076,292764765259038737),(1078,1053941280395296874),(1079,1080962878159519856),(1083,1116991675178483832),(1084,355801964828868625),(1085,4464621008333423632416),(1094,1504246261309063238),(1095,50582836731921),(1096,508942496047685664),(1097,1026942225639678146),(1098,9187564032778806075537),(1099,11142342353119804121105),(1100,544997684231733304),(1101,3449209),(1102,128106460790951),(1103,1026940026482163906),(1104,13872496542763753201752),(1105,118761685926023),(1106,63779258589276),(1107,50033148035103),(1108,544997684231733327),(1109,12322906976431189925902),(1110,1080950781651853342),(1111,86445058939785592957034518),(1112,932356186828841099),(1113,193519952330781),(1114,8412692695292820635790),(1115,932341341543014539),(1116,66527433523256),(1117,8412670175645416308881),(1118,68916594069877852527411339),(1119,3547423),(1120,11142297321521979711530),(1121,114363102224523),(1122,62128313196576),(1123,4464621020978478514208),(1124,36272091504896278249619508),(1125,69822624248208381566926986),(1126,972895730905047175),(1129,7637848342013284106256),(1131,11437526296992653131814),(1132,96768432914478),(1133,936862535705477259),(1134,136355885252793),(1135,48384350666774),(1136,1540347076943732758),(1137,126458401448087),(1138,109413756493959),(1139,1121528814205984944),(1140,136904768676024),(1142,14429708430),(1143,14429708442),(1144,113811198828698),(1145,8597218666330316988586),(1146,100616656552071),(1147,3514721),(1148,132504104665257),(1149,86446239720617418101612566),(1150,837756952402681990),(1151,132504104575133),(1152,869296995013394588),(1153,1982554),(1154,1040449725382910154),(1155,118208171581587),(1156,8633913992245169733770),(1157,3481903),(1158,118207567044679),(1159,819735405792378934),(1160,69823436044572409724002442),(1161,87421711728779),(1162,87421241925678),(1163,106114617548957),(1164,1040432131183337622),(1165,3416445),(1166,136905573982392),(1167,113810125045899),(1168,2170465435547780508135207559380998),(1170,8523413693231168536719),(1171,788217356300238987),(1172,14430003350),(1173,932341340804694166),(1174,16242131037),(1175,120410952949907),(1176,1982683),(1178,1044962120432017583),(1179,2271889873847502041422045460684834),(1180,1035945575462789254),(1181,1040432130981970062),(1182,100615985438855),(1183,1499200),(1184,15503745190),(1185,13208413754460270542886),(1186,968374535870103697),(1187,8080597228530393317516),(1188,842269899086766219),(1189,936862535235281035),(1190,14430150803),(1191,1585317101915709472),(1192,1026926830530420893),(1193,9187564043223428407462),(1194,117570471175457090184601610),(1195,1121528813870252205),(1196,8892384587557446713513),(1197,65289669010057027776749704),(1198,102815008792726),(1199,113812742193233),(1200,130307833036972),(1201,8928940290337905131654),(1202,133057013751825),(1203,6107627552),(1204,8634058125027579117706),(1206,190221619118106),(1207,936862532618076299),(1208,8892199940523017183388),(1209,8634058129426230091926),(1210,107214665932886),(1211,8892357580805304344770),(1212,414374601326583835),(1213,113810125013127),(1214,96718529974000387191210001),(1215,13577348635934461386769),(1217,472903802216063014),(1218,87421510311982),(1219,932341339932188702),(1220,1711429987989159996),(1221,14698414144),(1222,68916926097755431540801684),(1223,1657386792460615728),(1225,1121528813870399654),(1226,114363102093451),(1227,6936818031166705787020),(1228,936862535503962271),(1229,13577312604387052888081),(1230,62129588265008),(1231,1026942225236975816),(1232,66526628208720),(1233,486447589735653418),(1234,7933036814229268979851),(1235,12953493680),(1236,7121222421509420777611),(1237,869293696008462448),(1238,87421711687819),(1240,1094495120471548054),(1241,133051578507402),(1242,481935743771099215),(1243,6107578442),(1244,127007620407462),(1245,1441187618644819997),(1246,35737886392352),(1247,1121528813870252208),(1249,8671005660219421614219),(1250,936862535235395729),(1251,716158662482206859),(1252,1585333594590093344),(1253,106115221495953),(1256,413),(1257,106115422945437),(1258,66526292607008),(1259,121509928083591),(1260,8486340043495864393742),(1261,66498004475292510776819745),(1262,1116998273187889209),(1263,108207789899353300258045999),(1264,579425459663898571157869510815),(1265,62129386946608),(1267,136905573966008),(1268,1040450275608510671),(1269,1932092074401251350),(1270,1085497266461343889),(1271,1049465171377447046),(1272,1585329197348552721),(1273,132504104689837),(1274,477901681577580705850852589714),(1275,193520154116128),(1276,990878240020258956),(1277,118211594018951),(1278,1035947225669755014),(1279,87421510402063),(1280,1049457472782540950),(1281,136904768463029),(1283,968375085491708040),(1284,74055635657431192826331271),(1286,132504104698001),(1288,1585329197415661585),(1289,68915893012521213693763723),(1290,13577312603837364183087),(1291,87421711663243),(1292,30225064181457168097361943),(1294,136355885252797),(1295,1040450275608019079),(1297,30225396222850494869291026),(1298,7637794315864481456267),(1299,1085496168560664777),(1300,118761684885527),(1301,102265050898493),(1302,132504104665233),(1303,1040450275608092807),(1304,1585329197147611168),(1305,8560329705972183711912),(1307,136905572950073),(1309,1089957973389918222),(1310,1121521666105114818),(1311,16711688368),(1312,91282754655808581957632014),(1313,136904768684225),(1314,842273746773524627),(1315,1612416766616059942),(1316,132502963167313),(1317,10671538203),(1318,136905573990583),(1320,15052993573043837698114),(1321,113810125045905),(1322,1044962122311327951),(1323,1121523865061097589),(1324,69521204585161304848138388),(1325,869294244489199649),(1326,131953878245455),(1327,5368971293),(1328,927828394320977935),(1329,10671431815),(1330,788222854126764065),(1331,463919145969901590),(1332,1026942225639629000),(1333,7707612787641750145155759992275010),(1334,1094493471136735379),(1335,1085496168627699915),(1336,616566985978854322080776290498),(1337,6715331001492758904886),(1338,136354006221005),(1339,8523269561548874702986),(1340,1117020815256895700),(1341,13577312602188029493265),(1343,16107659376),(1344,113812742193227),(1345,133606837706953),(1346,7379494858986439647366),(1348,481935193209561105),(1349,9799024774),(1350,123323420558928413895180320),(1351,1067467474789310662),(1352,12322933991431280402446),(1353,716158662482223246),(1354,9187573055923462529205),(1355,69823436044572960352682178),(1356,65894279435247594815783057),(1357,133605495595214),(1358,1089977225380847784),(1359,1116971880478679073),(1360,12282224782),(1361,113810125013137),(1362,299616854756740847033538379810),(1363,1657452763560935472),(1364,116009685147786),(1365,8966153565948462940307),(1366,6715331001493094449206),(1367,1085474174569537681),(1368,1932087675817869326),(1369,1441218405574549536),(1370,122407096840658888262115334),(1371,122105197422654854925770786),(1372,819754099772031030),(1373,66526561099856),(1374,1085463728873414798),(1375,120407194837127),(1376,16241844288),(1377,932356186829086859),(1378,981904030141407378),(1379,8486322025257252274310),(1380,8782530966338704681682979587874833),(1381,1085463728604979342),(1382,1085496716772638891),(1383,936862535235526815),(1384,1080950779504238625),(1385,12953452713),(1386,12953493661),(1387,106115221594269),(1388,7121294492848293650486),(1389,990895282651816076),(1390,1049465169229701254),(1392,7121294495598012334134),(1393,1085497266528559277),(1394,106115288629302),(1395,1441255788969852960),(1396,86871888756769),(1397,968388282986668167),(1398,247607957531388113819781029905),(1401,1067467474789310606),(1402,873796744135131270),(1403,8633913992245169840270),(1405,1040432681274695830),(1406,133055537414176),(1407,105563720646689),(1408,7158124910807975280774),(1409,113812541137055),(1411,1089968428347293712),(1412,133052987965608),(1415,8412526042313250930856),(1416,102266662387880),(1417,11745353863),(1420,810742502202261534),(1421,864790096045736000),(1427,8523413693231168536710),(1428,100616455315603),(1429,1094503917571063974),(1430,119857371389982),(1431,995415378779332754),(1432,972888030498160775),(1433,131955220938833),(1434,102265051127899),(1435,1040450275608486038),(1436,69520060742900351029821599),(1439,7932924197847889428614),(1440,968374537145409671),(1442,968383331963191431),(1443,14631010397),(1444,106115422945461),(1445,91819892392071),(1447,1040455770549117063),(1448,96768768532615),(1449,1582191371073917348503010435743750),(1450,8043591158639566192672),(1452,1040432681274704047),(1453,8966158051953891205255),(1454,851277098341736614),(1455,8633945525139277062250),(1458,6752183951195412414550),(1460,96768768655499),(1462,15771877406),(1464,7121294485151041167390),(1467,8634058125027780444298),(1469,842269899086880907),(1470,136902151200925),(1471,896308694488260742),(1473,87421308977206),(1475,8892199938323725557814),(1476,1080977172481056822),(1477,7121262966551994310710),(1479,4929100957977402469016370397888576),(1480,10671497351),(1481,96768767614991),(1486,133603548414016),(1487,100615985537171),(1488,601696894284332867983982583872),(1489,4746653365566915461945481910894726),(1492,101167351980179),(1493,12282224794),(1495,58639691477383589835980938),(1498,936862533691826311),(1501,8412584591307564245134),(1502,1855545176064917552),(1503,74961997935707891241967775),(1505,1523802),(1507,124806650757288),(1510,1026919682631073959),(1512,8855148803289835233310),(1518,1040432681274720431),(1520,1121521114201645228),(1521,1026919682631098536),(1526,8412692695292820635663),(1527,1035926881885814886),(1528,1085495067438088337),(1530,11437373169657520111647),(1534,106115489980561),(1536,106115489964177),(1537,1824012830908153922),(1538,114363102445583),(1539,1040445877024596103),(1540,96217939001489),(1543,932341891634380939),(1547,1522265608090705938),(1548,1121530463808970936),(1549,35738154893344),(1551,1121529912375124149),(1553,136902151151773),(1555,981890277789138976),(1557,432),(1561,8006823759735298310284),(1563,136354072559709),(1566,1121528812259319953),(1569,824254950418817166),(1571,136905573990581),(1572,7158165463545855164550),(1573,1558304301049831450),(1574,119856431865872),(1575,206716307021912),(1577,1121528813870317752),(1579,247616118039010515035940519970),(1580,981886983952621703),(1582,990909026547220620),(1584,8080601732130087682126),(1585,133605092679861),(1588,85771571175457),(1590,136905506881717),(1591,13872496536164938293303),(1592,121510330286216),(1595,1121513417552928918),(1596,810742502202146832),(1597,70728027219221609805037674),(1598,128657491050589),(1599,1396198901371297830),(1603,1026919682966642856),(1604,102265050636319),(1605,927828394321231905),(1606,1855545176065015868),(1607,106115422855313),(1608,837748698682482703),(1613,136902151053457),(1621,16241877098),(1624,869295894763380881),(1629,8412584596254762442891),(1630,133054732566609),(1634,119859250954333),(1635,1085496168560468137),(1639,869298644414955677),(1640,106115221528733),(1642,117660227412057),(1643,136353804664921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404124,get4 s2404124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fac25c83f90f7d 0x82423488bb13c6 0x213c49881850ce6 0x1ec04b808b0122) (w 0x27446158435009e 0x20fc3e985f5052e 0x1f84420887310e2 0x6160428827004a)) (q (w 0x1ba437c816302f9 0x13f426a885282fb 0x2bac1e3885914b2 0x106438f86fb086e) (w 0x3940be88650202 0x1044232884110e6 0x614443848908c6 0x209c01289bd064a))) (q (q (w 0x240a104c4f7010a 0x21c441f87bf0a6a 0xda40fe8580842b 0x13ec4458c5310fa) (w 0x8541d7850107f2 0x13dc25f82090ce6 0x1ba447b856f0fd6 0x61444387430e1a)) (q (w 0x26f441982ed064a 0x20fc02780910116 0x21c43e980251856 0x8563f08085104e) (w 0xf8419680570fed 0x209c42c850307be 0x189439c421f810a 0xecc219821f0502)))) (q (q (q (w 0x941fa856308fe 0x87e22586e911ee 0x15b43778537093d 0x90e01286e911ee) (w 0x7f42bb825d0bb5 0x21f42cb859304ee 0xfdc121885907be 0x15b4218847f0762)) (q (w 0x1b8c37886e7043e 0x19cc000870b0e4a 0x1ba447b80c70cfe 0x19c438b87430e1a) (w 0xf2423184110896 0x614443848908ca 0x22c4de883305da 0x30ac41f804f0122))) (q (q (w 0x209c43887d3004a 0x7f610a87e1010a 0x2bac42c811309c1 0x82443281010df6) (w 0x940fe80e502fa 0x118c20886e90dde 0x221c24484650792 0x39c2b64113830a)) (q (w 0x940fec6e911ee 0x1bec4a683c68413 0x210443983e107ae 0x16a401389de842b) (w 0x29bc242887d1272 0x216427e888b137e 0x4042118419042a 0x11941e484630fc2))))) (q (q (q (q (w 0x1a431a41018912 0x5843c380df00ea 0x219429b851f1022 0x44c14682090202) (w 0x1ba437c84630822 0x221c24487430e1a 0xd8c60d4101830a 0x33419289970227)) (q (w 0x1e1c082815502ae 0x1ba434e855b1022 0x43c05080a70df6 0x94080807b0d3e) (w 0x8264818085104e 0x85601284f71165 0x3342ab832509b1 0x4140d281a306c6))) (q (q (w 0x15b429882150f0e 0x43c0af820909ee 0x28434f81b50df6 0x94080807b014e) (w 0x1ba447b869d104e 0x42c53c4101810a 0x2c2447a83450472 0xb4071840d00e6)) (q (w 0x53437d80e10076 0x12e41e3414d820a 0x54c55b80430da6 0xd8c2ab83250662) (w 0x18b4034814d034a 0x28f442c888b0abe 0x210443986f5113e 0xa342b0810f035a)))) (q (q (q (w 0x1f4c615883f009e 0x25c0da815f10e2 0x11ac234869d0fc2 0x40442787eb08da) (w 0x1ba447b856d0a62 0x5360428827004a 0x55c0d283250225 0x1cc0228b088227)) (q (w 0x38407183c7005e 0x2104439803b0916 0x2c242f78448808b 0x17c0218041078e) (w 0x1bec03480df01c6 0x4140858109008a 0x11a4298814d0226 0x210443987eb0ada))) (q (q (w 0x43c47b8185110e 0x20fc027828d0ac2 0x57c43887d31856 0x4044278097036a) (w 0x1a7441380250fc2 0x1c20a6c0850dd2 0xf1c5848187033e 0x17402f80430082)) (q (w 0x1bec03480df01c6 0x42c084868f008a 0x1164208873020a 0x1f4454c84b90dad) (w 0x1a244bc836308d6 0xc9429885451836 0x11424881570226 0x2104439814d09ee)))))) (q (q (q (q (q (w 0x15840878185110e 0x20fc0278291051a 0x57c43887d31856 0x4044278097036a) (w 0x1a7441380250fc2 0x240a022c0850dd2 0x6d4022878702c2 0x1a74080884f012e)) (q (w 0x11601287e10dd2 0x21c441f87d315d9 0x21441380250fc2 0x258a022c0450ed2) (w 0x1e9c5c889ad1366 0x20c4274071808a 0x21944d985370162 0x19740de81bf0ed2))) (q (q (w 0x1e1c441816f00e2 0x1f4c1b583411022 0x2144138025107e 0x9441980450f4e) (w 0x2042038c085104e 0x1c414a876901ea 0x1e9c04288270fc2 0x5b43544045808a)) (q (w 0x70c2cd85d080e3 0x16942428a6f1612 0x1144cc8acf015e 0x2c1c4d685428107) (w 0x20c443847d0ed2 0x2744344873708d2 0x196c32e88650a6e 0x92c6078a25116e)))) (q (q (q (w 0x20e01289b3008a 0x1145bd828d0f71 0x213c4d9888708de 0x24b434440858106) (w 0x2141ba8cbd0cba 0x26cc12580251106 0x20e32d8083008a 0x216012815f0fad)) (q (w 0x29544438469154d 0x4f411585a1134a 0x274438e828d0afe 0x2c022824b181e) (w 0x25e32d80830006 0xc644138ae706c1 0x2744362809703e6 0x303c059828d0516))) (q (q (w 0x214022824b004a 0x21608780830f4e 0x11bc2ff86670719 0x221c1468b0704ae) (w 0x1c7403d8abd1292 0x1a7c3b486c50dfa 0x214427887913a2 0x20c3d3810f004a)) (q (w 0x209a042c0450496 0xd841b18a9d071a 0xa34113803115ea 0x57c03d82870516) (w 0x27443eb869f0d8a 0xc608780451082 0x10a421c843d0345 0x11a434f807b08c6))))) (q (q (q (q (w 0x21940b08787114e 0x12ea04bc0250fae 0x24c4a789b50932 0x14dc1fa8097109e) (w 0x1f4c43288a712ce 0x274437e888310e2 0x943eb869f0092 0x3c407b80e50cba)) (q (w 0x1e9c08780850df6 0xadc44340978106 0x2ed44278cbd04ae 0x94022868908d2) (w 0x114a06fc9d10dfa 0x1efc2ba846d079a 0x213c339870b0bba 0x14d455a85330a32))) (q (q (w 0x1f4c432896902c6 0x1b844418871107e 0x37c024865d0dd2 0xac5a887d70d3e) (w 0x11404b80170066 0x214018823b021e 0x196c01280830f4e 0x1ec05d8a3a802f)) (q (w 0x6dc3d34031808a 0x1ae2041c10f1366 0x213c17482cd011a 0x1ec13a81dd0616) (w 0x1f5c0da81170222 0x1af445f883f0fa6 0x5941b740859856 0x323204bc83f01da)))) (q (q (q (w 0xad44b240df93a2 0x3c60228827160e 0x25a207ac2f31231 0x2dda080c46700ca) (w 0x19649c867500ca 0xf3c26d8031109d 0x39c3444113804a 0xd402b40e7804a)) (q (w 0xd62798afb0642 0x8dc42c83e11411 0xcac3e8815914a2 0xbe4182831f0fee) (w 0x192c327865d08ee 0xac43b48cbd1612 0x20fc3e982b70556 0x20cc073804510e2))) (q (q (w 0x204400b89bd064a 0x32aa0a6c4f7004a 0x221c21a8a6b0bd2 0x204439b8871107e) (w 0x158c1fa802513a2 0x179c39c415981ce 0x534325860b0c3e 0x944de832508d2)) (q (w 0x564073856309ee 0xd43fb414d8c66 0x222c27e881510b2 0xc9402284f7029a) (w 0x944088017137a 0xd44b3836e806b 0xb8a01ac0251022 0x104423483c9089a))))))) (q (q (q (q (q (q (w 0x300c535857c829b 0xa6c23d847703c6 0xd7405682e50ed2 0x7e410e82850512) (w 0x94438883f0fa6 0xea431989d10e6e 0xa34022860b0bce 0x5660738469006a)) (q (w 0x11dc1cf811303f9 0x95401087690972 0x119421d8031015a 0x165c1e483ef08be) (w 0x21cc438844b02b2 0x1d0c38680251082 0x16a44df887d0c16 0x39c23480450c1a))) (q (q (w 0x2bf2010c035051a 0x13cc27a84f7095a 0x1bec3d3869f021e 0x11404f80a50152) (w 0x176c4414031804a 0xc4143823b159a 0x5341e7845110b2 0x21f433887170792)) (q (w 0x11430585e7137e 0x213c2348035051a 0xc60738021197a 0x1a0412c86b304b5) (w 0x14400f81d90ce6 0x1e9c07281b50d3e 0x29405482e50df6 0x2da4144845906ba)))) (q (q (q (w 0x7e410e8275050a 0x11c401885970b26 0x16a4010884f197a 0x26fc305860d10fa) (w 0x21c441f87d30752 0x1d0c386802504e2 0x19c436f89d10e6e 0x39c23486e90d3a)) (q (w 0x7e0228035051a 0x220c4dd841502d1 0x1f4c1a0832d022e 0x860288025107e) (w 0x15c408820f1489 0x1a7c04180210fee 0x1e9c22c80e5036a 0x294054884f0df6))) (q (q (w 0x9402280ad013e 0x19c436f89d10d8a 0x7c44586e90d3a 0x13fc2be402180f6) (w 0x11dc0f18c030da6 0x2acc0eb829b08f6 0x15a018c9d10d8a 0x21f2028c20d041e)) (q (w 0x45c2cb8097010a 0x257435087a70446 0x1e1c4088259021e 0x235c4dd838b061e) (w 0x7e402887f7065a 0x1a1413880210512 0x17d414687430e1a 0x27443628ab3008a))))) (q (q (q (q (w 0x7c44580310ed2 0x21c401280e7006a 0x902010c7d3107e 0x25c2ed81b50096) (w 0xc3c08b81110cc6 0x8743d3863b11ae 0x5c350895d0446 0xe2c3c3881104b2)) (q (w 0xd0419688831376 0x9c4438883f0fa6 0x1d0c342889b008a 0x1ba434e86710e2e) (w 0x274436280251566 0x47c5228810802f 0x2da414480a50df6 0x53400b87f700a2))) (q (q (w 0x222c01887690042 0x20fc3e985f5003e 0x39c012804510e2 0x220a00bc035051a) (w 0x104411d85db0682 0x1da40568463050e 0x11bc23e85f7109e 0xd41468017110e)) (q (w 0x11a43388717008a 0x269c1ae401781ce 0xea44df860b11e6 0x7cc022801f8c1a) (w 0x326c12288108043 0x221c237884f015a 0x11443987690042 0x209c07380f108d2)))) (q (q (q (w 0x7c4434021802e 0x11a4022802108fa 0x209c0f980e701e2 0x9b4584401f802e) (w 0x182c65e89a7141a 0x209c427846f110e 0x39c234801701e2 0x8411a8a2c8043)) (q (w 0x32f423788870c1a 0x209c0788469109e 0x18da010c0e7002e 0x1d1c46f87a7021e) (w 0x21f41ef885909fa 0x1d3c30688871286 0xa2423281f90792 0x1d0c3868045015a))) (q (q (w 0x7cc3fb80f108d2 0x7c4458017104e 0x1192012c02101ce 0x227a018c289113a) (w 0x2b7422f83b70876 0x98c0bd4035913a 0x21044398035050a 0xc405c80b30c16)) (q (w 0x216402281f30c1a 0x2efc018807b0abe 0x1da423e88870c1a 0x7cc00f8021004a) (w 0x11a400b882701e2 0x114374869d01ce 0x7e018860c802f 0x2e3a010c653002d)))))) (q (q (q (q (q (w 0x2d641428b4f046a 0x2462012c20f03e6 0xc63da82db023e 0x1f6c56080b90166) (w 0xaac19c403583e6 0x207c05f804596d2 0x2e82028c1f30056 0x1864012408383e6)) (q (w 0x14448c82f3018a 0x20c01a881f046a 0x7cc3ed820f1582 0x2fc1e28044804b) (w 0x207c0128935005e 0x1f6c1078ac10106 0x312012c1f3006a 0x1165ee8b5905a6))) (q (q (w 0x2b043ed881f004a 0x2d6c3da402583e6 0x2b043ed820f16d2 0x15e45ce405183e6) (w 0x16a453d871d0e7e 0x2163ab882508e6 0xf24548873f1779 0x208c1468085126a)) (q (w 0x11cc3ed8ac10042 0xd440c8025104a 0x165402881f30eae 0x1f6c1078ac10106) (w 0xc6a012c1f3006a 0x2b04165820b045e 0x94144893b04be 0xd60f987db041e)))) (q (q (q (w 0x2c6c40f833b0089 0x24ec12f80350562 0x2b0410780250512 0x2422012c1f30fb6) (w 0x175a01ac07b0cae 0x2e3a028c1f3045e 0x97c0288bdd076a 0x2b0401a80030512)) (q (w 0x9403d893b041e 0x960f980210fb6 0x2c6c169805117b9 0x7cc3ed82a9055e) (w 0x2b0201ac0251582 0x8441078b690062 0x7cc3ed8025006a 0xc632b8016804b))) (q (q (w 0xa9201ac655002d 0x17b400b4051877e 0x1fe03f80168107 0x2fc2042c4a3002d) (w 0x2cac00b4097856e 0x15a4209888c813f 0xf3c53384e309f6 0x29637486ef0dc2)) (q (w 0x2e629985350f7d 0x2fe23380210851 0x3163d481c70ed5 0x16f432f834d0afd) (w 0x18a400b40e583e6 0x3c61f3801681cf 0x5a089c627002d 0x2aac00b414d983e))))) (q (q (q (q (w 0x2d64169838682b3 0x1d2c58c416197ba 0x5be1598a3e82d3 0x2034400899d101d) (w 0x616255801682f7 0x5a0e1c2d3002d 0x185c00b41d98c3a 0x7f630c801683bb)) (q (w 0x5a104c611002d 0x12a400b420b894e 0x85625780168423 0x5a10fc2db002d) (w 0x29b400b42278faa 0x8d638180168457 0x5a11cca83002d 0x1e2400b424198c6))) (q (q (w 0x91642b80168487 0x5a125c4a5002d 0x1a5c00b4255952a 0x9d619e801684b7) (w 0x5a116c22d002d 0xdf400b42779536 0xa6e2c48016850b 0x5a152c9b1002d)) (q (w 0xff400b42c78bb2 0xb3641b80168597 0x5a022c045002d 0x58400b42d398da) (w 0x5861078b28802f 0x243a16dc1eb12b1 0xaa400642df967e 0x1e643ab42af855e)))) (q (q (q (w 0x5b449342e18a6e 0xb9627e886685c7 0x203440089a31009 0x8ec2ef8031006a) (w 0xa344de423b8bce 0x9542bd827485e7 0x230c018825084ab 0x98c2ef89610902)) (q (w 0x177c13185f10476 0x2b6c0c881a684c7 0xc6603d895e85f3 0x1e8a18dccc50af9) (w 0x29ca18fc783038a 0xcce4d68b911706 0xe5a19cc6ed0e85 0xcf60e487e506aa))) (q (q (w 0x2e0a1a0c9ad1705 0xd160dd80dd00d2 0xe621a6c6fd0ad5 0x1f8a1aec39b0f5a) (w 0xafc572839715c2 0x1d4a1aec35d0572 0xd763b8835d0396 0x5461cd815101c5)) (q (w 0xd861e184d31319 0x1dc41ae81cd0fc9 0x1f9456a8b8a86bb 0xd740a98b830ef2) (w 0xdae3bc87e486cf 0x4240ca8b8b068a 0x374070806906ce 0x6e43bc434586ba)))))))) (q (q (q (q (q (q (q (w 0x4141c9890f0fca 0xd74034819d032a 0x1de41cd87e486cf 0xd9c0a98b8306db) (w 0x35e06b835d00d2 0x2e0a1b7c3771715 0xdbc3f287790e36 0x5740a988930332)) (q (w 0x6661ae87e70fde 0x1f941bac3330ef1 0x6640848b8b06fb 0xd741a280d701b6) (w 0x274051890e8333 0x34c082836d068b 0x243a069c35d0332 0xdb602d80f70056))) (q (q (w 0x35c06981f502a6 0x6641ae87e70fde 0x38c1b781a081a7 0x33c1cd40d786ba) (w 0x3dc3bc87e501ae 0xac0698b83121e 0x68a067c19902a6 0x28402d813d04ee)) (q (w 0x33c005809d00d2 0x6641ae81530056 0x35e5c5836a819f 0x33c069836701c5) (w 0xd7408480d681a7 0x33c082834501a6 0x6aa067c35d0332 0xd445c58ad906b6)))) (q (q (q (w 0xd743f387ef0696 0xd72069c14f0292 0x6663f280d786ea 0x34a13bc33306b9) (w 0xd740cc8ae500e6 0x6e448740d3819e 0x2e0c0aa8105032a 0x1de41ae806901a6)) (q (w 0xd740398ae50fca 0x9941bd4195819e 0xd741a087788333 0x36c1b681a08373) (w 0xd2c1a88b8b15b2 0x1f92199c14106ba 0x65406783330372 0x6e656c8398832b))) (q (q (w 0x35c3f283511716 0x33c06981950c86 0x1fc0d140cf86ba 0xd1401a810501a7) (w 0xd7456c87e50ef2 0x243c02e818681af 0x6840858105078e 0x1761ae87e70fde)) (q (w 0x35e4c680d714e9 0x41405581570346 0xd643bc8345023a 0x7c402e8ad90fca) (w 0x1761ae87e70fde 0x2ac08e80d702ad 0xddc3f28779068a 0x4240d081a305f6))))) (q (q (q (q (w 0x1f9c3f7805d1572 0x6e43f2405d86ba 0xd7402e8aad0ef2 0x344020803b0086) (w 0xdf202ec0cf019a 0x3441ae805d147e 0xbec1ac405d819e 0xd7456c837c81af)) (q (w 0xe5a020c0cf0082 0x9dc3bc87e5028a 0x2b920c3c0cf0082 0xd8428941959802) (w 0x1f9c3f7819502ae 0x22ec21c8462832b 0x65403f82c7078e 0x1043c7833d00ba))) (q (q (w 0x151413b87790fca 0x33c02187ef06ba 0xe4a02ec1870fce 0xd74084814b1716) (w 0x35457283928297 0x52c02e81ab00e6 0x10413b87790fca 0x54a020c35d019e)) (q (w 0x2b4c1e882311706 0x33e0e3878e80bb 0xd741cb8ad900ba 0xe6202ec0410ea6) (w 0x2b941bc81ab04ce 0x1f9202ec35d00ba 0x1d4c02e814b839e 0x52c3a9405d8082)))) (q (q (q (w 0x247c48741878082 0x21540cac61b155a 0x1043a981c70f1e 0xdc43f141b986ba) (w 0x5b450b80530342 0xd740c381c70f1e 0x144a029c0410ea6 0x554638835500fe)) (q (w 0x1c44011808702a6 0x14c5c1890f0382 0x71c3c788550372 0x1d4c1ae805d030e) (w 0x287c14e40238082 0x2ccc17f87f11576 0xa345c387f90fea 0xe5c1cc8355029e))) (q (q (w 0x41448781090082 0x1fb40de8023032e 0x52c1ae8b830e22 0x1d4a029c0410ea6) (w 0x1f8a02ec041039e 0x50402e87e513a6 0xd74029816d037a 0x1043a980cf0046)) (q (w 0x71c0ca878e80a7 0x1d4c011810500a6 0x20a2011c35d0082 0x7343b94041953e) (w 0x335418d40538ff6 0x91c607405d9026 0x2400787dc810f 0x52e0098548819f)))))) (q (q (q (q (q (w 0x61e15e807301c5 0x65624d803b02b9 0x6e61a583510019 0x320f8c1c70029) (w 0xe641cb822f05fa 0x31e40e5840884ef 0x1dcc0e58754857b 0x1d445c887b485fb)) (q (w 0x1e32199c271052e 0x11a41a6433d8a6e 0x540e787b48683 0xf601e8152868b) (w 0x144c1d68441078d 0xd6e196838a86b3 0xd7661586cb0711 0xd861ad86c90501))) (q (q (w 0x20221b3c17f00ad 0xdc41cc436b8062 0x2bfc05087dc86db 0x13f419c84de86df) (w 0x1324526879b0f52 0x125c0878ac50962 0x6a219cc03501f6 0x1461b58051117a)) (q (w 0x118219cc12d0671 0x1a7a1bac0a11176 0x173c326437d80f6 0x122424382d90992) (w 0x5423284df1176 0x1d0c576807b0dda 0x79449f84970d3e 0x79c1ce81d10d86)))) (q (q (q (w 0x561b583ab03d2 0x2fb20e8c37d1601 0x1f6400a869f098a 0x43c09483fb03a2) (w 0x4b419c80fb0756 0x27c353401586d6 0xf1a094c4b10786 0x85c1d389b90416)) (q (w 0x4a41b5802b0756 0x542d381e10056 0x724554812d01f6 0x119a00ac339127e) (w 0xc0f9842506de 0x1a42a781a28253 0x1a8c001836f15fe 0x18c0d141d183e6))) (q (q (w 0x132c0e8420b80b2 0x4a60948b2f0962 0x1a6c37b85211009 0x104410588fb0db6) (w 0xce40948497021e 0xc425884cb165e 0x74607d812d002a 0x85e3ec833f115d)) (q (w 0xc40e888b11586 0x4b400a8129021e 0xdd200ac0fb0672 0xd400a412986d6) (w 0xf244f586e8802b 0x43c14e8497025b 0x119a00ac01509d6 0x4f401580330a4e))))) (q (q (q (q (w 0x1fea0e8c01501f6 0xc05f43399456 0x5409e802b0066 0x3ec0e884b10786) (w 0x7460f886d4817f 0x25a20c2c185017d 0x13ac07d86d50056 0xcfe01080bf030a)) (q (w 0x125c5968a810a35 0x1ba437c879d09d6 0x210a1b7c0bf030a 0x2cc06587d917a2) (w 0x3ec19f836f00f6 0x32e00a878f0f42 0x1444bb86b50da9 0x3ec1d580cb010a))) (q (q (w 0xdac05f84eb09ce 0x24444dc82f680a3 0x139c54b85911552 0x2952065c3ab09d6) (w 0xcfe17b840703ba 0xdbe1d580850b22 0xdbc4c381dd0d8d 0x3ec04280cb0006)) (q (w 0x13ac2738a97002a 0x14605f83ab00a2 0x4a40348839133d 0xdac1d588bb0142) (w 0x43c602869e8197 0x1f640808ac683bb 0x1a7c34e807b115e 0xcfa1b7c0030dd2)))) (q (q (q (w 0x22ec1b785910166 0x85c1b580850756 0x43c01881dd1176 0x2140288021030a) (w 0x541d580bf09d6 0x71c3aa401586d6 0x303c0848bba83bb 0x2cc56181010416)) (q (w 0x22ec0ee420b86d6 0xeac05f808500a2 0x163210bc36b002a 0x82e57f8ae90416) (w 0x107402c8839078d 0x85c10580a10252 0x13ac0428021030a 0xdac00a83ab017e))) (q (q (w 0x32c20e854a8417 0x82c0ee83ab0252 0x13ac0428051030a 0x560188015017e) (w 0x25a2065c12b03e1 0x43c065869f00f6 0x840c284eb01f6 0x14605f801500a2)) (q (w 0x14445d84eb08c9 0xdac05f80850756 0x1440158a8a80a3 0x10a200ac01501f6) (w 0x1c144f840518a4e 0x8402840bf931e 0x32e234868880a3 0x1bfc2b74129968e))))))) (q (q (q (q (q (q (w 0x7760108744830b 0x14207dc0fb1515 0x2dc0198467074e 0x2112019c01501f6) (w 0xcc24b810f025a 0x5600a8127053a 0x27d2019c47d017d 0x1461b5837112a2)) (q (w 0xdac27485071169 0xaec02d8494816f 0x99c15c81a10356 0xe5c1cc81410372) (w 0x15ec0ec40bf86d6 0x7cc33580fb8042 0x42c2c78371025b 0xe6c1dd823102ba))) (q (q (w 0x2fc1bc81b9001a 0x4f400a89e915aa 0x2fe1b581f30006 0x4b41e384d118b9) (w 0x7cc02884ed07ae 0x18c007836b13d2 0x5405f8059083a 0x1460f98003027a)) (q (w 0x1bc00781f511b5 0x16c05b405986d6 0x5240a3889f00b2 0x3c02884e90286) (w 0xdac0f98003027a 0xafc509818a80a3 0x32c406e80db087e 0x5dc0bc805b00de)))) (q (q (q (w 0xde42f8405986d6 0x66c010818b0892 0x5dc02c8039072e 0x227c037806302f2) (w 0x34a02cc36b001e 0x3c44f806f128e 0x5240a3805906d6 0x7cc001813d0286)) (q (w 0x5142f1405980a2 0x2de1b58cba80c7 0x51403180bf872e 0x5744d481b880c7) (w 0x18e1b5805900c6 0x69c033852300fd 0x1b412f8cb10186 0x9f2069c393054e))) (q (q (w 0x1b8434584570fd2 0xf6c096c6e91856 0x2ccc1e3840f0792 0x1fc0d3806f0072) (w 0xab43ec8a61006a 0x34c006859f0466 0x4f40078393051a 0x4fc0a0805900a2)) (q (w 0xc031810b0212 0x225a037c36b03e6 0x210a069c6bf04e6 0x7cc3f1880b0406) (w 0x50e1b887d914c2 0x2dc0a183db0b8d 0x93c03341438072 0x1d6a0a2c659083e))))) (q (q (q (q (w 0x104437486e108aa 0x2984061824f00ce 0x11220a3cb330fb2 0x51c21080670476) (w 0xf1c0a280390186 0xde400780c30286 0x4f418b836b06e2 0x42c09f805900a2)) (q (w 0x67c05b81f30006 0x272c031806f033a 0x18c0a0806f016e 0x6e42f1815c8073) (w 0xdac1bc80b7032e 0x50403f818a80c7 0x5e40bb8063072e 0x4f402880590072))) (q (q (w 0x23e201cc1f30006 0x23fc0dc405186a2 0xdac01c8051017e 0xdac48b8b0e8073) (w 0x4ac25b81e680b3 0x19e2a3807e80c7 0x227a037c36b078d 0xdac27740bf86d6)) (q (w 0x4fe1b583a48187 0x420a0c36b1169 0xdac006401186d6 0x1e1b58006801b) (w 0x14220a1c36b14e1 0xdac449414586d6 0x5761b58544828f 0x25da0c5c36b1479)))) (q (q (q (w 0xdac534419b86d6 0x67e1b58b0e833b 0x6a20fac36b17c5 0xdac1f441a986d6) (w 0x82e1b5868e8407 0xffa10bc36b06bd 0xdac643423b86d6 0x97e1b5898c849f)) (q (w 0x81a139c36b1175 0xdac5e6420786d6 0xaee1b5849a855b 0x3e219fc36b0c09) (w 0xdac2c540f986d6 0xdbe1b5860286bf 0xaba022c36b0089 0xdac0a542af86d6))) (q (q (w 0x6561b581948297 0x9da0dcc36b0371 0xdac1ac427786d6 0xdae08481a086b3) (w 0x269c1cd8229033d 0x1c84128419f91fe 0x130c1774251850e 0x1d0406f8c1b1066)) (q (w 0x113408d84e0850f 0x11b43be851f0826 0x1ba437c86ef0ace 0x27a400a8b3685df) (w 0x1621bec14506eb 0x69202cc31715aa 0x26da1c3c15d02ea 0xd441783a30742)))))) (q (q (q (q (q (w 0xe7601082848713 0xe861ba81471209 0xe8e04681650369 0x203a1d2c61f146d) (w 0x122457543a794fe 0xebe48389448757 0x33a0fac26103e9 0x1d1c14e40cf8026)) (q (w 0x612130c3c907be 0x13f42b841858bd2 0xe8c4aa80b88763 0x1fac2be869d08da) (w 0xf2a1d9c3890dd2 0x1bf44fb43b58712 0x2b4441243b78d32 0xf1e38985b8877f))) (q (q (w 0xd320ddc0ab0375 0x1d22177c9d105de 0xe24490434d876e 0xf2e1c48678876f) (w 0x1a02000c3890001 0xe2436943cd8712 0xf9e1c487be87a3 0x19ca1f4c3890dad)) (q (w 0xe2433b43fb8712 0xffe1c48a6a87fb 0x2ad2200c3891191 0xe2455244078712) (w 0x10461c48c02881f 0x2552209c3890a7d 0xe2407644198712 0x59e1c4816681db)))) (q (q (q (w 0x2942027c389009d 0xe245a9441f8712 0x108e1c48a8c8843 0x2b22212c38915d9) (w 0xe2462b44298712 0x2e61c480b88863 0x19aa005c00b0071 0x284520403983e6)) (q (w 0x51c230438980f6 0x25fc3d4443393fa 0x10de3d2874d0f42 0x1e8c5e888ad131d) (w 0x190221cc1c70f4a 0x2841c48bd101a6 0xb6c4b840d38162 0xe2622884e085b7))) (q (q (w 0x2b4a099c5b10265 0x24344a1443d857e 0x22413d443f9132 0x83c4a9427b852a) (w 0x4bc1ce81588883 0xc765a5831c82b3 0x5a202cc2b500b1 0x5a647f8ad500a2)) (q (w 0x11363b381c70f49 0x11461e78ab10dd1 0x892229c0131515 0xe3c51882ed07f2) (w 0x89636286fd071a 0x170207ac0f515f5 0x974112438d8586 0x1f62112c6010bfe))))) (q (q (q (q (w 0xfec05c425d926a 0x223422a801d07e2 0x2e61d181630a32 0x10641d984ff07cd) (w 0xece374869d0746 0xaa615482a715fd 0xf9e095803b0c85 0x1f0a1f8cc890f21)) (q (w 0x31344d685cd0a6e 0x1e7c3ec43fb920e 0x77624981dc88c3 0x6bc45084bd0ef9) (w 0x11bc23a801d073e 0x210c09985690ace 0x8042d582ff0b2e 0x1d0c38689d10e56))) (q (q (w 0x6be24b877c8267 0xddc03482770341 0xbfe1fe86d884ef 0x5246588ad503ed) (w 0x272c49484d7105a 0x135c494882d0292 0x4ac00581e48293 0x10f4667839883ef)) (q (w 0x111430a439f86da 0x21dc361813317de 0x3400382ad10ba 0x8c4d58b19178e) (w 0xae4162828d03e6 0x1cea099c2b30fb2 0x5dc13b44458256 0xd2c084844503d2)))) (q (q (q (w 0x5dc32e813282ef 0x10f40a4819309ae 0x4ce5be839f0572 0x5cc00882d501f1) (w 0xe7c15c843d0266 0x2b6c11d807e81f3 0x34406a80d9070e 0x48450381570086)) (q (w 0x265403f40d58212 0x6840d58179028e 0x7a4005806902ae 0xd2c084844501aa) (w 0x10f40a480f91622 0x2c4206ac39f0572 0xae406a837106ee 0x2c6206ac43d073e))) (q (q (w 0x10fa06cc409038a 0xfc207cc20118fe 0x3541a880d9191e 0x4cc15c839a8267) (w 0x4cc21e80d88267 0x3541f840d981aa 0x35606c834b1692 0x3c00981f10f2d)) (q (w 0x35452d40d98012 0xaec01e80068267 0x29943c2403d8256 0x48400581d08293) (w 0x2dc2090c0d515d2 0x2ba41bc83510e96 0x48406a814882e7 0x3164133836c8293))))))))) (q (q (q (q (q (q (q (q (w 0x8c41c94177807a 0x30a0c9c35102a6 0x4403b814b16fe 0x4840e880ff0326) (w 0x6940d5805502ee 0x15609980d515d2 0x1541b783510bc5 0x178a061c0d515d2)) (q (w 0x30c0e880b70372 0x2ba402a8379007a 0x54a05bc13301aa 0xf409080b702e6) (w 0x354574805506f2 0x5d40e840558266 0x102a05bcae902f2 0xde401e812102e6))) (q (q (w 0x30e09980d515d2 0xfc01484a100dd 0xf403b80bf02aa 0x6940d580b70256) (w 0x36457480550186 0x2cc201fc13301aa 0x13ca02ac50b0256 0x4840aa80778806)) (q (w 0x2ba40ae850b00aa 0x15601f80d501b2 0x276203bc50b00ed 0xe8403d80bd01a6) (w 0x30ac345807f092a 0x97c0ce87d904de 0x8c40ab81490eba 0x8dc03b804706a2)))) (q (q (q (w 0x35406c8ae903e6 0x11e0908055007e 0x74427280fd01f5 0x51c1d0899508be) (w 0xd5428588dd033a 0x2fc22381a118e2 0x2ba401f80d902aa 0x484023815302e6)) (q (w 0xfc02a807f01aa 0x1de0b48ae8808f 0xf844eb80bf09e5 0x154023807f0256) (w 0xfe06a80d9007e 0x11e003800d03a1 0x280202ac0d500ed 0x1434521835503ee))) (q (q (w 0x13cc014823680ef 0x2c03140b782b6 0x290c03b8047016e 0x4cc06c850d06aa) (w 0x354574803f020a 0x18e09581208017 0xfc0828cd1008d 0x1de06a8ae90266)) (q (w 0x2db205ec4390ea9 0x1c7405e8755038e 0x10440f140bd93a2 0x2ba44e980bc8187) (w 0x1dc18b87d901aa 0x71c21b407780aa 0x2132069c763017b 0x1ba409686e108ae))))) (q (q (q (q (w 0x287c1f08b3314c2 0xf2406a81f300aa 0xfc03b814f09e6 0x31843ad412180c6) (w 0x29840338457034e 0x2f4469412d9666 0x1c3407c812d06ea 0x1d0c38e86e10d7a)) (q (w 0x1bc4e886e91856 0x31406c8ae909ae 0x34a05ec3c9089a 0x226c386871d0526) (w 0x322c22b86dd0e7e 0xf5c1ed8b3314c2 0x74403680bd07da 0x8c27981210792))) (q (q (w 0x2c062810b03e6 0x53c0b9832500c6 0x245c3ec8055089a 0x41403b8351008e) (w 0x3545748133007e 0x304166807e8017 0x2b4c1a88416807f 0x772023c0f30022)) (q (w 0x14dc02ac6e90df2 0x1ef40f2803510ba 0x23bc0af805b008e 0x23b405589290b9a) (w 0xd040a84063824e 0x20c5a389d109ee 0x9ac36781e7125e 0x16c0318c010572)))) (q (q (q (w 0x23b42e6892911de 0x2d1c2b54063824e 0x2ccc164814f0d1a 0x274437e81eb09ee) (w 0x23fc4f9818e80db 0x4fc166800500da 0x16c031803f005e 0x2d4093897b11de)) (q (w 0xe5a01fc8ed0d76 0xf415d810d032e 0xb1c4778005007e 0x65c3c2403d824e) (w 0x6bc0ec403f872e 0x14dc01f835511ba 0x79401a885d057a 0x16c02381e103be))) (q (q (w 0xb1c477815f11da 0xf4093892900c6 0x2d741cc403f8016 0x167414d80c1054e) (w 0x1434267824501f6 0x3f4041890109ea 0x79c3228855042a 0x16c031803d007e)) (q (w 0x24a416388ef11da 0x2a1201fc00b024e 0x55c0a9850b14c6 0x23b44d383970602) (w 0xd2c0f6800b024e 0xcf43be400b807e 0x57c4fd84970f1a 0x40c09b8711037a)))))) (q (q (q (q (q (w 0x208a01fc00b0146 0x206c3ab80211156 0x73c3b1404780f6 0x110c06d406d9042) (w 0xfc0e0407781c2 0xf744ad403f826e 0x1d4039806f000e 0x1aec06e40a38012)) (q (w 0xfc0058aff0076 0x55408580a2817b 0x2bfc01d83e702b6 0xfc00580bd0256) (w 0x28e01f800b0d46 0x103422280d70355 0x61c16180070212 0xec071850d0256))) (q (q (w 0x1a8c00480bf00ea 0x2c01f80a315fe 0x112413485f0817b 0x19c05e80210856) (w 0x29c07180350006 0x2fc03a803b01ba 0x2c57f86a30012 0x2bfa051c03f0146)) (q (w 0x29e01d803f0016 0xa24145822f049d 0x14ac01882f8817b 0x110c451800313b6) (w 0x56c117800704ca 0xf04037807707ce 0x4ac0aa810b0d76 0x28c00486a3014e)))) (q (q (q (w 0x19c01f800b15fe 0x42c13983c100de 0x1a8c053812b02aa 0x24005803f15fe) (w 0xb7407d40678146 0x144728153032e 0x8bc00340c58d46 0x1dc13280c505f6)) (q (w 0x29c01783e509ca 0x2fc22181470256 0x28c0048aff00ce 0x22a2003c00b007e) (w 0x1ddc286875909ee 0x141c10583bf04e6 0x28c0048aff00ce 0x1dd2062c00b007e))) (q (q (w 0x168c2b98719082a 0x7ac03d802d0ba6 0x17a40cc837b00ee 0x840d1876d0212) (w 0x1a8c05384690322 0x1ddc221850d080a 0x141c10583bf04e6 0x3143c0800315fe)) (q (w 0x1c00280a3028e 0xfc0048067017e 0x143450e80350016 0x1e01880670a0e) (w 0x1c018803505f1 0x19c0a380bf0886 0x2401f80a30d46 0x1ca2003c00b0006))))) (q (q (q (q (w 0x1ba43708459082a 0x16fc01084f50792 0x49c081807b0156 0x2c2ac818f01fe) (w 0x6f409381c1006a 0x2740e0402d824e 0x2c0818127005a 0xfe27b8374805b)) (q (w 0x27e2033c1271545 0xfec02a407782d6 0x1dc3de87c3018e 0xd400389c700ea) (w 0x49c03f8a4b00ce 0x156016803500ce 0x52a03bc0770f61 0x1ec403b8a93019a))) (q (q (w 0xb409389c7000e 0xd4033807f00aa 0x1c483834480ab 0x15409389130016) (w 0x1e005845d005a 0x214005c11301f5 0x15605687d8805b 0x1a033c2b70fb1)) (q (w 0x11bc39a40078062 0x18e56a806280ef 0x241c03fc9ad0f61 0x19ba051c0310b9a) (w 0x17f40f1856704b2 0x17ac20783d10bf6 0x19842fd40a78c42 0x18e405384791342)))) (q (q (q (w 0x1c74395832f0652 0x1f1c4e888b91236 0x4741dc40a789fa 0x5ac3a240c5837a) (w 0x3165c880c502da 0xc60383e30905 0x7340628782818f 0x316411876d0f2a)) (q (w 0xae01583850279 0xddc1bc843d10d9 0xe5c06240cd818a 0x1cc436834b01a7) (w 0x1ce06280cd0b3e 0x1192015c02b1865 0x3443d1843304c2 0xac0a98aa30076))) (q (q (w 0x14940f987f31076 0x55c63d813c8057 0xee65881f3032a 0x51c015873d1095) (w 0x6ac298803b09ee 0xb1408488810342 0x20ec658839310da 0x314066859f000e)) (q (w 0x3004436402b80e6 0x167c015803b8696 0xea015c0c5019a 0x39c183403b8b3e) (w 0x97c0ab886d14ea 0x3f407b803b1962 0xac0828adb0342 0x20ec066859f00e6))))))) (q (q (q (q (q (q (w 0x14ba015c0c5000e 0x1d14087805f11c2 0x31f43918abf0e22 0x220423e856b0a62) (w 0xddc1bc886d00a2 0x23dc377829d01a6 0x1e8c42a80070dd2 0xac3b280c5038e)) (q (w 0x8cc52b866c8077 0x28fc1cb8b5f06c6 0x13dc27e8565110a 0x1f1c48d829d0076) (w 0x30a01dc0c5000e 0x16d42db856b0c46 0x94c47f888108fa 0x21b427e863d1172))) (q (q (w 0xd541a8834b110a 0x23dc395803b064a 0xac3b286e913a2 0x31414e886b0f96) (w 0x604406402b800e 0x1d9418f809d037e 0xee01587830396 0x6f4425815f05dd)) (q (w 0xec3a2811d1546 0xa7443587cb1722 0x14e400381f30fe6 0x72c3b2818310c2) (w 0xac3c1831f018a 0x16a418186508077 0xe5c44089e310da 0x326c516828d0572)))) (q (q (q (w 0x13f44428355147e 0x1d9401d84f70ad2 0x31401587830396 0x1df2015c007053a) (w 0x203201dc7d71452 0x5bc3ec405f8062 0x13841f7857080e7 0x30e2a08413083e)) (q (w 0x22e2062c3cd083d 0x1f5a066c7eb1492 0xaac3ec40d182c6 0x1a7c377838881a7) (w 0x30a06ac7eb0dd2 0x145c3e0885b079a 0x3bc02488f70afa 0x138400e87d709be))) (q (q (w 0x30e34f86e90dde 0x35e234828d137d 0x25a06cc3a90fb1 0x74c13f40978b7a) (w 0x15343af40db83aa 0x2bea06ec86305ca 0x16ac05340e3817a 0x2214237876e814f)) (q (w 0x2144433888910fe 0x95c140885081e7 0x3f6627887481f3 0x38e10780f501c5) (w 0x3d6344844f0a3d 0x204c3f189c90765 0x1ba447b894f100e 0x6d429b80f48213))))) (q (q (q (q (w 0xfa207ac6e90d3a 0x312c406410b89fe 0x155435889b4821b 0x201c409880d0502) (w 0x58c4a7853713ee 0x1bdc01080f5023b 0x117437488f70f8e 0x200a07ac805035a)) (q (w 0xba4076403f807e 0x1f5c366807d0102 0x1ab203ecc1b0d3e 0x1224167412183b6) (w 0x3d44004127896a 0x2cc080893a81eb 0x1ec2059c17f0f62 0x40624483ab1296))) (q (q (w 0x1d54214870913ed 0x13dc05987d90202 0x201c1ba83df045a 0x3d401087fb0f5e) (w 0x4ae66b89f68203 0x40608089d10dfa 0x66c0d4843b0c11 0x141c05f828d0b52)) (q (w 0x1b2c44d838f0c7e 0x13dc4fb87090e02 0xf7c3fd881313ba 0x2fe08080f506ea) (w 0x1c1c63782230cf9 0x1af444d8369071e 0xd840b186230d96 0xd3439687090e02)))) (q (q (q (w 0x200c66b812b0a6e 0x277440987af100e 0x2fc08087fb0fc6 0x8b405940bf8ffe) (w 0x2fc40240b387be 0x1eca05fc7fb0392 0x335a07ac2a308fa 0x200a080c4f706ea)) (q (w 0x4b627b84fd06ea 0x27744634133918e 0x2fc40741379026 0x38e07187d8817f) (w 0x20144008077017d 0x2fe080896680ef 0x16142fe407780ee 0x1dc40241018b06))) (q (q (w 0x1a42e1836a80ef 0x242449d82af00c2 0x1da034c20f0512 0x2b403440778392) (w 0x1de03b87fa80d3 0x4f623585410add 0x222209fc3251379 0x1da07cc28101f2)) (q (w 0x45c0db4077806a 0x74c13c87ce828f 0x52e1b387d88293 0x2e623780b904ad) (w 0x235a0a7c8cd00ad 0x66c232415183fe 0xc840e180bc82a7 0x4ee09d820d1682)))))) (q (q (q (q (q (w 0x55624e83cd0dd5 0x259a0abc17f0fb1 0x53e0a7815b89ee 0x1c1c0b2820501d9) (w 0x1f8c4ee874917ea 0x57603b880b100a 0x274408ec6fd0239 0x53c400415f900a)) (q (w 0x2014409815f029f 0x148429d815482bf 0x23420a849302fa 0x1a740da801b0df2) (w 0x57c0a787d70dd2 0x1ebc4098805101a 0x23626b802100ee 0x1bf40a7c12b1009))) (q (q (w 0xc32046c08d13a2 0x19ea0aac3351446 0x45c20c80ed02a2 0x5460b2816302aa) (w 0x14dc4b384f70075 0xd6c1b481510077 0x20143f189dd1566 0x201c3d788131016)) (q (w 0x274436287430d0a 0x57203bc08d00ee 0x1dc40188131566 0x1d0c362869d0d0a) (w 0xd404689d10dd2 0x105422840778ff6 0x1fec0e48076811b 0x39c1a7864880ef)))) (q (q (q (w 0x2004544880c82a3 0x5560108755100a 0xd7c073813f0c91 0x255c4df838d051a) (w 0x4fe0aa80770b7a 0x192412d832505e5 0x55409f820b0226 0x1dc2de83ad0042)) (q (w 0x1a2c06d804e827f 0x36e150838e809f 0x36a0aaca5d1001 0x24c0a340db8656) (w 0x51e0aa87348127 0x4fe09f815d900a 0x8d42f386af0c15 0x11b427b83ff0eaa))) (q (q (w 0x223c39b846908d6 0x14dc4e8873512ce 0x1dc31988071002 0x85a0a3c147100a) (w 0x20120afc2491886 0x98c3054147828e 0x259c60b89b682c7 0x107c270416989ae)) (q (w 0x5a440183cf0232 0x24c00083cd0dce 0x1bbc0be894f0746 0x1ba420a86fd0d3a) (w 0x20043f1880d13a2 0x201440387af1016 0x51c09f80210003 0x894419413f806a))))) (q (q (q (q (w 0x96a0a3c9d10e3a 0x16f415b84c701e2 0x15c44fb83d281e3 0x5540c2880e82d3) (w 0x171458882b90596 0x2a242868755029a 0x200429b802100be 0x253c062416b900a)) (q (w 0x201406a809301a2 0x1bf434e88070f5e 0x274437488010092 0x200c08c869f0fae) (w 0x4743eb409382d6 0x2014400802113a2 0x42440040c58126 0x7cc06287af100a))) (q (q (w 0xd40f987e30126 0x3160f081208127 0x98434f83190fd5 0x426286837481ab) (w 0x16441ba850505ed 0x7cc3f1411d8686 0x5ae08989e68243 0x46404984fd01a9)) (q (w 0x5ce40981211006 0x24c0b9815b06e9 0x1f620adc035100a 0xd543908cb1115e) (w 0x13dc0a685c51622 0x1ec36d869d01aa 0x46434f87d70dd2 0x56c09080931006)))) (q (q (q (w 0x24c0ad8109006a 0x35617884008127 0x1b3c56a843d1621 0x27b454787c88213) (w 0x4243aa415b8912 0x6b4084c3f1038e 0xffa049c09302e7 0x284404d417588ea)) (q (w 0xf34349841304ae 0x12c2ed409b8796 0x16b442d809b009a 0x1c7437e85e90076) (w 0x6d43e3871513a2 0x290a025c6e90d3a 0x14341aa816f016e 0x744a1404d821e))) (q (q (w 0x1c3408b82050d3e 0x29c14e401d8e86 0xc94516409b800e 0x1ec56581f9061e) (w 0x29e3a1869f0d0a 0x7e24480ad003d 0x1a1434f8b930621 0x16b408540b78e86)) (q (w 0x1342f489671026 0x200c049880b100e 0x20140f987e30232 0x5744b9806f085a) (w 0x20141638165079a 0x45c01a81111006 0x1ebc3ff810f0232 0x274438e880d0fc6)))))))) (q (q (q (q (q (q (w 0x2f0a026c80f03e6 0x201c40088c50172 0x1a744e886fd0f5e 0x2e640786e90dc2) (w 0x108423a801d07fd 0x1cd44b385370b5a 0x1c7437e85e913e2 0x201406889d10e6e)) (q (w 0x12405c844b006a 0x1ebc403804d0d3e 0x24c0f987e31016 0x76138880f101a) (w 0x44440180350095 0x743eb8749022e 0x1f8c40587af04e2 0x7cc374869d101a))) (q (q (w 0xf5200ec80f0126 0x46408b811105fe 0x1cd42d685f90b2e 0x6c40b288430bd2) (w 0x274438e880d0f5e 0x202c10087430e1a 0x7cc3f18035100a 0x574225803b0126)) (q (w 0x4644018035100a 0x743ec81f30fc6 0xb9c076404b901e 0xc3c048808b009b) (w 0x22e3eb869f0622 0x743ec82010096 0x1d0c34287e31016 0x760b9809303e6)))) (q (q (q (w 0x10ec2cb83c90351 0x1834305806f0b52 0x2025c19b12e6 0x32444ec4001806a) (w 0x24c0f9828d058a 0xd4163804a8173 0x43c08c80011006 0x8043a1870d0ffe)) (q (w 0x24c40581f30fc6 0x804045801d0172 0x1d0c34287e31016 0x1ada045c09303e6) (w 0xb1c025819b03f2 0x4640008803006a 0x1f8c40587ff021e 0x24c0f987430e1a))) (q (q (w 0x7404587d9056a 0x136026830e8097 0xa243aa81f90102 0x2dc03d8049014e) (w 0xad402587d70d3e 0x1a143f1808b0fb2 0x42400e81f30e86 0x134188401d835a)) (q (w 0x12602482010122 0x6da00ec0210039 0x22fc35e81b30092 0x2641fe86908093) (w 0x94200dc01b0097 0x4aa026c0ad0566 0x2012040c80511da 0xbec101408b817e))))) (q (q (q (q (w 0x2b40268bfd0452 0x1e42026c7d908c2 0x2cd44c44091803a 0xd8c4078b1115ae) (w 0xe5c16282bf0572 0x2cd406540938736 0x31c3d888fd132a 0xc9418782011016)) (q (w 0x30ac35e88050126 0x13402f89d10e6e 0x294c07b810f0156 0x8401a80911546) (w 0x15f4140803e809b 0x2bda01fc6e911ee 0x23c405d8353063a 0x29e1aa82c88133))) (q (q (w 0xc4c27e89f10ed5 0x18404c40ad92ce 0x1ec2030c8f113c2 0x27dc05884f70106) (w 0x23dc09188050102 0x1ba447b814f0dd2 0xeec47181408103 0xc9407d82c90226)) (q (w 0x5407b830f0072 0x1ec0df81c1021e 0x2c4201cc7d91482 0x27dc27b814d0c1e) (w 0xe405bc1ef100a 0x1f64040880b0402 0x1ba447b81f300c2 0xe661586bd0d16)))) (q (q (q (w 0x2643bf81291329 0x4c4062408191e2 0xa6c262884509ea 0xdd41ef81230d8e) (w 0x2b406e40b983e6 0x1f0a056c6e911ee 0x23fc2cc885d00f2 0x27545a384690efe)) (q (w 0x331c0958867007e 0x20405c8803015a 0x8401c86e911ee 0xfe02680350122) (w 0x20143aa89f1101d 0xeec27b854c80f3 0x29e3af80a710c6 0x13dc1aa83570591))) (q (q (w 0x1ba447b80a712ce 0x16f4303835e814f 0x20405380e503de 0x2440108039007e) (w 0xca01cc04d006a 0xe409040338532 0x11c439a87c28073 0x211c5a383fb120e)) (q (w 0x30dc27e8168807f 0x41c1af404d81f2 0x2060f785bd0c0e 0x7cc15a8b390735) (w 0x269c0fa8398814f 0xfa053c2b5014e 0x23bc476816d0d76 0x231412b84f7168e)))))) (q (q (w 0x25b201fc6e911ee 0xfc43184150a5a 0x23dc02688031002 0x7437487910df2) (w 0x554344401d80be 0x26744d5403f968e 0x21ba026ca3f051a 0x1fac27b83bb133a)) (q (w 0xa34132804d1666 0x308c1aa8a3f072e 0x7402f8801007e 0x20140198754803b) (w 0x67 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,70730646877573503147835423),(3,1761313),(5,1121522765348356274),(6,98967590600843),(8,98967590600851),(10,14161666199),(11,69822255308818909634895902),(12,3033037474736217297269997036726999104165650446),(13,193128923104894284342929514506),(14,72544183235002227970490400),(15,8892262988718240293009),(16,235),(17,12214255649),(18,127005874454574),(19,136903090692231),(21,15704342561),(22,1121522765482598578),(24,187),(25,65893320006373185904042016),(26,219),(27,113811735502881),(28,932351788447121440),(29,968323949811458074),(30,968380034837635207),(32,1116998270368808993),(34,1085494516138827951),(35,100953349583007976342020160),(36,130870020250286612505944086),(37,193128923104871765245213884422),(39,1072086299564922611997035716622),(40,16174817449),(41,105565599793185),(42,113809185431598),(43,126456119214201),(44,132504104591517),(46,9150566962938932068384),(47,1917034),(48,579425459663898573357362569375),(49,968380033428332689),(50,4746653365566915461945483857084550),(51,132503030603822),(52,579425761489430530151133978769),(53,936862535705043083),(54,1035933477075992609),(55,116561924391106),(56,96217939026059),(57,136902150856750),(59,136352328269855),(60,12987588811661344112672),(62,19647110851789553330733073),(63,6862904954082166972550),(64,136905372786881),(65,118761685508243),(66,14430150867),(67,932341891634405515),(69,9150625511934520672288),(70,3948067152569081389070),(72,12953534622),(73,114855074144372918976340059),(75,9187564043225038971025),(76,8634008573885262585994),(77,36574175471428931785343009),(79,129208120033446),(81,118208171581585),(82,2089335804690251615226250368565254),(83,8892366577556916600991),(89,579425761895389517356815802543),(91,106394659690123444648099872),(94,833264898855452814),(97,8043176780735476654102),(100,3394556734618204373009),(102,8892123343588780605472),(103,107215269904417),(105,132503030833198),(106,4427745545031283966013),(107,1121528813869211697),(108,1121528812326428718),(109,11806425149669825126432),(111,62129588371516),(113,1040432129304018990),(115,16712114357),(120,75264524642103369621954705),(121,614090803668837668371406192727),(122,15200662114418351669265),(126,206724829847640),(128,202317723639856),(129,105563586428961),(134,12766200843580503351322),(137,16712114389),(142,9187518998432672448654),(147,1085481322737418398),(150,1040445325859299417),(153,571990866923744537164820971552),(155,614076294787898631230799224864),(157,968374536943812743),(158,193519348719648),(159,7600923351755734122527),(161,75264524655613069059784898),(162,1121515618656944322),(163,2434168957717639181860742751338528),(164,11142914320168420458531),(165,70730646882077102843043886),(167,12987624840460242468896),(168,16712007861),(169,8892285520461749043342),(170,131955221282897),(171,8634008573885799260206),(172,1035946124077424787),(173,72846414689906435355443345),(175,8670793972343089799310),(176,1040432130981879955),(177,132505111232683),(179,10276976397484404739489798),(181,16711852216),(186,7707612789153202603609672972378184),(189,1080992567255318576),(196,105563586011200),(197,136903761952962),(198,614090803557945502307043065990),(205,1085484072456282306),(207,72846414577304898322686109),(221,932332544376094865),(225,12282405043),(235,11806461178465904492561),(237,873790146729820294),(239,873796743799586950),(240,124804368777350),(241,14905419600110310195234),(249,1581239),(250,103915929821352),(254,1859763),(259,70729023460508926341406892),(260,2007267),(261,1085484072456175761),(264,14295916691),(267,810744151738220686),(268,8486322025807343861928),(271,12282388627),(272,1117024664419754118),(275,1121528813870317781),(277,118761685704851),(278,1040449725315604627),(284,16174932169),(288,14429905077),(289,7158165463546727735434),(293,1017930627868450997),(294,581901641568037320048244023430),(298,9187564044875044675765),(299,1585329197416046624),(301,9187564044875917033617),(302,1044962120432017454),(313,954878033860771985),(314,1121520566660423861),(317,11142189240628413808657),(321,70729023469513376347185294),(322,1053960524197716115),(323,297139765530949006724711071776),(334,1753174),(335,11806208971389213605905),(338,120411020517526),(340,797233352923136033),(342,98967590600871),(352,32342566095827116572925966),(355,14430150806),(357,1121528813870309552),(360,12282405011),(361,16711876789),(363,69521130730622216217723014),(364,9150548929847785488473),(365,72846414577304898322636956),(367,7932816104309470052406),(368,7084198292683890360352),(369,788217356501565579),(378,7121280980949899911313),(382,102265051545633),(397,981886983817855008),(409,58034306063719059505422383),(412,105565599793213),(415,8892375600152152965314),(417,13893132430),(418,7084207329024163233825),(427,136904701575337),(428,72846304004942242701181104),(429,11806461178467179749408),(430,35738154893360),(431,9187564043223227007144),(441,8043708243432174190624),(446,9187518998432672481474),(447,508942495779250208),(456,1035945575932190859),(458,8670902060383414247575),(462,118211393020051),(466,136897050124345),(467,1966192),(470,136905372786883),(471,968374535870193809),(472,1585333595127021600),(474,2028456387322359838346022978994186),(475,264949393471234821048244518918),(482,1085468127255666827),(483,15053047625036465766440),(492,4464621016580431929376),(501,8486466158589753491595),(511,940870701616424578266083983432),(515,14942272545964605792262),(525,1058460275534569670),(527,1837523629521952844),(529,15054128486197316149280),(530,30225543778783187941187601),(531,8671005660219421368459),(532,1072086299564918101250582765585),(535,1630361895557537869),(536,30226576909058350736801826),(538,1855545174051389472),(542,12953395345),(544,9187564043223428407471),(553,13087359110),(554,1504246261309063182),(558,105565599809569),(560,106115221299246),(582,132504104607790),(583,100615448510494),(585,12765628834750780792858),(591,103375627981416972908396614),(614,9150301219222755262584),(620,828748653166485640),(622,465522895143708307142464802077541291606022),(624,1540279456911376406),(648,136904701452471),(654,7158160946752088260742),(660,113811735699591),(680,7785373756),(681,12322888959833657434129),(686,299615645461887276137289482254),(701,15705358563),(702,6174736416),(707,69823399006950929938399366),(716,1040445877024710791),(726,1657386792527913033),(733,1072111387911702669827462397966),(752,7084337941660231131169),(754,118209245339793),(761,114861530536284879497945168),(777,579424551788798115483334361226),(781,13892837511),(786,1675405039931916340),(789,5030631862747612108302154076405898),(791,277330306866150144393750085666),(803,1121530463808970968),(815,75264524655623515695136942),(824,424),(826,8486466158039661658246),(830,30225064181457168097361938),(833,15089887040847405711394),(835,3481969),(836,6174670880),(837,3547439),(842,3514641),(849,105563720744993),(855,1085469776858718353),(862,3547447),(864,3350841),(870,30790016974870),(872,3318099),(874,711649014735487006),(879,3481935),(880,3514703),(882,30226318708694410943070226),(884,428),(887,3514711),(889,75264524556531677361733805),(891,3416411),(892,3514715),(899,11437373169657520209951),(902,3449191),(903,113811735699601),(904,120407194837142),(906,3416427),(919,8486326530506415587462),(921,113810125045806),(922,6107562016),(929,420),(944,869296994207989917),(959,113810125070475),(965,927847086018904097),(981,1396207697464320022),(984,102264380407942),(987,66528238829624),(988,62129588273200),(989,8486488679886492393677),(994,10670530575),(995,416),(998,14026498080),(1000,15089887047995372142626),(1004,1425454),(1006,7084261373319203307553),(1007,8043618171440365453455),(1013,5906235424),(1022,62129588469840),(1034,544971292731113504),(1035,1116999922856960055),(1045,13960241230),(1048,26391433527334),(1049,35738154827808),(1050,981886983818403975),(1054,136904701403248),(1057,463901001410535438),(1060,616566985167044446154762027153),(1066,10671595667),(1076,292764765259038737),(1085,4464621008333423632416),(1096,508942496047685664),(1098,9187564032778806075537),(1106,63779258589276),(1110,1080950781651853342),(1116,66527433523256),(1120,11142297321521979711530),(1122,62128313196576),(1125,69822624248208381566926986),(1131,11437526296992653131814),(1132,96768432914478),(1139,1121528814205984944),(1140,136904768676024),(1142,14429708430),(1143,14429708442),(1147,3514721),(1150,837756952402681990),(1151,132504104575133),(1157,3481903),(1162,87421241925678),(1164,1040432131183337622),(1166,136905573982392),(1170,8523413693231168536719),(1173,932341340804694166),(1179,2271889873847502041422045460684834),(1181,1040432130981970062),(1182,100615985438855),(1184,15503745190),(1186,968374535870103697),(1195,1121528813870252205),(1203,6107627552),(1204,8634058125027579117706),(1207,936862532618076299),(1210,107214665932886),(1214,96718529974000387191210001),(1217,472903802216063014),(1218,87421510311982),(1220,1711429987989159996),(1221,14698414144),(1223,1657386792460615728),(1225,1121528813870399654),(1229,13577312604387052888081),(1230,62129588265008),(1232,66526628208720),(1235,12953493680),(1238,87421711687819),(1242,481935743771099215),(1246,35737886392352),(1249,8671005660219421614219),(1250,936862535235395729),(1252,1585333594590093344),(1256,413),(1258,66526292607008),(1260,8486340043495864393742),(1262,1116998273187889209),(1265,62129386946608),(1270,1085497266461343889),(1271,1049465171377447046),(1279,87421510402063),(1281,136904768463029),(1290,13577312603837364183087),(1292,30225064181457168097361943),(1299,1085496168560664777),(1303,1040450275608092807),(1305,8560329705972183711912),(1311,16711688368),(1315,1612416766616059942),(1321,113810125045905),(1327,5368971293),(1335,1085496168627699915),(1339,8523269561548874702986),(1360,12282224782),(1361,113810125013137),(1367,1085474174569537681),(1371,122105197422654854925770786),(1373,66526561099856),(1386,12953493661),(1393,1085497266528559277),(1401,1067467474789310606),(1403,8633913992245169840270),(1407,105563720646689),(1408,7158124910807975280774),(1409,113812541137055),(1416,102266662387880),(1417,11745353863),(1427,8523413693231168536710),(1428,100616455315603),(1433,131955220938833),(1439,7932924197847889428614),(1442,968383331963191431),(1443,14631010397),(1450,8043591158639566192672),(1458,6752183951195412414550),(1476,1080977172481056822),(1487,100615985537171),(1489,4746653365566915461945481910894726),(1492,101167351980179),(1493,12282224794),(1495,58639691477383589835980938),(1518,1040432681274720431),(1520,1121521114201645228),(1528,1085495067438088337),(1534,106115489980561),(1536,106115489964177),(1540,96217939001489),(1548,1121530463808970936),(1549,35738154893344),(1553,136902151151773),(1555,981890277789138976),(1557,432),(1566,1121528812259319953),(1569,824254950418817166),(1571,136905573990581),(1572,7158165463545855164550),(1577,1121528813870317752),(1588,85771571175457),(1591,13872496536164938293303),(1595,1121513417552928918),(1613,136902151053457),(1635,1085496168560468137),(1642,117660227412057),(1643,136353804664921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x8401c80350039 0x16400680c0803b 0x1444768ad5007a 0x23b201ec8ff00c6) (w 0x13dc04188ef0fbe 0x24401e8b470afa 0x2b5416c8b54807b 0xf402e88ff00a2)) (q (w 0x1ba447b80b6807b 0xe400e8035007a 0x297a01cc7ff003b 0x1d543b9880108e2) (w 0xfe15987d8807b 0x203424987c50581 0x8343ec404d900a 0x16605a87d880a3))) (q (q (w 0x1f62031c2b10fb1 0x2bc3ec4083841e 0x2a605487d8815b 0x1f62057c0bb0fb1) (w 0x9c451940b5848e 0x2e6138872e816f 0x1f6205dcb010fb1 0x2c4c3ec40bf9606)) (q (w 0x31614187d88183 0x1f62063c92b0fb1 0x24ec3ec40cb975e 0x37662187d881a3) (w 0x1f62072c2710b0d 0xf143ec40ed9386 0x3ee138865e81f3 0x1f62083cbfd0fb1)))) (q (q (q (w 0x24643ec4109842e 0x48610c87d88217 0x1f62091c5e50fb1 0x2f743ec4129840e) (w 0x4c61ca87d88257 0x1f620a0c24d0fb1 0x184c3ec414d955e 0x1c603887d882bb)) (q (w 0x1f62022c0450fb1 0x21c3ec4017802e 0x59617187d8810f 0x1f620b4c5e10fb1) (w 0x2bdc3ec416f833e 0x5860b087d882e7 0x1f620bbcc090fb1 0x25c3ec41798882))) (q (q (w 0x2f605e87d8812f 0x49a0bec2a90fb1 0x7c3ec412784e2 0x57e0af87d8803f) (w 0x1f6204cc0990fb1 0x1843ec40f181e2 0x2ce05987d880c3 0x1f62053c0a70fb1)) (q (w 0x4ec3ec406980d2 0x2400784528277 0x5fe003829c801f 0x27ba0c0c5c900dd) (w 0x1ec2014c0e10052 0x182070c8550efe 0x2a446c4061806a 0x5bc16d4183807e))))) (q (q (q (q (w 0x60a053c48d014e 0x11844d380c503ea 0xfe01f80a9020e 0x1f0442f809b10c5) (w 0x3f401f8b331576 0x274439580f309fa 0x5fc0f98061006a 0xe40488021014e)) (q (w 0xa344c7880e807f 0xfc0398b33147e 0x274438e805f014e 0x840f9809100c2) (w 0x1b842a98754807f 0x14dc02640618dd2 0x1363e386f7100a 0xc3c40283250125))) (q (q (w 0x1af44e887370402 0x8402f803f1856 0x2a8c4004073806a 0x202c039810f009a) (w 0x244010803f006a 0x202a026c03902fe 0x1860bf880100c2 0x1ce17e861b01c1)) (q (w 0x24401c804d00c2 0x1c43d8403f807e 0x18aa026c0c110aa 0x1dfc5298aa301ee) (w 0xfc01c815500e6 0x1d82030c4690ffe 0x2440308cc711fe 0x5fc0108abb007e)))) (q (q (q (w 0x204c01a88050072 0x2b8c4c4880e80c3 0x2c44600826d06c6 0xbf4049843d0696) (w 0x14dc55d846900c2 0x274439b8813100a 0xe40bf802100be 0x326c17a4061806a)) (q (w 0x2440308c2300e6 0x5542f940738072 0x17c0398805101e 0x1cdc38e803f0102) (w 0xd4010806113a2 0xbf41aa8092807f 0x274439b805f100a 0xd401c802100c2))) (q (q (w 0x8c00e4039807e 0x760f980390fce 0x2ea01cc1230ea9 0x304634885502d2) (w 0x28c66b403f829a 0x3e007803e80bf 0x19f41b4828f06b9 0x188c46b830f01d2)) (q (w 0x22e43db86bd0b66 0x201c40582011856 0x40a01fc32d0f5e 0x23f40bb406190aa) (w 0x14c0e780c10eaa 0x193a039c01d0ff6 0x2060c5816b0302 0xf200fc067003d)))))) (q (q (q (q (q (w 0x27fa01ec711122a 0x1cc22e4067821e 0x2460c58c4680e7 0x314c1ab834f06bd) (w 0x1ca049c3ad0316 0x1840b44073803a 0x7540a440618152 0x3d401c8cd68137)) (q (w 0x1dc40981370f22 0xe64e8801d0ff6 0x22942be84c10c49 0x1fac1fc87fc814f) (w 0x1c9c053843108f2 0x18cc14383650fa2 0x1fec40387af0072 0x274436280db003a))) (q (q (w 0x203c00e87fb0612 0x15f201cc021101a 0xcac39b843107fe 0x22444e8847908ea) (w 0x21ec14b87b906fe 0x203440387af0bd2 0x203c00e87fb0042 0x1eac0b940398072)) (q (w 0x1cc01c40a7821e 0xc2c074801a8153 0x159c06f8383061e 0x20c411f8a15133a) (w 0x1ebc40582011086 0x6b440780a9052e 0x274438e87fb039e 0x7422e8c2b0d7a)))) (q (q (q (w 0x6e01c8021101a 0x23f4270810f0375 0x15a44e285990792 0x6c0bd87b908d2) (w 0x73c3aa86e90dde 0x84406845d00a6 0x2a414b803902fe 0x6e00e87fb101e)) (q (w 0x22423985d508a9 0x309a01cc27b1336 0x6fa054c98b025a 0x7403081c1014e) (w 0x5cc06340a78042 0xa44e240c5815e 0x332014cbf10912 0xa202fc75500be))) (q (q (w 0xa3c41840298156 0x3a408d867d076e 0x16cc46b830f05d6 0x335c63782010f6e) (w 0xcb43d788071016 0x30ac35e89d10e56 0x8f414788c0819b 0x1fac06b89bc81b7)) (q (w 0x2014203803a81af 0xa7410e803503c6 0x1b34383830b022e 0x201c3d78c2b0d7a) (w 0xe2c1b48365137a 0x743fd89d10d8a 0x1f4088867c8077 0x1f64e886c5053e))))) (q (q (q (q (w 0x1f43aa801f0001 0xe2c1b283690076 0x844e886c50612 0x743fd88070f5e) (w 0x34c379401f8036 0x1eec08c80c28077 0xb4c48e84f7053a 0x36401d8b1101ce)) (q (w 0x1ffc040816b0336 0x1dc00d801f064a 0x841848001003a 0xd6c0268338803f) (w 0x1fec4e886c51026 0x58c090407d803a 0xb4c58840c381b2 0x13dc06c80c301a6))) (q (q (w 0x201439a896708d2 0x7c3c8807d006a 0x212200fc01b0612 0xa74163850d05a6) (w 0x43c0008119187a 0x1dc21480490eaa 0x84615801b0612 0x1fec3ff88070f5e)) (q (w 0x600f880b003a 0x335c3aa80a30671 0x204c01f897d06b6 0x286201fc01d0ff6) (w 0xc2c18783650522 0x2744362838b137a 0x2bca024cc2b0d7a 0x2012061c9ed0156)))) (q (q (q (w 0x192c30f80350aa2 0x30c400842309ee 0xa3414a87550416 0xcac34186fd1066) (w 0x1ffc040816b064e 0x1a2c06d8049064a 0x202c100880d1856 0x1ebc403801d0ff6)) (q (w 0x43c8803f0036 0x844e886c5003e 0xf245238a6e8187 0x37e0cd815308c6) (w 0x107c3aa80a30539 0x37c40084230112 0xce41c089d900f6 0x5ac040842d0186))) (q (q (w 0xc240008791007e 0x274437e86c50036 0xc943ff87430e1a 0x124193832b0d06) (w 0x7c06d88070402 0x1fec4058c2b0d16 0x1ebc010880d003a 0x7e00e87fa8003)) (q (w 0x1c03980cd1025 0x4010802b02fe 0x534020403f803e 0x126053832d102e) (w 0x37c07383c30121 0x1c3401480ab0d5e 0x400380210e86 0xa640587ff0036))))))) (q (q (q (q (q (q (w 0x4344da80eb02cd 0xd44028537014a 0x2004160808f012a 0x73c0e687550052) (w 0x202c22e82010392 0x743d7880700e6 0xac0bf86e90df2 0xfc00f80010042)) (q (w 0x7403b87908003 0x2a201fc07d0053 0x124a039c001003a 0x13f44da86e501de) (w 0x206c613853709fe 0x206409e89c9006a 0x1be44e886fd00e6 0x20a400e881d0dd2))) (q (q (w 0x1ce010801d101a 0x25f419c828d00bd 0x204c4ee835b102a 0x2744362801d0612) (w 0x1cc014803f0036 0x6c00e8048807f 0x30ac35e801f0052 0x260c45c4049807e)) (q (w 0x127a02fc32f03f6 0x2adc31786d107e6 0x1f441e34073851e 0xc3c033827c80fb) (w 0x26841fb807d03f6 0x5c4039835d0cca 0x30ac35e868b0a2a 0x188c63786e90dde)))) (q (q (q (w 0x1cac196863d0c42 0xed4025406793a2 0x46c08a842f09ba 0xc3c13e823f0ae6) (w 0x86c0fd805f016e 0xfdc49b835d00fa 0x188403388051576 0x31bc31e85a90c46)) (q (w 0x11740298cd5039e 0x17d418487af100e 0x7403b80010b22 0x1af434589d10e56) (w 0x1c5437486ef1856 0x5fc003801b0f8e 0xfc010802b0092 0xae409801f065a))) (q (q (w 0x10c201fc09701e1 0x179c33484fb053e 0x239c30f829d0eaa 0xa3432382cb04b6) (w 0x35c60d89bd09ee 0x7c01580010036 0x844e887370d8a 0x2c42024c8070f5e)) (q (w 0x23a41ac80d300c6 0x3064513811301ce 0x84024832518a6 0x6c000802b0b7a) (w 0x2bfc038800e8097 0x12c003803f0206 0xac00d8001003a 0x82460c400f803e))))) (q (q (q (q (w 0x3c07d8049064a 0xac18480010036 0x1abc12d400f8042 0x16f40e781510eaa) (w 0xac000801b003e 0x89a000c00f0042 0x17d441e819b0a1e 0x7840ed8992801f)) (q (w 0xae00087e28037 0x43c7814b0f51 0x88201fc01d00ee 0x126010802b02ae) (w 0x4cc4568325002d 0xd4059880313aa 0x1e3c3d287a90f26 0x7403b80490042))) (q (q (w 0x259c3f640178002 0x1243fc812d006a 0x494071404b8002 0x12400b80af0096) (w 0x259c2d68174802f 0x20142f485370e6a 0x201c406880f1016 0x12e4e887370e3a)) (q (w 0x12a02fc0870251 0x5c3198021006a 0xdf41de811c80c7 0x11d427c80d480cf) (w 0x259c14388a507ea 0x203c40285370e6a 0x1c63d78807101a 0x2cc40180250c66)))) (q (q (q (w 0xac00b8021006a 0xb440af401780c6 0xdc57f87dd00aa 0x18409881c0804b) (w 0x74076802500c7 0x400b8023000e 0x2641c88984804b 0x1944b44073800e)) (q (w 0x4240be808711b2 0x15406e803504ea 0x124039857b15fe 0xdc003801d004a) (w 0x9600080170046 0x1540af833b0281 0x20c4a0803715fe 0x1a4351403780c6))) (q (q (w 0x4011803715fe 0x5cc3994049803a 0x20c01b804900c2 0x7400b8023004a) (w 0x2e8c4b440178002 0xde0fe812a804b 0x17a01fc021007d 0x5c07c800d01a6)) (q (w 0x9414280ba801b 0x84400540258686 0xec06c80108017 0x4c10f800b0336) (w 0x1ec4010803504aa 0x8401a8255001a 0xac00b803f004e 0x54125806e8017)))))) (q (q (q (q (q (w 0x19d4063841d0472 0x9400682410722 0x840ab857b006a 0x2c05f80af002e) (w 0x123c085400b8056 0x32009c6d5043e 0x55c02280130676 0x5c00e80770042)) (q (w 0x312006c00b0056 0x20c010800d024a 0x255a006c02b0016 0x2f8412e80bd08b6) (w 0x342de81791326 0xac0058083008a 0x87c05c400b802e 0x4942dd400d825e))) (q (q (w 0xac02b88128027 0x54294802a802b 0xd404580158052 0x14c47e8baa802f) (w 0x960008023003a 0x20aa01dc70f0205 0xd140c6851d0912 0x112c01d8b9f0efe)) (q (w 0xa400b80230a52 0x56000801d002a 0xb5c139841b00dd 0x13640828c770086) (w 0x9c21387dd023e 0x2bfc06786a3000e 0x18cc02540078692 0x8401a8015002f)))) (q (q (q (w 0x19c05087b0807f 0x1c44018033045a 0x18cc3ff880d006a 0x8400a802b004e) (w 0xe9c005801f007e 0xfe00e845c8067 0x1ec02740438066 0x2fc4537828d08c6)) (q (w 0x30ac21287550912 0x743d788070ff6 0xc5427840458016 0xb6325802d010a) (w 0x22540ad811313de 0x1d5427b8b110d5e 0x11421289670b96 0x201c3d78255004e))) (q (q (w 0xd4402801d0ff6 0xac021800b024e 0x44c0164049802a 0x122016c143028a) (w 0x29bc23140498042 0x16f401080448097 0x1e4400a80430092 0x225400887dc808b)) (q (w 0x2040b5825500d6 0x49c0138007006a 0x2bfc61e84890692 0x1d450181aa800f) (w 0xcfc049835f060a 0x255c2888c531832 0x122461e80070b7a 0x743518aff0692))))) (q (q (q (q (w 0x10c00581270056 0x25ba003c045002a 0x25d416f802d0902 0x9c26b8139073a) (w 0x1ec43e683ea8023 0x8e401a8027100a 0xcc01580210022 0x340008015000e)) (q (w 0xac01380070016 0x3c025400b802a 0x461d6801a801b 0x9c00880b10019) (w 0x16f401580070042 0x3600a80330016 0xd1c156800f12ad 0x2c0068ba91652))) (q (q (w 0x1c019803504aa 0x2e01080150056 0x2e7c3bf870f0689 0x2c01185290076) (w 0x1e000801d000e 0x74003813f003d 0x1c0aa400b8f22 0x16bc3608336801b)) (q (w 0x23144f18147083e 0x2244176843508de 0x274438e810106fe 0x16409d400f852e) (w 0x2d1c1d78078802b 0x2c4008257006a 0x6e00389d10dfa 0xa9400684f70fd5)))) (q (q (q (w 0x9e005802b0272 0x2d1c0b28015167d 0x4e4013800d0d12 0x36005802b02b2) (w 0x38c02c80ad16c9 0xac09c800d02c2 0x2f2006c00b09ae 0x16406583230386)) (q (w 0x140048051026a 0xac00582210006 0x42c0fe89248007 0xc092808301c6) (w 0xac006800b000e 0x2c003803c8007 0x8400b8002800b 0xac0058125000a))) (q (q (w 0x16405681de800b 0xda004c0e30216 0x2b406880b517c2 0x2409a8b2702ba) (w 0x20c0b089410042 0x340158003000a 0xaa001c00b000e 0x1c40040058036)) (q (w 0x1a2c04d800e801b 0x392007c0011856 0x5627b822b145e 0x45c483d90ff1) (w 0x5e001801f000e 0x1c242dd807b0381 0xa5c40188130762 0x5c006846f0016)))))))) (q (q (q (q (q (w 0x4940018005003e 0x3a00bc00b002e 0x7c00b800d0c66 0x203c00180051006) (w 0x1d5401c880c8007 0x882002c0071002 0xc0118029127a 0xccc2ae400d8002)) (q (w 0x2a840b6807b00c2 0x1b45998b9f1756 0x743c581030082 0xc011817f000e) (w 0x36014800d0002 0x3e5cf89ad0a39 0x8c014893d0049 0x7a00bc0010006))) (q (q (w 0x1a1c48586df000a 0x84c0178671013e 0x49455083450012 0x40c5cf8bab02da) (w 0x40018023003a 0x1600b800d0052 0x203a006c09d1541 0xfc0014005800a)) (q (w 0x2ea402d8c48802f 0x24f41a48bab1542 0x5b41a482428037 0x7400d81031756) (w 0x5c00dc0010046 0xe3ff8003000a 0x1600e845d0015 0x2eac06080570999)))) (q (q (q (w 0x1fac19880188017 0x21a40eb827b04fa 0x1d54044829508e2 0x1a5400388071002) (w 0x1a2c4e886c50dd2 0x3fc4a240179856 0x4e427b84f1037a 0x204a00cc05d0636)) (q (w 0x2240464017802e 0x1d54402880b101a 0x4a012c0071002 0x20043aa8089052a) (w 0x11c0e04013800e 0x20644148057127a 0x19c436f8035003a 0x9e00380050056))) (q (q (w 0x28c61580130015 0xac0028139004e 0x15c41a8b448017 0xdcc27b84f31026) (w 0x2c09c80070032 0x2e002802b006a 0x274437e8035029d 0x24f4007400b8016)) (q (w 0x13f42be400f800a 0x4e00e88290312 0x140b081250011 0x206a004c02b0016) (w 0x1c00e881905c2 0xc9443487548033 0x645d5816d14ee 0x1401a800f0012))))) (q (q (q (q (w 0x200a00cc02b0016 0x746138013002a 0xd4002802b0016 0x5a009c0090032) (w 0xc945d488cb001a 0x6400e83391836 0x24002802b0016 0x14dc06440098026)) (q (w 0x20144068755082a 0x11c0e787548017 0x1e2c55086e90dc2 0xd4003801d001e) (w 0x240008023000a 0x6004801d00a6 0x2a004c04d0009 0xd400d80210146))) (q (q (w 0x1c4008001000a 0x9449e807e801b 0xd4010800d1006 0x240158005173e) (w 0x24f44d68010801b 0x1401580010006 0x1c00588008007 0x245cf800d0006)) (q (w 0x1400d802b0042 0x1542001c0350002 0x201418d8c1b074a 0x7c00080050036) (w 0x740018339006a 0x310ffe 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h29 h31 h48 h55 h57 h59 h62 h76 h80 h112 h125
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404124 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4053 u29 29),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z935,(R u98 Z1828 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z305,Z4158,Z305,Z305⟩,Z1161,Z2040,Z3327⟩,⟨(R u65 Z452 65),(R u82 Z1331 82),(R u48 Z2240 48),Z3760⟩,⟨Z658,Z1617,(R u34 (R u18 Z2551 18) 34),Z3955⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4073,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z981 18),Z1888,(R u62 Z2977 62)⟩,⟨Z330,Z1200,Z2091,Z3488⟩,⟨(R u76 Z542 76),(R (R Z1392 u95 95) u123 123),(R Z2302 u61 61),Z3830⟩,⟨(R Z718 u80 80),(R u34 (R u1 Z1666 1) 34),(R (R Z2642 u119 119) u123 123),Z3975⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4098 u57 57),(R u76 Z184 76),(R u76 Z184 76)⟩,(R Z1044 u29 29),(R u98 Z1943 98),Z3111⟩,⟨Z349,Z1226,(R u34 Z2131 34),Z3587⟩,⟨(R u76 Z594 76),(R u76 Z1426 76),(R u62 (R u48 Z2343 48) 62),Z3882⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1737 98),Z2680,Z3997⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4128,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1107 82),(R Z2006 u111 111),(R u62 Z3194 62)⟩,⟨(R Z404 u80 80),Z1286,(R Z2195 u59 59),Z3686⟩,⟨Z622,(R Z1494 u95 95),(R u63 Z2402 63),Z3911⟩,⟨(R u82 (R u65 Z866 65) 82),Z1790,(R u125 Z2744 125),(R Z4031 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4058 u29 29),(R u65 Z27 65),(R u65 Z27 65)⟩,Z951,(R u98 Z1839 98),(R Z2908 u119 119)⟩,⟨⟨Z310,Z4163,Z310,Z310⟩,(R (R Z1180 u95 95) u119 119),Z2047,Z3337⟩,⟨(R u76 Z497 76),Z1341,Z2257,Z3764⟩,⟨Z664,(R (R Z1628 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3959⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4077,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z998 82),Z1903,Z2995⟩,⟨Z334,Z1211,Z2100,Z3496⟩,⟨(R u76 Z546 76),Z1398,Z2320,Z3854⟩,⟨Z722,(R u98 (R u65 Z1692 65) 98),Z2647,Z3979⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4108,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1053,Z1955,(R (R Z3119 u123 123) u128 128)⟩,⟨Z377,Z1231,(R u98 Z2151 98),Z3618⟩,⟨(R u76 Z601 76),(R u76 Z1430 76),(R (R Z2376 u112 112) u126 126),Z3886⟩,⟨(R u48 Z787 48),Z1746,Z2690,Z4006⟩⟩,⟨⟨⟨Z275,Z4142,Z275,Z275⟩,(R u82 Z1115 82),Z2011,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨(R u1 Z420 1),(R u18 Z1293 18),Z2205,Z3704⟩,⟨(R Z643 u29 29),(R u62 Z1515 62),(R u48 Z2453 48),(R Z3915 u57 57)⟩,⟨(R u82 Z903 82),Z1795,(R u62 Z2755 62),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4062 u29 29) u57 57),(R u65 Z31 65),(R u65 Z31 65)⟩,Z962,Z1852,(R u125 Z2943 125)⟩,⟨Z317,Z1187,(R Z2061 u112 112),Z3384⟩,⟨Z524,(R (R Z1367 u31 31) u59 59),(R u76 Z2269 76),Z3794⟩,⟨Z670,Z1643,Z2594,(R Z3965 u29 29)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4084,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1008 82),(R u34 Z1916 34),(R Z3017 u126 126)⟩,⟨Z341,Z1215,Z2112,Z3543⟩,⟨Z551,Z1407,Z2329,Z3864⟩,⟨Z735,(R u34 Z1720 34),Z2655,(R Z3986 u29 29)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4112,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1074,Z1965,(R Z3123 u128 128)⟩,⟨Z385,Z1264,(R u98 Z2160 98),Z3633⟩,⟨(R u76 Z611 76),(R u76 Z1437 76),(R u63 (R u48 Z2385 48) 63),Z3900⟩,⟨Z830,Z1764,Z2697,Z4010⟩⟩,⟨⟨⟨Z283,(R Z4147 u57 57),Z283,Z283⟩,Z1129,(R u48 Z2020 48),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u65 Z434 65),(R u18 Z1306 18),(R (R Z2219 u111 111) u123 123),Z3725⟩,⟨Z648,Z1529,(R (R u48 Z2460 48) u64 64),Z3944⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),(R Z2801 u126 126),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4067,(R u1 Z91 1),(R u1 Z91 1)⟩,Z967,Z1880,(R u125 Z2956 125)⟩,⟨Z322,Z1192,Z2065,Z3460⟩,⟨Z531,Z1381,Z2285,Z3808⟩,⟨Z705,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z2620 u55 55) u59 59),Z3969⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),Z4093,(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,Z1021,(R u98 Z1936 98),(R (R Z3092 u59 59) u64 64)⟩,⟨Z345,Z1222,Z2117,Z3560⟩,⟨Z557,Z1421,(R u48 Z2333 48),Z3874⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z1731 98),Z2670,Z3991⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4121 u57 57),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1087 18),(R Z1984 u55 55),(R u127 (R u125 Z3164 125) 127)⟩,⟨Z398,Z1274,Z2174,Z3644⟩,⟨(R u76 Z615 76),Z1442,(R u63 Z2396 63),Z3905⟩,⟨(R u18 (R u1 Z840 1) 18),Z1779,(R (R Z2721 u55 55) u61 61),(R Z4018 u29 29)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4153,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1151 u31 31) u55 55),(R u48 Z2028 48),Z3321⟩,⟨(R u65 Z446 65),(R u82 Z1323 82),(R u48 Z2224 48),Z3739⟩,⟨Z653,Z1540,Z2525,Z3949⟩,⟨Z917,(R u34 Z1813 34),Z2878,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4054 u29 29),(R u65 Z24 65),(R u65 Z24 65)⟩,Z936,(R u98 Z1829 98),Z2904⟩,⟨⟨Z307,(R Z4159 u57 57),Z307,Z307⟩,(R Z1176 u95 95),Z2041,Z3328⟩,⟨Z455,(R u82 Z1332 82),(R Z2247 u12 12),Z3761⟩,⟨Z659,Z1618,(R u34 (R u18 Z2557 18) 34),Z3956⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4074,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z983 18),Z1892,(R u62 Z2978 62)⟩,⟨Z331,Z1202,Z2093,Z3489⟩,⟨(R u76 Z543 76),(R (R Z1393 u95 95) u123 123),(R u125 Z2310 125),Z3831⟩,⟨(R Z719 u80 80),(R u34 (R u1 Z1668 1) 34),(R Z2644 u123 123),Z3976⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4100,(R u76 Z185 76),(R u76 Z185 76)⟩,(R Z1048 u29 29),(R u98 Z1944 98),Z3113⟩,⟨Z350,Z1227,(R u34 Z2134 34),Z3613⟩,⟨(R u76 Z595 76),Z1427,(R u62 (R u48 Z2345 48) 62),Z3883⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1739 98),Z2681,Z3998⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4129,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1109 82),(R (R Z2008 u111 111) u119 119),(R u62 Z3195 62)⟩,⟨(R Z405 u80 80),Z1287,(R Z2196 u59 59),Z3689⟩,⟨Z631,Z1500,(R u48 Z2446 48),Z3912⟩,⟨(R u18 (R Z900 u2 2) 18),Z1791,(R u125 Z2746 125),(R Z4034 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4059 u29 29),(R u65 Z28 65),(R u65 Z28 65)⟩,Z952,(R u98 Z1840 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z314,(R Z4165 u57 57),Z314,Z314⟩,(R (R Z1181 u95 95) u119 119),Z2053,Z3339⟩,⟨(R u76 Z498 76),(R (R Z1363 u31 31) u59 59),(R u76 Z2258 76),Z3773⟩,⟨Z667,(R (R Z1629 u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3961⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4080,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z999 82),Z1904,Z3001⟩,⟨Z335,Z1212,Z2102,Z3524⟩,⟨(R u76 Z547 76),Z1399,(R u125 Z2321 125),Z3858⟩,⟨(R Z723 u80 80),(R u98 (R u65 Z1694 65) 98),Z2652,Z3982⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4109,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1063,Z1958,(R (R Z3120 u123 123) u128 128)⟩,⟨Z378,Z1234,(R u98 Z2152 98),Z3619⟩,⟨(R u76 Z605 76),(R u76 Z1432 76),(R Z2377 u112 112),Z3896⟩,⟨(R u48 Z792 48),Z1751,Z2691,Z4007⟩⟩,⟨⟨⟨Z277,Z4143,Z277,Z277⟩,(R u82 Z1119 82),(R u48 Z2013 48),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨(R u1 Z421 1),(R u18 Z1297 18),Z2211,Z3706⟩,⟨Z645,(R u62 Z1516 62),(R (R u48 Z2456 48) u64 64),Z3916⟩,⟨(R u82 Z906 82),Z1796,(R u62 Z2767 62),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4063 u29 29),(R u65 Z32 65),(R u65 Z32 65)⟩,Z963,Z1854,Z2946⟩,⟨Z318,Z1189,(R Z2062 u112 112),Z3385⟩,⟨Z525,Z1369,(R Z2270 u112 112),Z3800⟩,⟨Z671,(R (R Z1653 u80 80) u95 95),(R (R Z2615 u55 55) u59 59),Z3966⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4089,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1009 82),(R u34 Z1917 34),Z3071⟩,⟨Z342,Z1216,Z2114,Z3545⟩,⟨Z554,Z1412,(R u48 Z2330 48),Z3866⟩,⟨(R Z747 u31 31),(R u34 Z1723 34),Z2656,Z3987⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4114,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1076,(R Z1979 u55 55),(R u127 (R u125 Z3161 125) 127)⟩,⟨Z389,Z1265,(R u98 Z2161 98),Z3637⟩,⟨(R (R u76 Z612 76) u80 80),Z1438,(R u63 (R u48 Z2388 48) 63),Z3901⟩,⟨(R u18 (R u1 Z833 1) 18),Z1765,Z2699,(R Z4011 u57 57)⟩⟩,⟨⟨⟨Z287,(R Z4148 u57 57),Z287,Z287⟩,Z1130,Z2021,Z3317⟩,⟨(R u65 Z437 65),(R u82 Z1316 82),(R (R Z2221 u111 111) u123 123),Z3726⟩,⟨Z650,Z1532,Z2488,(R Z3945 u29 29)⟩,⟨(R u82 Z912 82),(R u34 Z1802 34),(R Z2804 u126 126),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4069,(R u1 Z99 1),(R u1 Z99 1)⟩,Z970,Z1881,(R u125 Z2957 125)⟩,⟨Z323,Z1196,Z2077,Z3462⟩,⟨Z532,(R Z1388 u95 95),(R Z2297 u61 61),Z3823⟩,⟨Z707,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2630,Z3970⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4094,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1023,(R u98 Z1937 98),(R (R Z3093 u59 59) u64 64)⟩,⟨Z346,Z1223,(R u34 Z2119 34),Z3575⟩,⟨Z558,(R u76 Z1423 76),(R u62 Z2335 62),Z3875⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1732 98),Z2671,Z3992⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4125,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1089 18),Z1991,(R u127 (R u125 Z3165 125) 127)⟩,⟨(R Z400 u80 80),Z1277,Z2179,Z3680⟩,⟨(R (R u76 Z616 76) u80 80),(R u125 Z1480 125),(R u63 Z2398 63),Z3906⟩,⟨(R u82 (R u65 Z859 65) 82),Z1780,(R (R Z2724 u55 55) u61 61),Z4019⟩⟩,⟨⟨⟨Z300,Z4154,Z300,Z300⟩,(R (R Z1153 u31 31) u55 55),(R u48 Z2029 48),Z3323⟩,⟨(R u65 Z447 65),(R u82 Z1325 82),(R u48 Z2228 48),Z3756⟩,⟨Z654,(R Z1548 u126 126),Z2537,Z3950⟩,⟨Z922,(R u34 Z1814 34),(R (R Z2880 u55 55) u64 64),(R Z4050 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4055 u29 29),(R u65 Z25 65),(R u65 Z25 65)⟩,Z937,(R u98 Z1836 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z308,Z4160,Z308,Z308⟩,(R (R Z1177 u95 95) u119 119),Z2043,Z3333⟩,⟨(R u76 Z486 76),(R u82 Z1334 82),Z2252,Z3762⟩,⟨Z660,Z1620,(R u34 (R u18 Z2560 18) 34),Z3957⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4075,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z985 18),Z1893,(R Z2989 u57 57)⟩,⟨Z332,Z1205,Z2094,Z3493⟩,⟨(R u76 Z544 76),Z1394,Z2311,Z3848⟩,⟨(R Z720 u80 80),(R u34 (R u1 Z1669 1) 34),(R (R Z2645 u119 119) u123 123),Z3977⟩⟩,⟨⟨⟨Z186,Z4103,Z186,Z186⟩,Z1051,(R u98 Z1948 98),Z3117⟩,⟨Z351,Z1228,(R u98 Z2145 98),Z3614⟩,⟨(R u76 Z599 76),(R u76 Z1428 76),Z2362,Z3884⟩,⟨(R u48 Z781 48),(R u98 Z1742 98),Z2682,Z4003⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4130 u57 57),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1113 82),(R (R Z2009 u111 111) u119 119),(R u62 Z3196 62)⟩,⟨Z406,Z1288,Z2198,Z3697⟩,⟨Z633,(R u62 Z1513 62),(R u48 Z2448 48),Z3913⟩,⟨(R u82 Z901 82),Z1792,(R Z2749 u119 119),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4060 u29 29),(R u65 Z29 65),(R u65 Z29 65)⟩,Z960,(R u98 Z1841 98),(R (R Z2910 u119 119) u128 128)⟩,⟨Z315,Z1182,Z2056,Z3341⟩,⟨(R Z510 u66 66),(R (R Z1364 u31 31) u59 59),(R u76 Z2259 76),Z3787⟩,⟨Z668,(R (R Z1630 u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3962⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4082,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1000 82),Z1905,(R Z3012 u126 126)⟩,⟨Z336,Z1213,Z2103,Z3539⟩,⟨(R u76 Z548 76),Z1401,(R u125 Z2322 125),Z3860⟩,⟨Z724,(R u98 (R u65 Z1695 65) 98),Z2653,Z3984⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4110,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1065,Z1959,(R Z3121 u123 123)⟩,⟨Z380,(R (R Z1260 u29 29) u57 57),(R u98 Z2154 98),Z3620⟩,⟨(R u76 Z606 76),Z1433,(R (R Z2378 u112 112) u126 126),Z3897⟩,⟨(R u48 Z793 48),Z1752,Z2692,Z4008⟩⟩,⟨⟨⟨Z281,Z4144,Z281,Z281⟩,(R u82 Z1120 82),(R u48 Z2016 48),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨(R u1 Z423 1),(R u18 Z1299 18),(R (R Z2217 u111 111) u123 123),Z3719⟩,⟨Z646,Z1527,(R (R u48 Z2458 48) u64 64),Z3940⟩,⟨(R u82 Z907 82),Z1799,(R u62 Z2768 62),Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4065,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z964,Z1866,Z2948⟩,⟨Z319,Z1190,(R Z2063 u112 112),Z3397⟩,⟨Z528,Z1370,Z2276,Z3803⟩,⟨Z702,(R (R Z1654 u95 95) u128 128),(R (R Z2616 u55 55) u59 59),Z3967⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4090,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1011 82),(R u34 Z1922 34),Z3085⟩,⟨Z343,Z1217,Z2115,Z3546⟩,⟨Z555,(R Z1415 u12 12),(R u48 Z2331 48),Z3868⟩,⟨(R Z748 u31 31),(R u34 (R Z1729 u2 2) 34),Z2664,Z3988⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4117,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1081 18),(R Z1982 u55 55),(R u127 (R u125 Z3162 125) 127)⟩,⟨Z391,Z1267,(R u98 Z2163 98),Z3639⟩,⟨(R (R u76 Z613 76) u80 80),(R u76 Z1439 76),(R u63 (R u48 Z2390 48) 63),(R Z3902 u29 29)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1768,Z2710,(R Z4012 u57 57)⟩⟩,⟨⟨⟨Z288,Z4149,Z288,Z288⟩,Z1135,(R u48 Z2025 48),Z3318⟩,⟨(R u65 Z440 65),(R u82 Z1319 82),(R (R Z2222 u111 111) u123 123),Z3733⟩,⟨Z651,Z1534,(R Z2512 u57 57),Z3946⟩,⟨(R u82 Z914 82),(R u34 Z1810 34),Z2859,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4071,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z971 18),Z1882,(R Z2962 u123 123)⟩,⟨Z328,Z1197,(R Z2088 u57 57),Z3465⟩,⟨(R u76 Z539 76),(R (R Z1389 u95 95) u123 123),(R Z2299 u61 61),Z3826⟩,⟨Z714,Z1659,Z2636,Z3971⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4096,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1027,(R u98 Z1938 98),(R (R Z3094 u59 59) u64 64)⟩,⟨Z347,Z1224,(R u34 Z2125 34),Z3579⟩,⟨Z564,Z1424,(R u62 Z2339 62),Z3880⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1735 98),Z2678,Z3994⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4126,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1094 18),Z1997,(R u127 (R u125 Z3166 125) 127)⟩,⟨(R Z401 u80 80),Z1282,(R Z2191 u59 59),Z3683⟩,⟨(R (R u76 Z617 76) u80 80),(R u125 Z1483 125),(R u63 Z2399 63),Z3907⟩,⟨(R u82 (R u65 Z862 65) 82),Z1781,(R (R Z2726 u55 55) u61 61),Z4021⟩⟩,⟨⟨⟨Z302,(R Z4155 u57 57),Z302,Z302⟩,(R (R Z1154 u31 31) u55 55),(R u48 Z2031 48),Z3324⟩,⟨(R u65 Z449 65),(R u82 Z1328 82),(R u48 Z2229 48),Z3758⟩,⟨Z656,(R Z1551 u126 126),Z2538,Z3951⟩,⟨Z924,(R u98 Z1826 98),(R (R Z2881 u55 55) u64 64),(R Z4051 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4057 u29 29),(R u65 Z26 65),(R u65 Z26 65)⟩,Z948,(R u98 Z1837 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z309,(R Z4162 u57 57),Z309,Z309⟩,(R (R Z1179 u95 95) u119 119),Z2044,Z3335⟩,⟨Z491,Z1337,(R u76 Z2253 76),Z3763⟩,⟨Z663,Z1623,(R u34 (R u18 Z2561 18) 34),(R Z3958 u57 57)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4076 u57 57),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z997 82),Z1894,Z2994⟩,⟨Z333,Z1210,Z2096,Z3495⟩,⟨(R u76 Z545 76),Z1395,(R u125 Z2319 125),Z3849⟩,⟨(R Z721 u80 80),(R u98 (R u65 Z1689 65) 98),(R (R Z2646 u119 119) u123 123),(R Z3978 u57 57)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4104,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1052,(R u98 Z1949 98),(R (R Z3118 u123 123) u128 128)⟩,⟨Z353,Z1230,(R u98 Z2148 98),Z3617⟩,⟨(R u76 Z600 76),Z1429,Z2364,Z3885⟩,⟨(R u48 Z786 48),(R u98 (R Z1745 u66 66) 98),Z2683,Z4004⟩⟩,⟨⟨⟨Z244,Z4131,Z244,Z244⟩,(R u82 Z1114 82),(R (R Z2010 u111 111) u119 119),(R u62 Z3197 62)⟩,⟨(R u1 Z417 1),(R u18 Z1290 18),Z2200,Z3703⟩,⟨(R Z639 u29 29),Z1514,(R u48 Z2450 48),Z3914⟩,⟨(R u82 Z902 82),Z1794,Z2753,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4061 u29 29),(R u65 Z30 65),(R u65 Z30 65)⟩,Z961,Z1850,(R Z2911 u128 128)⟩,⟨Z316,Z1184,(R Z2059 u112 112),Z3357⟩,⟨Z512,(R (R Z1366 u31 31) u59 59),(R u76 Z2265 76),Z3789⟩,⟨Z669,(R (R Z1631 u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),Z3964⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4083,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1007 82),(R u34 Z1906 34),(R Z3016 u126 126)⟩,⟨Z340,Z1214,Z2106,Z3540⟩,⟨Z550,Z1403,(R Z2324 u111 111),Z3861⟩,⟨Z726,(R u34 Z1719 34),Z2654,(R Z3985 u29 29)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4111 u57 57),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1071,Z1962,(R (R Z3122 u123 123) u128 128)⟩,⟨Z382,Z1262,(R u98 Z2157 98),Z3632⟩,⟨(R u76 Z607 76),(R u76 Z1436 76),(R (R Z2379 u112 112) u126 126),Z3899⟩,⟨(R u48 Z797 48),Z1763,Z2696,Z4009⟩⟩,⟨⟨⟨Z282,Z4146,Z282,Z282⟩,Z1126,(R u48 Z2019 48),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨(R u1 Z424 1),(R u18 Z1303 18),(R Z2218 u111 111),Z3722⟩,⟨Z647,Z1528,(R (R u48 Z2459 48) u64 64),Z3942⟩,⟨(R u82 Z909 82),(R u34 Z1800 34),Z2795,Z4043⟩⟩⟩,⟨⟨⟨⟨Z88,Z4066,Z88,Z88⟩,Z966,Z1867,(R u125 Z2955 125)⟩,⟨Z320,Z1191,Z2064,Z3445⟩,⟨Z529,Z1375,Z2283,Z3806⟩,⟨Z703,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z2619 u55 55) u59 59),Z3968⟩⟩,⟨⟨⟨Z139,Z4092,Z139,Z139⟩,(R u82 Z1012 82),(R u98 Z1932 98),Z3091⟩,⟨Z344,Z1218,Z2116,Z3559⟩,⟨Z556,(R Z1418 u12 12),(R u62 (R u48 Z2332 48) 62),Z3873⟩,⟨(R Z749 u31 31),(R u98 Z1730 98),Z2665,Z3990⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4120,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1082 18),(R Z1983 u55 55),(R u127 (R u125 Z3163 125) 127)⟩,⟨Z395,Z1273,Z2170,Z3641⟩,⟨(R (R u76 Z614 76) u80 80),(R u76 Z1440 76),(R u63 (R u48 Z2392 48) 63),Z3903⟩,⟨(R u18 (R u1 Z838 1) 18),Z1777,Z2719,Z4014⟩⟩,⟨⟨⟨Z293,Z4150,Z293,Z293⟩,Z1141,(R u48 Z2026 48),Z3319⟩,⟨(R u65 Z443 65),(R u82 Z1322 82),Z2223,Z3735⟩,⟨Z652,Z1538,(R Z2513 u57 57),Z3948⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1811 34),Z2875,(R Z4047 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4072,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z972 18),Z1887,Z2965⟩,⟨Z329,Z1199,(R Z2089 u57 57),Z3467⟩,⟨(R u76 Z541 76),(R (R Z1390 u95 95) u123 123),(R Z2300 u61 61),Z3829⟩,⟨Z716,(R u34 (R u1 Z1663 1) 34),(R (R Z2641 u119 119) u123 123),Z3974⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4097 u57 57),(R u76 Z176 76),(R u76 Z176 76)⟩,Z1039,(R u98 Z1942 98),(R (R Z3096 u59 59) u64 64)⟩,⟨Z348,Z1225,(R u34 Z2128 34),Z3585⟩,⟨(R u76 Z593 76),Z1425,(R u62 (R u48 Z2341 48) 62),Z3881⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1736 98),Z2679,Z3996⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4127,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1103 82),(R (R Z2005 u111 111) u119 119),(R (R u125 Z3175 125) u126 126)⟩,⟨(R Z403 u80 80),Z1285,(R Z2193 u59 59),Z3684⟩,⟨Z618,(R u125 Z1493 125),(R u63 Z2401 63),Z3908⟩,⟨(R u82 (R u65 Z864 65) 82),Z1789,(R u125 Z2735 125),Z4024⟩⟩,⟨⟨⟨Z304,Z4156,Z304,Z304⟩,(R (R Z1155 u31 31) u55 55),Z2034,Z3325⟩,⟨(R u65 Z450 65),(R u82 Z1329 82),(R u48 Z2235 48),Z3759⟩,⟨Z657,Z1606,Z2539,Z3954⟩,⟨Z926,(R u98 Z1827 98),(R (R Z2883 u55 55) u64 64),(R Z4052 u29 29)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
