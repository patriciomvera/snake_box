import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2048908 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 737310) (lf 90119) (lf 90119)) (lf 10994466657705893576714) (lf 14027399305) (lf 139104664576213)) (node (node (lf 17043571204107) (lf 12482797626) (lf 17043571204107) (lf 17043571204107)) (lf 106114751783057) (lf 1744981) (lf 3375385)) (node (node (lf 47830836371463) (lf 16913309820) (lf 47830836371463) (lf 47830836371463)) (lf 101167352135846) (lf 68725718556701) (lf 3244369)) (node (lf 106113677893777) (lf 139100906021021) (lf 15906463915) (lf 3506557))) (node (node (node (lf 1543626759) (lf 12886237248) (lf 1543626759) (lf 1543626759)) (lf 7315234859) (lf 7315628109) (lf 1693419988130136120)) (node (node (lf 97317584773263) (lf 15369502784) (lf 97317584773263) (lf 97317584773263)) (lf 1466419) (lf 16443449557) (lf 3227941)) (node (lf 50029859659795) (lf 106115288719541) (lf 16309346531) (lf 3342685)) (node (lf 1482915) (lf 1441187618913452064) (lf 139104396091565) (lf 126453501706256))) (node (node (node (lf 40133852274697) (lf 16643981347) (lf 40133852274697) (lf 40133852274697)) (lf 1433647) (lf 1663175) (lf 1711436585662906428)) (node (node (lf 5570224147) (lf 786518) (lf 5570224147) (lf 5570224147)) (lf 133602945163411) (lf 66526963769431) (lf 3359031)) (node (lf 121506840682645) (lf 11584825526706189451290) (lf 13208337187768711561254) (lf 3342697)) (node (lf 127005338443943) (lf 630851) (lf 132507057856689) (lf 786456))) (node (node (node (lf 10403045515) (lf 136351119769646) (lf 10403045515) (lf 10403045515)) (lf 1450033) (lf 16174948497) (lf 3293443)) (node (node (lf 46731190542357) (lf 827488) (lf 46731190542357) (lf 46731190542357)) (lf 12148170901) (lf 12765561280206010400794) (lf 3506497)) (node (lf 35736342749213) (lf 68723570860085) (lf 108807456308923179341512744) (lf 3277173)) (node (lf 7046832169) (lf 13490512007) (lf 134156727894226) (lf 10469720092)))) (node (node (node (node (lf 9518817198302440800262) (lf 15435874334) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102815948431499) (lf 1663051) (lf 139104933028021)) (node (node (lf 25840603750407) (lf 12483076154) (lf 25840603750407) (lf 25840603750407)) (lf 132504104607917) (lf 5704933397) (lf 3244315)) (node (node (lf 12215050374) (lf 138553901154406) (lf 12215050374) (lf 12215050374)) (lf 1515577) (lf 139103053717661) (lf 3408215)) (node (lf 12886220944) (lf 139101174472877) (lf 129757540335786) (lf 9663922192))) (node (node (node (lf 4764917767) (lf 1335382) (lf 4764917767) (lf 4764917767)) (lf 7315234829) (lf 15906480331) (lf 136905641238713)) (node (node (lf 7674566190327676371080) (lf 136352327729216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 63225610002451) (lf 16443416725) (lf 3162407)) (node (lf 85232590957988797898440714) (lf 136901614297257) (lf 893029) (lf 3440993)) (node (lf 1482925) (lf 106115557105825) (lf 925743) (lf 138548129792016))) (node (node (node (lf 109962438246537) (lf 100067235512366) (lf 109962438246537) (lf 109962438246537)) (lf 3154468903) (lf 114362766901390) (lf 139104127525053)) (node (node (lf 10134659219) (lf 16107044950) (lf 10134659219) (lf 10134659219)) (lf 8929061900174174208146) (lf 66526426882073) (lf 3522871)) (node (lf 6936696433977169445004) (lf 1414162721943142426) (lf 127008828350631) (lf 3162479)) (node (lf 100617059360903) (lf 1679561) (lf 1085497268139327664) (lf 16107044888))) (node (node (node (lf 13624369291) (lf 12214362166) (lf 13624369291) (lf 13624369291)) (lf 62126769446959) (lf 1728595) (lf 3482023)) (node (node (lf 116560313360530) (lf 16241279072) (lf 116560313360530) (lf 116560313360530)) (lf 16443187381) (lf 1810525) (lf 3195205)) (node (lf 53328528793625) (lf 68723839311925) (lf 136904835915977) (lf 3375481)) (node (lf 12416524455) (lf 5436416071) (lf 2007157) (lf 131951865233436)))) (node (node (node (node (lf 1204363) (lf 16912449566) (lf 1204363) (lf 1204363)) (lf 12550791339) (lf 1679437) (lf 9298276040563618513076)) (node (node (lf 96216999387271) (lf 133053390143546) (lf 96216999387271) (lf 96216999387271)) (lf 132503030800529) (lf 7852499029) (lf 3359007)) (node (node (lf 84628054252200188107210760) (lf 136355683172466) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524279136297) (lf 53332555800657) (lf 3539287)) (node (lf 811043) (lf 7084401006900703232156) (lf 13429734148748914294828) (lf 100065222246416))) (node (node (node (lf 11208351879) (lf 1335392) (lf 11208351879) (lf 11208351879)) (lf 15906218155) (lf 14027432077) (lf 136905574121656)) (node (node (lf 7674638256168252833928) (lf 786499) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816619602099) (lf 1540279456911474710) (lf 3309867)) (node (lf 102264984453258) (lf 1116998273120780468) (lf 1941733) (lf 3539297)) (node (lf 1368103) (lf 106115490054304) (lf 7584194665) (lf 1335320))) (node (node (node (lf 1812062219) (lf 11677646894) (lf 1812062219) (lf 1812062219)) (lf 97318524510375) (lf 62128917192777) (lf 139104060407996)) (node (node (lf 12013723795) (lf 786522) (lf 12013723795) (lf 12013723795)) (lf 3557187605) (lf 66526963769369) (lf 3506491)) (node (lf 8117414155484147122316) (lf 103366643826842) (lf 127558852591782) (lf 3457393)) (node (lf 6715398561535624495238) (lf 1876173) (lf 64329148424243) (lf 10469228572))) (node (node (node (lf 9887797121270329483274) (lf 12214640694) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 62126769446953) (lf 50033618214931) (lf 3260681)) (node (node (lf 17044108140551) (lf 15436914790) (lf 17044108140551) (lf 17044108140551)) (lf 1499191) (lf 53332555816989) (lf 3342661)) (node (lf 35736342732825) (lf 106115557187765) (lf 132506789159081) (lf 3506553)) (node (lf 11879653513) (lf 5436416009) (lf 68727597867093) (lf 286750)))) (node (node (node (node (lf 1105927) (lf 12215148598) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 5167996941) (lf 2039929)) (node (node (lf 11745222791) (lf 12885606464) (lf 11745222791) (lf 11745222791)) (lf 8855234388183685070992) (lf 14832804051) (lf 3490079)) (node (lf 50029859676187) (lf 35737953443865) (lf 1585320401323032608) (lf 3490139)) (node (lf 1859747) (lf 9298010295745849426076) (lf 16980484301) (lf 9664380944))) (node (node (node (lf 13356032135) (lf 16107044899) (lf 13356032135) (lf 13356032135)) (lf 12684992653) (lf 1712331) (lf 2072701)) (node (node (lf 3422724115) (lf 16241279043) (lf 3422724115) (lf 3422724115)) (lf 133603213615283) (lf 53332287348821) (lf 3162419)) (node (lf 85837127663781805736280076) (lf 1531963) (lf 7047274567) (lf 3457383)) (node (lf 56628540203047) (lf 614467) (lf 7584161841) (lf 12885426200))) (node (node (node (lf 5033517067) (lf 15369355310) (lf 5033517067) (lf 5033517067)) (lf 96768768688294) (lf 16174948557) (lf 3195139)) (node (node (lf 14161436819) (lf 16107044954) (lf 14161436819) (lf 14161436819)) (lf 7852236853) (lf 16644776136) (lf 3375425)) (node (lf 1288047087694561294) (lf 35738222026805) (lf 66527500755017) (lf 3424627)) (node (lf 1384489) (lf 56630687899719) (lf 1666395090623021106) (lf 102265050841116))) (node (node (node (lf 112710479126669) (lf 133053121708086) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849709) (lf 133604958691475) (lf 3178773)) (node (node (lf 47832447000599) (lf 16242221170) (lf 47832447000599) (lf 47832447000599)) (lf 1396146124410372118) (lf 68725718605853) (lf 3342663)) (node (lf 53330676293661) (lf 103916399665309) (lf 9150634525732254580904) (lf 3375485)) (node (lf 15637749897) (lf 14564270279) (lf 112434676557187076642734132) (lf 12482723870))))) (node (node (node (node (node (lf 155655) (lf 786462) (lf 155655) (lf 155655)) (lf 102816082665643) (lf 15638143177) (lf 139104664576181)) (node (node (lf 17043571204103) (lf 12482953274) (lf 17043571204103) (lf 17043571204103)) (lf 132504104607919) (lf 5973385299) (lf 3424537)) (node (node (lf 47832447049751) (lf 131956831289446) (lf 47832447049751) (lf 47832447049751)) (lf 101167352135830) (lf 68725718491165) (lf 3162451)) (node (lf 10805805200) (lf 106115557138589) (lf 15235375275) (lf 3539325))) (node (node (node (lf 2617368583) (lf 548899) (lf 2617368583) (lf 2617368583)) (lf 4094042157) (lf 7315496973) (lf 1693419987324829752)) (node (node (lf 114910844559501) (lf 126456722931776) (lf 114910844559501) (lf 114910844559501)) (lf 32439284441139) (lf 14564368533) (lf 3260709)) (node (lf 32437673615371) (lf 136901614297269) (lf 1089997568963535010) (lf 3318163)) (node (lf 1417385) (lf 1441187618913386528) (lf 132507057627309) (lf 131951059927056))) (node (node (node (lf 40134926016521) (lf 16644333688) (lf 40134926016521) (lf 40134926016521)) (lf 3288719403) (lf 13624729743) (lf 1711436585126035516)) (node (node (lf 3422773267) (lf 827478) (lf 3422773267) (lf 3422773267)) (lf 133603213598867) (lf 53332287348761) (lf 3408183)) (node (lf 103914654638221) (lf 1414163272303001642) (lf 128108608643271) (lf 3244397)) (node (lf 100616656707719) (lf 696387) (lf 132507057660081) (lf 827416))) (node (node (node (lf 11476787339) (lf 138550143057966) (lf 11476787339) (lf 11476787339)) (lf 35737416622125) (lf 132505178579089) (lf 3326211)) (node (node (lf 10182981059645553156114) (lf 1876064) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 16443154611) (lf 1558296054712647706) (lf 3522881)) (node (lf 53328528793629) (lf 33539064438813) (lf 136905372803303) (lf 3309941)) (node (lf 7046766601) (lf 15503777927) (lf 134156727894194) (lf 10469769244)))) (node (node (node (node (lf 1138823) (lf 16107044894) (lf 1138823) (lf 1138823)) (lf 12550774955) (lf 1486229663507824650) (lf 136905641074869)) (node (node (lf 9961448974183116652550) (lf 15369453626) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 132503030833297) (lf 6241853525) (lf 3391773)) (node (node (lf 48932092846103) (lf 133057014022256) (lf 48932092846103) (lf 48932092846103)) (lf 35737953558553) (lf 139103053652125) (lf 3424599)) (node (lf 319523) (lf 139101174472861) (lf 15839346858) (lf 9663963152))) (node (node (node (lf 4765048839) (lf 737315) (lf 4765048839) (lf 4765048839)) (lf 11879686315) (lf 13758980237) (lf 136905641107641)) (node (node (lf 7674638247921714299016) (lf 138551351017536) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 92484965266054652776169490) (lf 9003002018649834406036) (lf 3211559)) (node (lf 102814874558611) (lf 136902151184565) (lf 958565) (lf 3473761)) (node (lf 1876141) (lf 106115288670369) (lf 843823) (lf 10469212184))) (node (node (node (lf 1138699) (lf 102266258800686) (lf 1138699) (lf 1138699)) (lf 3154468879) (lf 1712209) (lf 139104597410012)) (node (node (lf 10403094675) (lf 16241279062) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 53332287332377) (lf 3359035)) (node (lf 8117288054694580748428) (lf 103916399648939) (lf 127558852821190) (lf 3244399)) (node (lf 127005875364007) (lf 1745097) (lf 132506990543024) (lf 16241279000))) (node (node (node (lf 13624500363) (lf 12214517814) (lf 13624500363) (lf 13624500363)) (lf 62125695688721) (lf 50033618231379) (lf 3514795)) (node (node (lf 1237015) (lf 16643981408) (lf 1237015) (lf 1237015)) (lf 16443220149) (lf 53332555817045) (lf 3227973)) (node (lf 35736342749201) (lf 68723839311917) (lf 136904835915945) (lf 3408249)) (node (lf 11342766217) (lf 7047028807) (lf 68727597867123) (lf 133051376877596)))) (node (node (node (node (lf 1335435) (lf 11677319203) (lf 1335435) (lf 1335435)) (lf 11745452171) (lf 5436448843) (lf 9150688575524852891828)) (node (node (lf 9731956871) (lf 136351925076026) (lf 9731956871) (lf 9731956871)) (lf 132504104607889) (lf 6241820693) (lf 3408159)) (node (node (lf 84628054252200188107194376) (lf 138554706460786) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524279136281) (lf 53332555800609) (lf 3359067)) (node (lf 1368227) (lf 9298023808194401697964) (lf 16980517101) (lf 102264245534736))) (node (node (node (lf 13355835527) (lf 1876131) (lf 13355835527) (lf 13355835527)) (lf 12685025453) (lf 15906611405) (lf 136905573990584)) (node (node (lf 1204243) (lf 827459) (lf 1204243) (lf 1204243)) (lf 100617462112403) (lf 1540279456911376406) (lf 3326251)) (node (lf 1286173) (lf 1116994424628740264) (lf 2007269) (lf 3162467)) (node (lf 30239724216359) (lf 106115489988768) (lf 7584194641) (lf 11677319192))) (node (node (node (lf 2885804043) (lf 11677679662) (lf 2885804043) (lf 2885804043)) (lf 97318524510351) (lf 53331750363153) (lf 1139544861982818492)) (node (node (lf 14161207443) (lf 827482) (lf 14161207443) (lf 14161207443)) (lf 7852171315) (lf 136354006204616) (lf 3522875)) (node (lf 8117414157133615890572) (lf 103366643761306) (lf 127008761233574) (lf 3482023)) (node (lf 8486322024707362447522) (lf 1876181) (lf 1666395641519816786) (lf 10940022812))) (node (node (node (lf 86321394720907) (lf 15369420854) (lf 86321394720907) (lf 86321394720907)) (lf 62126769446929) (lf 102157552558725185994768402) (lf 3244301)) (node (node (lf 30238650343447) (lf 16107044965) (lf 30238650343447) (lf 30238650343447)) (lf 1396146674501828646) (lf 68725718605909) (lf 3162439)) (node (lf 53328528777241) (lf 106115557187757) (lf 136904835670185) (lf 3539321)) (node (lf 15637815465) (lf 7047159881) (lf 68727597867061) (lf 1335326)))) (node (node (node (node (lf 1006706695) (lf 12482723875) (lf 1006706695) (lf 1006706695)) (lf 3288703019) (lf 6241787981) (lf 66528305946681)) (node (node (lf 1187857) (lf 12885639232) (lf 1187857) (lf 1187857)) (lf 8855301943827497320592) (lf 16443416787) (lf 3522847)) (node (lf 50029725442067) (lf 66524816023593) (lf 1585320401054597152) (lf 3539291)) (node (lf 434217) (lf 9298023808193998979228) (lf 16980484269) (lf 9664413712))) (node (node (node (lf 7305658333200028598407) (lf 16107462768) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906349229) (lf 14027415695) (lf 68727329235005)) (node (node (lf 5570207763) (lf 16643981379) (lf 5570207763) (lf 5570207763)) (lf 133602810945683) (lf 66526426882133) (lf 3277107)) (node (lf 103914654638235) (lf 33539064487979) (lf 7047274535) (lf 3178857)) (node (lf 88858040197222780681601030) (lf 680003) (lf 7583965233) (lf 548888))) (node (node (node (lf 10403029131) (lf 126455514972206) (lf 10403029131) (lf 10403029131)) (lf 96768768688270) (lf 14027432081) (lf 3227907)) (node (node (lf 7748434236364146507923) (lf 16241279066) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7852171285) (lf 51133398278171) (lf 3408193)) (node (lf 1288046537603203086) (lf 35738222026797) (lf 66527500754985) (lf 3506547)) (node (lf 3288670247) (lf 56630687883271) (lf 134706483716307) (lf 105563585773596))) (node (node (node (lf 918828891648401546) (lf 136351656640566) (lf 918828891648401546) (lf 918828891648401546)) (lf 106114751783081) (lf 16242082003) (lf 3277077)) (node (node (lf 30238650327059) (lf 16643981413) (lf 30238650327059) (lf 30238650327059)) (lf 101717107957927) (lf 68725987057749) (lf 3162443)) (node (lf 53328528744465) (lf 139100906021045) (lf 9150666052578913616040) (lf 3391869)) (node (lf 8560118009301034123400) (lf 15638012103) (lf 139104933028083) (lf 12885426206))))) (node (node (node (node (node (lf 548871) (lf 827422) (lf 548871) (lf 548871)) (lf 96218878664843) (lf 14564270217) (lf 134706483601589)) (node (node (lf 25840603766799) (lf 12482986042) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849681) (lf 6241820755) (lf 3490073)) (node (node (lf 10134634630) (lf 133056342933606) (lf 10134634630) (lf 10134634630)) (lf 101167352037526) (lf 105181121517887267174711324) (lf 3342675)) (node (lf 12886220956) (lf 139101174472885) (lf 15839543498) (lf 3383707))) (node (node (node (lf 4764852231) (lf 1335363) (lf 4764852231) (lf 4764852231)) (lf 7315267629) (lf 14027432139) (lf 13872496542763149099064)) (node (node (lf 114910844690577) (lf 131954281152576) (lf 114910844690577) (lf 114910844690577)) (lf 32439284424723) (lf 16443482325) (lf 3309861)) (node (lf 50029859659787) (lf 106115288719529) (lf 827491) (lf 3375457)) (node (lf 1482921) (lf 1441187618644951072) (lf 9298240007367613317292) (lf 133050571571216))) (node (node (node (lf 9740205152083120300038) (lf 16912449571) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3288719399) (lf 1663119) (lf 139104664527069)) (node (node (lf 5570256915) (lf 1876054) (lf 5570256915) (lf 5570256915)) (lf 6863008549520194945170) (lf 66526426882121) (lf 3424567)) (node (lf 121508719763613) (lf 1414163272303001626) (lf 128108608643239) (lf 3309933)) (node (lf 127005875314855) (lf 630857) (lf 132506990739664) (lf 1875992))) (node (node (node (lf 13624270987) (lf 102266795671606) (lf 13624270987) (lf 13624270987)) (lf 35737416622121) (lf 132505178546321) (lf 3350935)) (node (node (lf 99516339626131) (lf 15435874400) (lf 99516339626131) (lf 99516339626131)) (lf 12685090997) (lf 1558296054712582170) (lf 3547567)) (node (lf 18144022437905) (lf 68723570860077) (lf 132506789404873) (lf 3342709)) (node (lf 89464347826477860678582280) (lf 126457260597382) (lf 134156727763122) (lf 15369207836)))) (node (node (node (node (lf 1204359) (lf 16241279006) (lf 1204359) (lf 1204359)) (lf 11611234443) (lf 1679563) (lf 139104664330421)) (node (node (lf 96216999387275) (lf 126456320278586) (lf 96216999387275) (lf 96216999387275)) (lf 106114751733905) (lf 7852466261) (lf 3490077)) (node (node (lf 84628054144109948558278664) (lf 136355548954736) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 66524816023607) (lf 138553297895628) (lf 3473751)) (node (lf 352291) (lf 139100905971869) (lf 15168258218) (lf 10939924496))) (node (node (node (lf 10134560903) (lf 1335386) (lf 10134560903) (lf 10134560903)) (lf 12684992683) (lf 14832771277) (lf 136904835801273)) (node (node (lf 7674638256168252850316) (lf 704579) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 92487031301390908245950482) (lf 48934106587159) (lf 3457321)) (node (lf 102814874558603) (lf 136902151184553) (lf 1876195) (lf 3490145)) (node (lf 1876149) (lf 869298094524989600) (lf 201218144911406) (lf 245784))) (node (node (node (lf 1006739467) (lf 105564793733166) (lf 1006739467) (lf 1006739467)) (lf 3154436111) (lf 62128917192781) (lf 139104597409980)) (node (node (lf 14161191059) (lf 16643981398) (lf 14161191059) (lf 14161191059)) (lf 3825639475) (lf 66526963769417) (lf 3391803)) (node (lf 8117414157133615939732) (lf 103916399648923) (lf 127558852821158) (lf 3285391)) (node (lf 127005338427527) (lf 1876169) (lf 132506722107568) (lf 16643981336))) (node (node (node (lf 7453250302387237781643) (lf 12214550582) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62126769446957) (lf 63228026200147) (lf 3547567)) (node (node (lf 17044108140563) (lf 16912449632) (lf 17044108140563) (lf 17044108140563)) (lf 16443154581) (lf 53332555817037) (lf 3260741)) (node (lf 53328528793617) (lf 68723839311901) (lf 136905372803273) (lf 3424633)) (node (lf 15637749927) (lf 5973352521) (lf 66528306159701) (lf 136349911810076)))) (node (node (node (node (lf 1335443) (lf 11678277678) (lf 1335443) (lf 1335443)) (lf 12550758539) (lf 6241755211) (lf 9298262528114529304756)) (node (node (lf 11745239183) (lf 138550948364346) (lf 11745239183) (lf 11745239183)) (lf 7084346957107568115856) (lf 7852433429) (lf 3440927)) (node (node (lf 1269787) (lf 138555109113976) (lf 1269787) (lf 1269787)) (lf 35737953542169) (lf 1585320401323098192) (lf 3391835)) (node (lf 1400995) (lf 9298023808194401697948) (lf 16175177933) (lf 105562780467216))) (node (node (node (lf 11208417415) (lf 15435874339) (lf 11208417415) (lf 11208417415)) (lf 11879686285) (lf 15906480269) (lf 136904768684216)) (node (node (lf 1543675923) (lf 15435874371) (lf 1543675923) (lf 1543675923)) (lf 133602945179827) (lf 1540278906820018198) (lf 3440943)) (node (lf 33537319477275) (lf 1116998273120780456) (lf 1892455) (lf 3309923)) (node (lf 56628540153895) (lf 106115221553312) (lf 7584194609) (lf 12214255640))) (node (node (node (lf 5033287691) (lf 11677728814) (lf 5033287691) (lf 5033287691)) (lf 97318524477583) (lf 62128917192721) (lf 3162371)) (node (node (lf 12013756563) (lf 1876058) (lf 12013756563) (lf 12013756563)) (lf 7852204085) (lf 14564360392) (lf 3277117)) (node (lf 1288047087694594070) (lf 102816283967642) (lf 1908841) (lf 3359091)) (node (lf 8486285992611741450374) (lf 125358554317000) (lf 1666395641519816754) (lf 95667980976156))) (node (node (node (lf 95117487743115) (lf 126456051843126) (lf 95117487743115) (lf 95117487743115)) (lf 106114751783085) (lf 102158438002440724053245970) (lf 3211535)) (node (node (lf 47830836387863) (lf 16108003440) (lf 47830836387863) (lf 47830836387863)) (lf 1396146674501828630) (lf 68725718605901) (lf 3211591)) (node (lf 35736342732817) (lf 106115557187741) (lf 9150666052579048063144) (lf 3187075)) (node (lf 12416524425) (lf 7047028745) (lf 112434528969722038816768052) (lf 11677319198)))) (node (node (node (node (lf 2617319431) (lf 12483584058) (lf 2617319431) (lf 2617319431)) (lf 4094009387) (lf 7315529805) (lf 1693419988130267224)) (node (node (lf 44533509398543) (lf 12885688384) (lf 44533509398543) (lf 44533509398543)) (lf 8855301943827497287824) (lf 14295916693) (lf 3178789)) (node (lf 50031738724379) (lf 66524816023577) (lf 1859683) (lf 3244381)) (node (lf 10773348927599370633250) (lf 1581121) (lf 15906480301) (lf 9664462864))) (node (node (node (lf 13745036271623) (lf 16241279011) (lf 13745036271623) (lf 13745036271623)) (lf 15906218125) (lf 1712327) (lf 1711436585663037532)) (node (node (lf 1812127763) (lf 16912449603) (lf 1812127763) (lf 1812127763)) (lf 102816619585683) (lf 48934106603545) (lf 3309875)) (node (lf 121506840682651) (lf 33539064487963) (lf 6913024071) (lf 3211625)) (node (lf 88859811084653856798556166) (lf 811075) (lf 13577312604388730732592) (lf 704536))) (node (node (node (lf 11476770955) (lf 131953073193006) (lf 11476770955) (lf 11476770955)) (lf 96768768655502) (lf 16174948553) (lf 3260675)) (node (node (lf 1220629) (lf 16643981402) (lf 1220629) (lf 1220629)) (lf 12416622771) (lf 51133398212635) (lf 3440961)) (node (lf 1318945) (lf 35738222026781) (lf 66528037642313) (lf 3539315)) (node (lf 3825606697) (lf 12027736542807803314182) (lf 134706483716275) (lf 10469531676))) (node (node (node (lf 918828892453707914) (lf 138550679928886) (lf 918828892453707914) (lf 918828892453707914)) (lf 97318524493969) (lf 14228807826) (lf 3293461)) (node (node (lf 47830836371475) (lf 16644874360) (lf 47830836371475) (lf 47830836371475)) (lf 101717107957911) (lf 68725987057741) (lf 3260747)) (node (lf 53330676293657) (lf 103916399599773) (lf 15906660555) (lf 3416479)) (node (lf 1400875) (lf 14564335817) (lf 136905641320661) (lf 548894))))) (node (node (node (node (node (lf 548875) (lf 1875998) (lf 548875) (lf 548875)) (lf 11745468587) (lf 15638012041) (lf 139104933028053)) (node (node (lf 25840603750411) (lf 12483035194) (lf 25840603750411) (lf 25840603750411)) (lf 106114751766673) (lf 7852433491) (lf 3522841)) (node (node (lf 12215050386) (lf 136354877866086) (lf 12215050386) (lf 12215050386)) (lf 100617260679318) (lf 105181121531399715324264476) (lf 3359063)) (node (lf 105563922071696) (lf 106115557073053) (lf 15839543466) (lf 9663873040))) (node (node (node (lf 2617434119) (lf 704547) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 14832738507) (lf 136905641238745)) (node (node (lf 6493974569610265067656) (lf 133053792796736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 63225878470707) (lf 14832803989) (lf 3326245)) (node (lf 50031738740763) (lf 136902151184567) (lf 860261) (lf 3408225)) (node (lf 1876137) (lf 106115557171377) (lf 925799) (lf 136349106503696))) (node (node (node (lf 109962438189190) (lf 16912769148) (lf 109962438189190) (lf 109962438189190)) (lf 3288719375) (lf 1630351) (lf 139104664527037)) (node (node (lf 5570453523) (lf 15435874390) (lf 5570453523) (lf 5570453523)) (lf 8929043885775664726162) (lf 48934106505241) (lf 3506487)) (node (lf 121508719730829) (lf 1414163272302936090) (lf 128108608413863) (lf 3342701)) (node (lf 127004935774343) (lf 11953940565911115726914) (lf 132506990739632) (lf 15435874328))) (node (node (node (lf 11476885643) (lf 105565330604086) (lf 11476885643) (lf 11476885643)) (lf 35737416622097) (lf 1080978823225868432) (lf 3449251)) (node (node (lf 116558702747794) (lf 16107044960) (lf 116558702747794) (lf 116558702747794)) (lf 12416622741) (lf 1558295504352788506) (lf 3178821)) (node (lf 35736342749209) (lf 68723570860061) (lf 132506789404841) (lf 3252619)) (node (lf 11879653543) (lf 1646665) (lf 133605831098546) (lf 126454307012636)))) (node (node (node (node (lf 1335431) (lf 16643981342) (lf 1335431) (lf 1335431)) (lf 102816082649227) (lf 1663115) (lf 9298276040563618513108)) (node (node (lf 9731956875) (lf 131953878499386) (lf 9731956875) (lf 9731956875)) (lf 132504104607913) (lf 5973385237) (lf 3522845)) (node (node (lf 84628054252200188107210772) (lf 138554572243056) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 31339772715033) (lf 121510263619740) (lf 3490135)) (node (lf 417827) (lf 139100905906333) (lf 1941613) (lf 95667175669776))) (node (node (node (lf 10134610055) (lf 786467) (lf 10134610055) (lf 10134610055)) (lf 11611234445) (lf 15906513101) (lf 136905574121688)) (node (node (lf 7674638256168252850312) (lf 737347) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 92487031319405306755432466) (lf 1540279456911474758) (lf 3244331)) (node (lf 85772310036618) (lf 864792845495992488) (lf 1908965) (lf 3514795)) (node (lf 1026919682631073954) (lf 106115490054320) (lf 1974385) (lf 286744))) (node (node (node (lf 2885787659) (lf 11677491246) (lf 2885787659) (lf 2885787659)) (lf 11142049619144025096206) (lf 53331750395921) (lf 139104597278908)) (node (node (lf 10403111059) (lf 16912449622) (lf 10403111059) (lf 10403111059)) (lf 4094074931) (lf 53332287234073) (lf 3440955)) (node (lf 8117414157133615939724) (lf 103366643826858) (lf 1044962122311188646) (lf 3309935)) (node (lf 127005875298439) (lf 1745101) (lf 1990771) (lf 16912449560))) (node (node (node (lf 42333143965709) (lf 12214599734) (lf 42333143965709) (lf 42333143965709)) (lf 35737416572945) (lf 63228026216531) (lf 3383707)) (node (node (lf 47830433718291) (lf 15435874405) (lf 47830433718291) (lf 47830433718291)) (lf 9002857885867424759956) (lf 68725987057755) (lf 3293509)) (node (lf 53330676293663) (lf 95509714816837451367415836) (lf 136905372803241) (lf 3449251)) (node (lf 12416589993) (lf 7047094345) (lf 68727329415221) (lf 138548935098396)))) (node (node (node (node (lf 89070240874630) (lf 12214255651) (lf 89070240874630) (lf 89070240874630)) (lf 6862972516324592599178) (lf 7315497035) (lf 9298276040562678857908)) (node (node (lf 11745222795) (lf 12885450816) (lf 11745222795) (lf 11745222795)) (lf 8855301943827497320616) (lf 14564368595) (lf 3473695)) (node (lf 32437673631771) (lf 66524816023605) (lf 1585320401323098144) (lf 3440987)) (node (lf 1466531) (lf 9298023808194401632412) (lf 16175177901) (lf 9664225296))) (node (node (node (lf 13355901063) (lf 15436374118) (lf 13355901063) (lf 13355901063)) (lf 15906250925) (lf 14027415751) (lf 1121530463204868280)) (node (node (lf 1812111379) (lf 16107044931) (lf 1812111379) (lf 1812111379)) (lf 102816485367955) (lf 1777753) (lf 3506479)) (node (lf 85837127663781805736280084) (lf 1116998273120764072) (lf 57731273482311) (lf 3342691)) (node (lf 30239724199943) (lf 581699) (lf 7584161873) (lf 12482723864))) (node (node (node (lf 5033385995) (lf 11677769774) (lf 5033385995) (lf 5033385995)) (lf 96218744414351) (lf 12396716465226405969936) (lf 3187075)) (node (node (lf 14161240211) (lf 15435874394) (lf 14161240211) (lf 14161240211)) (lf 4094074901) (lf 16644776148) (lf 3350935)) (node (lf 1288047087694594062) (lf 1548349) (lf 66528037642343) (lf 3391859)) (node (lf 8486322021408760414342) (lf 1630279) (lf 1666395641519685682) (lf 100066027552796))) (node (node (node (lf 95118293082253) (lf 131953610063926) (lf 95118293082253) (lf 95118293082253)) (lf 97318524526737) (lf 102158438020455122562727954) (lf 3457297)) (node (node (lf 47830433718279) (lf 16241279077) (lf 47830433718279) (lf 47830433718279)) (lf 1396146674501730326) (lf 51133398229021) (lf 3293511)) (node (lf 53328528777233) (lf 139101174472891) (lf 8855486620552901755048) (lf 3219847)) (node (lf 15637881001) (lf 14027399367) (lf 112434676543674628493180980) (lf 12214255646)))) (node (node (node (node (lf 4764803079) (lf 12885426211) (lf 4764803079) (lf 4764803079)) (lf 3020251149) (lf 5436448781) (lf 1693419988130267192)) (node (node (lf 82209907429036952849072136) (lf 12885729344) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8855301943827363070096) (lf 14832836821) (lf 3195173)) (node (lf 32437673615379) (lf 66524279021593) (lf 13060754226330580041762) (lf 3277149)) (node (lf 1417379) (lf 1441187618913452080) (lf 139104396091597) (lf 15369109520))) (node (node (node (lf 22541666230281) (lf 16241680498) (lf 22541666230281) (lf 22541666230281)) (lf 8707709976289488486540) (lf 1712271) (lf 1711436585663037500)) (node (node (lf 3422740499) (lf 737366) (lf 3422740499) (lf 3422740499)) (lf 133603213631667) (lf 53332287348809) (lf 3326259)) (node (lf 103914386186381) (lf 33539064422427) (lf 6912794663) (lf 3309929)) (node (lf 100617059377319) (lf 598083) (lf 132507057856721) (lf 737304))) (node (node (node (lf 13624254603) (lf 133052584837166) (lf 13624254603) (lf 13624254603)) (lf 96218677297294) (lf 14027399313) (lf 3285391)) (node (node (lf 15944596496403) (lf 16912449626) (lf 15944596496403) (lf 15944596496403)) (lf 12685058227) (lf 1558296054712647754) (lf 3473729)) (node (lf 18144022470681) (lf 68723839311931) (lf 66528037642281) (lf 3178869)) (node (lf 3288670217) (lf 15503794375) (lf 134706483585203) (lf 10469687324))) (node (node (node (lf 1171471) (lf 105565599039546) (lf 1171471) (lf 1171471)) (lf 132503030849705) (lf 16242073746) (lf 3326229)) (node (node (lf 30238650327047) (lf 16912449637) (lf 30238650327047) (lf 30238650327047)) (lf 100617327796375) (lf 68725987057693) (lf 3342667)) (node (lf 53330676293649) (lf 139100906021037) (lf 15906660523) (lf 3441021)) (node (lf 32438747488267) (lf 15638077641) (lf 136905641320629) (lf 704542))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ae13582731099 0x9ac3c782690f29 0x245e1fe83d484d7 0x246648185a910b5) (w 0x24642d385ab10b9 0x246e3c286909233 0x247e0aa891d8db2 0x1b6235ac76f0d69)) (q (w 0x24741d149218f0a 0x239c26887c89247 0x49c0aa4925921a 0x203c449816f124f) (w 0x19b4371492991ba 0x1b82495c3a50dc7 0x24b634c83a50cd6 0x1db2497c11506a1))) (q (q (w 0x24ce36e89318ede 0x24de1d289358c3e 0x1a6c310866d0ee5 0x24ee290854a9273) (w 0x1db449ec76f0e51 0x18844a0c51b127f 0x25160b7851a9287 0x1c924a3c5570c39)) (q (w 0x252e0ac89499236 0x1c924a6c7850ed1 0x1e14365494f8f0a 0xd1c4a8c7250d97) (w 0x240c22a87a092a7 0x202c22a87889207 0x1ce6334873892ab 0x255e18381e90605)))) (q (q (q (w 0x1b024acc2c1002d 0x13443de494d929a 0x2576184830292b7 0x245a4afc1ed0af5) (w 0x117c1ea4961884a 0x19b434d445f88b6 0x2596108825e92c7 0x16124b3c2bf0605)) (q (w 0x13243e049698bb6 0x25b613483a492d7 0x25be46c84f10fd1 0x1fe24b8c103124d) (w 0xc0a4b9c7f50422 0x5ec28d497581d6 0x49c0ab497788aa 0x5bc0b5879c92f3))) (q (q (w 0x65c161801692f7 0x1ae63ba86b892fb 0x25fe0ce82ad0d3a 0x15e24c0c30d05e5) (w 0xe7a4c1c3fb0a8e 0xba430b498586be 0x17cc1b0863e930f 0x96c032858a9313)) (q (w 0x24be1ab892e80cb 0x262e0b480f302b1 0x19324c6c2dd0589 0x1b624c7c22d0462) (w 0x264e1a189918d96 0x17124cac69502b1 0x72c2a649978b26 0x266e2fd85e49333))))) (q (q (q (q (w 0x5624cec5930b09 0x1c9a48ec3a3123a 0xd424cfc77b0efa 0x20a400b49a18702) (w 0x269633787789347 0x1b844d3c72f0e59 0xed24d5c5191353 0x199c36249ad851e)) (q (w 0x1a424d8c2f7135f 0x252428c49a5934a 0x1dec3be86da9367 0x4ac0968016936b) (w 0x26e63c28712936f 0x19ac36849bb8e4a 0x1b363be86cc937b 0x26f438c49bf8d26))) (q (q (w 0x20b64168016937b 0x5a4e0c9b90ef1 0x208400b49c3908e 0x20c641880169043) (w 0x1bc240ec81d002d 0x271635383c70cca 0xe2432882370765 0x27260e58258938f)) (q (w 0x5a4e5c9a90745 0x1b02419c3d51066 0x24cc31049cd8f0a 0x27464e686d8939f) (w 0xa841a249d385ee 0x275e33586c693ab 0x192a4ecc69905ee 0x1c2a4edc5310a66)))) (q (q (q (w 0x277e34a89dd8ede 0x1e1438349e18966 0x1a524f2c76913c7 0x275c17c49e7935e) (w 0x206400b49e98d32 0x27ae13a83b29033 0xc3446649ed8712 0xc1a4f7c89910d6)) (q (w 0x278c39249f18396 0x27d63be877a93e7 0x6ba335c66b0d31 0xc3447549f783da) (w 0x6ba4fcc86f113a 0x20a4428837104f6 0x27ee1198883118a 0x1aea4fec275035d))) (q (q (w 0x197e35182af0cbe 0x20a64628829035d 0x19324ffc6e7078d 0x6ba500c5310a66) (w 0x1582423c901108e 0x1a9a501c5a90b56 0x97a332c19d0cca 0x97a353c20f012e)) (q (w 0xbec00b8a0580c2 0x80c1a9834f01aa 0x282638384b2940f 0x27f2505c5fb0c65) (w 0x8ac1a749fd84f6 0x27da506c373075e 0x18cc31a85330bfe 0x14cc2f149f78326)))))) (q (q (q (q (q (w 0xd3a508c52d141f 0x28561a88a1380ce 0x162a50bc21104b1 0xa0c1d74a198422) (w 0x287636686c29437 0x161a50fc5fb0bc5 0x1df438a4a218a42 0x138c512c7091447)) (q (w 0x28a629085e6944f 0x28ae4848563121d 0x28b64318283121d 0x231a517c5fb0c5d) (w 0x2652518c8c90ac6 0x1b124cac6c50ede 0x65c18046b58d6a 0xb7c18046c58326))) (q (q (w 0x28d64f081589467 0x27f251bc7f510a2 0x1b1636281cb1466 0x97a4fec1cb0aa1) (w 0x11bc46b4a338396 0xd743f74a39920a 0xd744484a3b86be 0x24b40ac4a3d8fd6)) (q (w 0x83c5028352925b 0x28fe40a8016940b 0x29063f1811911a1 0x290e29685330bc1) (w 0x1034103859d0b11 0x7560c981d48b13 0x172c2e383ff0af1 0xdc4158834e948b)))) (q (q (q (w 0x14bc2998630948f 0xff420185cc9493 0x19a633487509497 0x1d4642884c110c1) (w 0x1f8c47684f911a1 0x8b411d858a949b 0x14c421785a4949f 0xf2c1e7846694a3)) (q (w 0xcd40d2833094a7 0x68c0d483328663 0x295613383a4866b 0x1b3c3acc76f0eb1) (w 0x29663c2875494af 0xe8252dc1ef0529 0x297e3208a5d936a 0xd3a530c77d0d85))) (q (q (w 0xb941cc4a638542 0x299e365876894cb 0x1db432086670efd 0xb7417283508ccf) (w 0x29ae4fa876a94d3 0xbca536c17d0f79 0x1dd432a46b58d6a 0x674004869d14df)) (q (w 0x29ce2aa861e94e3 0x18822f6c5ed0c41 0x17ac4074a7589a2 0x1d5e3be875694ef) (w 0x175253cc2610b95 0x1b64150866f0eaa 0x1d5653b88108cdf 0x2253bc30b0f79))))) (q (q (q (q (w 0x188a32ac6570caa 0x1ef232bc2f7129a 0xc343e64a7b863a 0x26441a34a7d8616) (w 0x74e0c981d29323 0x29fe424830d1099 0xf52540c30b10c9 0x19b43694a8388ba)) (q (w 0x1b4e2c786428cdb 0x29d2542c5eb0c81 0x14b42914a758626 0x1b2c3bc45238332) (w 0x19c034858c950f 0x2a2e18683a49513 0x161a546c5e914e9 0x84412d4a8f8b26))) (q (q (w 0x17a41ab864e9523 0x2a562c9864a9527 0xbd254bc3130f79 0x28741a14a9993a2) (w 0x1944175864a943b 0x8b4119825a9537 0x2a7e0f3825a953b 0xeba550c2a70689)) (q (w 0x15942e24aa3864a 0x2a9e2c785c4954b 0x1c0a554c4a50ca1 0x2aae37387038eea) (w 0x1882556c3c708e6 0x1dd437d4aaf8bd2 0x2ac62aa86228df7 0xddc3274ab38b9a)))) (q (q (q (w 0x217413387a2956b 0x2ae61208269156f 0xbda55bc26b156d 0xc4c4544abb8362) (w 0x2afe1ef854a957b 0x17142e581f30af1 0x2b0e11983909583 0x1c52562c3f907a9)) (q (w 0x163c53c4a6194c2 0x2b260d18336958f 0x1852565c49907a9 0x2b36317863505d2) (w 0x17ac567c4c90c41 0xa740d1829a95a3 0x18cc0fb85768537 0x7cc31a429d8c5e))) (q (q (w 0x2b56109825e95a7 0x75256bc1d10a99 0x2b66183830303d2 0xeca3d8c7b1002d) (w 0xa6456dc3b505ca 0x1b9a56ec1a50352 0x1b9e1e3800914de 0xec4537c1ef0665)) (q (w 0x14cc5664adf8766 0xafc1aa4ae18c5e 0x2b961b9835295c7 0x192a4e2c9c50339) (w 0x4743ef4ae78942 0x272c28b4ae9917e 0x2bb622a851a95d7 0x6ba577c2bf060d))))))) (q (q (q (q (q (q (w 0xc1c172820b03d2 0xafc1a883550606 0x2bce25285e095e3 0x2bd631781f70c65) (w 0x2bde42480850f21 0x67257cc64f10c5 0x277c258465f8cbe 0x2bf64a4851695f7)) (q (w 0x3d40aa4aff82aa 0x2c0e1b383469603 0x1a4a582c2bf0bcd 0xc7c0884b078efa) (w 0x26fc1a34b09807e 0x2c3608b8b011617 0xbd2587c23b0c95 0x8ec0d74b11932a))) (q (q (w 0x18cc57a864b05ca 0x2c561b683a09627 0x18724e7c9cf0741 0x152c2f085550bd2) (w 0x2c6614785c6962f 0x146a58dc5630b99 0x1c5258ec4b313e6 0x13944938715960e)) (q (w 0x11ac3734b07824e 0x15542e64b1f88e2 0xc741d2862304c2 0xb8c175834e9643) (w 0x2c964a4851a9647 0x188a593c11702a9 0x25062ab84d11282 0x2c0407a84c313c1)))) (q (q (q (w 0x2cae27784e49653 0x145a54fca9f04bd 0x1eca596c4e31376 0x1b5c37f4b2f9602) (w 0x1bfe004840b0cc6 0x15ea598c2bf0bc5 0x18142fe81af0b2e 0x2cd6207858c9667)) (q (w 0x18141624b378a42 0x2cdc2f085e7042a 0x2ce600888150a42 0x1c3a59dc1690f65) (w 0x2cf617a89d793ae 0x55459fc9e705e9 0x2d0e2c988629683 0xb745a2c597035d))) (q (q (w 0x2d1e3198af5053a 0x145a5a4cb4310b9 0x1122385c70b127a 0x28dc225893d80fe) (w 0x28de42a8851163a 0x46439889631601 0x1cc22587d50a36 0x2144047806d0892)) (q (w 0x1fd442a816910a6 0x1b1c29f82f880db 0x40c39680738e5e 0x2bb42778b489697) (w 0x1b43c78b4b0a2e 0x12dc3d98169146e 0x17942bf82a1168e 0x216440a85fd0bc2))))) (q (q (q (q (w 0x40c42a885310b6 0x21725a4c8510fea 0x112422584611282 0x1fd442a8169011e) (w 0x12c44ef898a9283 0x113c2248b1f00fe 0x17925a6c1030896 0x1cbc1508771151a)) (q (w 0x2d3428d872d1696 0xf641ed89410f1e 0x213c1898169146e 0x214c02588571026) (w 0x21443fa810310aa 0x2a3623089189283 0x5625a6c08f0892 0x2d462588b4f93be))) (q (q (w 0x113c2248b1f00fe 0x25043d94b538896 0x2d244a0c8610ea2 0x21241f2885510b6) (w 0x2d2c28d4b499672 0x12dc3d981691652 0x17f42f282a1168e 0x2d5642d8859102a)) (q (w 0x2502592cb2502a9 0x1fd442a885b16aa 0xf94224844b10a2 0x18408a8b391092) (w 0x27840aa49419692 0x1fd259cc10313c3 0x8545714b4982d2 0x2d5e2b3854c96ab)))) (q (q (q (w 0x6bc2d28b59838a 0x178410686050c02 0x216440a8521166e 0x134428b4b37879e) (w 0x2d765a487b296b7 0x2d4e1ec83db16a5 0x5a45948b250f1e 0x12dc3d980f500da)) (q (w 0x17842f2857f168e 0x2054409884f0bfa 0x216c025885910ae 0x1b642a87f510a6) (w 0xab41b282010691 0x1b443c089890c86 0x13bc28b872d0e5e 0x1af448c859310c6))) (q (q (w 0x2433087230d62 0x204c427810101fa 0x2c924c4c1270b1e 0x1e3c4c48a3716a6) (w 0x215c409884f169a 0x49c42a885b0096 0x2cec4c4c8530fea 0x49c03688610ea2)) (q (w 0x173c42987f510aa 0x2d54425885105e2 0x28de0f381d480db 0x250459b83e500d9) (w 0x2d2407a8b2480db 0x17945a384b70f66 0x45442c88150bfa 0x26244254b498fea)))))) (q (q (q (q (q (w 0x18f42f485e5057e 0x1cbc431878109de 0x146c233872d0b26 0xf3c2c785cf169a) (w 0x112c42a885305e2 0x2d24430875116ba 0x214422488550896 0x2cdc1f2806d00c2)) (q (w 0x5443ea406d9282 0x18f431f84f906ae 0x1b6207806c9283 0x2c0459480730d31) (w 0xa843fa812702d2 0x1ecc07c885510b6 0x17f42f085210bca 0x25f4425885310a2))) (q (q (w 0x1ce03685fd0bca 0x25f42f3857f06a9 0x13bc5a189188d33 0x1a443c287250a2e) (w 0x1d4459d8691924e 0x214c3fa88550206 0x1a64425898990a2 0x1df439385168d33)) (q (w 0x18f43ea877b02c6 0x212c3a884ef136e 0x262442987f510aa 0x1804431858f102a) (w 0x1a6406a85e50bd2 0x1cc40a806d002e 0x25f4118821680e7 0x173234cc5e70b1a)))) (q (q (q (w 0x15542258301146e 0x187428a830910ba 0x1dac3938621128e 0x13bc31e877b0efa) (w 0x21843a8885310b6 0x17f4300886310aa 0x212416085e50bd2 0x163c34c852100e6)) (q (w 0x1ce40a806d002e 0x49c31e89c11655 0x214c3fa885509de 0x18044be88631096) (w 0x15f42f085e70bd2 0x163c03680730812 0x1fd4348884a80db 0x1a461c087d480e7))) (q (q (w 0x1a6627784f110c6 0x1c945a587851411 0x13bc34c8af8928f 0x21244a38517136f) (w 0x3d40b48073057e 0x216c15088530fea 0x12dc24f88550f66 0x17f42f28851168e)) (q (w 0x273a504c859102a 0x2134180816f0612 0x4bc0d783750386 0x17a43028357149e) (w 0x15fc2f2834f06aa 0x216440a8b05057e 0x28de3fa800d0016 0x1df43938b3b0a2d))))) (q (q (q (q (w 0x218c277863d0ef6 0x1eca57cc5e90c02 0x1fd40398b3781ea 0x1fd44298a371676) (w 0x26de27489b6946f 0x251e08189470a2d 0x179415089b71676 0x21244c4884b15f2)) (q (w 0x1fd442a8751146e 0x216c2c7885110a6 0x1bc41e3498990c2 0x1b450489888de3) (w 0x21543a88af89313 0x17842fe88530fea 0x26262c789890afa 0x6bc2d281c716ad))) (q (q (w 0x152c01c854c838f 0x18040e381a31666 0xf3c29085e10c0a 0x216440a806d1312) (w 0x1fd40b4807280db 0x2bd45a2829c80e7 0x26de4c686329313 0x190a360c94f0d81)) (q (w 0x112c28c494f936a 0x28de2df862e9413 0x251a57cc99f0c79 0x130c3d94b3382da) (w 0x2d16397870e9687 0x85a5a4c21512f9 0x2c525a5c2c50022 0x1b225a6c7310dc6)))) (q (q (q (w 0x2d0c42846c98dca 0x2d561b3834496a7 0x1cb439787810c85 0x2d7e14783ae96af) (w 0x2d8601c80370609 0x7521f2c3e50891 0x2d8e1808303006a 0x1b41ea85951231)) (q (w 0x2d245a54b6590b2 0x152c2a68039038a 0xb8c0d786170ad6 0x14842f085e70b1a) (w 0x10a42cc859d16ca 0x216440a806d07aa 0x2d2e4dd851880db 0x1f525b2c3531095))) (q (q (w 0xd5c08a8135029a 0x40c0aa413582ba 0x2bc6578884896cf 0x5740b783b31099) (w 0x1bbc391876296d3 0xc125b5c3c70bee 0x27742584b6d83de 0x2dc6192830096df)) (q (w 0x130c07a834f00e5 0xb942f187b30afe 0x20543198989168e 0x2144429849b092e) (w 0x216448c859507aa 0x1ce42a87f500da 0x12c4075810315e1 0x1c9442587850e0e)))))))) (q (q (q (q (q (q (q (w 0x2cb428b8115024e 0x2cec27780730ea2 0x11a440a87f510aa 0x21442c9886310a6) (w 0x1ce03688591232 0x18d24c4c0d30605 0x2bc62b5854d03d2 0x17fc1ea859d035d)) (q (w 0x7142a64b478936 0x178a5bac56b16e7 0x193a5bbc5ff056a 0xf5424b84991626) (w 0x1e3a589c5990bf6 0x145c22a815d0162 0x1dec3be87270a2a 0xf1a3bdc4ef0c7a))) (q (q (w 0x79c3bd46eb8dd6 0x10bc21a854d03d6 0x126c5a383d50ad6 0x1cc290858f0bd2) (w 0x21640368b1310c6 0x2da43fa41eb902a 0x1c4c3c287250a2e 0x8ec2c6840909be)) (q (w 0xf3c2d282370462 0x7ac2f180d908fa 0x2174039852108d2 0x1b4589886309de) (w 0x21545a9881510b2 0x103c00b41eb90a6 0x16342a5854d0072 0x1dee0d182310af6)))) (q (q (q (w 0x154a589c3e30aa5 0x25024afc54b12be 0x33443185e30bd2 0x10cc21a80d701b2) (w 0x21641ea847d0b32 0x1cc290806d0b1e 0x212c09383469283 0x1fd42c68b4903fa)) (q (w 0xd5c290844107c6 0x1dec2f185a50c9e 0xf3c23c849b0932 0x1cbc3bc86d11282) (w 0x12bc383870f0f0a 0x11a440a88510ea2 0x7ac4af83d700da 0x214c42c80730a42))) (q (q (w 0x1c3e175835083d7 0x18ba0f5c1eb10a9 0xa4004477b8ac6 0x1c1c32d84af0962) (w 0x4843a587850ece 0x2cb42d68725024a 0x13bc3a88b3b0a2e 0x21443bd87f510aa)) (q (w 0xf5424b849b10a6 0x16bc2c9859510c6 0x2164409884f03d6 0x1cc29a806d08d2) (w 0x1ce2fd864a80db 0x7ae0fe84090b15 0x1c1e42581270691 0x17923a5c1ed0aed))))) (q (q (q (q (w 0x13924a0c5ff056a 0x1bbc1e34b47824e 0x179c17186168ddf 0x24fc30e4b538bc2) (w 0x17941a5864c96f3 0x17142b781ae96f7 0x109c21682df149e 0x17ec03985e50c9a)) (q (w 0x251c25b89b696fb 0x212415082b90576 0x2cec2ff89410bca 0x172c2b7822b035e) (w 0x21443fa858b0b8a 0x13bc42d840d08b2 0xf5448c8b7d10c6 0x26de40a885900da))) (q (q (w 0x2d9608a812716c9 0x212a4dbc9b710a9 0x1a4609381190d22 0x1b44db84591581) (w 0x26de48c885907aa 0x214a555caab078d 0xe8c42649b7936e 0x2134149878e96fb)) (q (w 0x1c625bfc16f02da 0x249c42547198e5e 0x212437282bf0d36 0x5a428b89470e62) (w 0xa8425b87b301ea 0x14644a883488d37 0x172c425844b024e 0x293c115820b16d2)))) (q (q (q (w 0x2caa4a8c58b03fa 0x1b643c2871316ca 0xa24119884d074a 0x10e42e5826116fe) (w 0x6bc4a884090b06 0x2bd4319830905ba 0x13bc48c87f50d36 0x216c0368859102a)) (q (w 0x17f42f282a10bc2 0x1a6e42a8851136e 0x13941d089210e25 0x1024426811d02f2) (w 0xdfc52783891096 0x18cc3ea81af0612 0xd5c16f885515ea 0x1934274849f0a12))) (q (q (w 0x205434d886300e6 0x17f42f2806d10b2 0x40c17a469b936e 0x1a6e34d88528e27) (w 0x19023c2cb4d0a2d 0x1dfc28b8b2b026a 0x4d627787290e2e 0x2ccc42482bf0e0d)) (q (w 0x212a383c2a109de 0x2dec1ab86910682 0x1b4438388630c9a 0x5b428d872d0e5e) (w 0x11842c5878f03fa 0x2464560844b0872 0x214c3fa88550ea2 0x216c42c85e50542)))))) (q (q (q (q (q (w 0xd06428806d0d36 0x29fa383c289035d 0x6bc58c81e70602 0xc242aa85c70456) (w 0x1cbc3b886210c3a 0x162c2c2872d0bba 0x2b0422584390a2a 0x1d4442984ef1232)) (q (w 0x1814300886310aa 0x216440a83410bd2 0x1b44db869b10c2 0x1a6e1ab83ae8683) (w 0x2b5a396c37506a1 0x85c16081a30af6 0x257c1f1897d002e 0xd2c11682168eff))) (q (q (w 0x248620683d48f1f 0x1ac42c88150efd 0x2546225851a8eff 0x18841f1895914fd) (w 0x4d43b7876d162e 0x17a42f388150ea2 0x1c1a09ac8610bc2 0x152c2e581350ace)) (q (w 0x1dfc42984410872 0x12a425285fd10c6 0x1ac42c88150c02 0x17842f382e31442) (w 0x1b429085850812 0x216449088550682 0xd0403685210b0a 0xd062b185c4826b)))) (q (q (q (w 0x1c1e18180350601 0x18ca3b6c15f1601 0x65c164477f864e 0x7460c981d08593) (w 0x184a307c5330c1d 0x14cc30a46138a66 0xb1e0cb82c68c2b 0x75a10bc195042d)) (q (w 0x14bc4c141d78326 0x18462998610902b 0x261a162c1970589 0x14cc30b49598a66) (w 0x15d629785748c2f 0x15ea2bbc52f0aed 0x14c42d2457b8a5e 0x15e629785788b4b))) (q (q (w 0x2ada4c1c1971319 0x65c3c74987873a 0x8060c682008f1f 0x17da2b0c5270ac1) (w 0xee420545f78a56 0x17e629585f88817 0xaba2fac52b0be9 0x63c15642af831e)) (q (w 0xaae0c782aa855b 0x16420ddc18b0375 0xeec23b45918a52 0x11ce1dd847288ef) (w 0x6f223ac3bb08e9 0xedc1ee418b8316 0xf760c8851e837b 0x25fa28fc5271405))))) (q (q (q (q (w 0xe9c362497f831e 0x1bfe1dc86fe8d8b 0x281a4c6c3bb163d 0x3c0e349b7833e) (w 0x280e0b28926838f 0x22330c6610011 0x196400446638cc6 0x196e32d80088cb3)) (q (w 0x672004c65d0011 0x1a7c0ce465d8d3a 0x1a7e350819c8d3b 0x672350c6a30339) (w 0x1ab40f2419d8d4a 0x1a8e37483c683cb 0x16b21e3c6ed078d 0x1d242d646a58e9e))) (q (q (w 0x1a2e3be868a8b5b 0x19da341c76f0d05 0x1d4c0f246778ea6 0x1a16397868483cb) (w 0x1a1a346c72f0d19 0x1b9434746878dca 0x1ab63ba87328d1f 0x1aa2372c7750de5)) (q (w 0x1dd42d646a98eea 0x19663bb86588b5b 0x1a8a34ec7770d39 0x1d9c32d46a38eee) (w 0x1a7e3b3869e8cb7 0x19c2374c7670dd5 0x1d3437e46718e9a 0x263a680088dd7)))) (q (q (q (w 0xf1a350c74d0d41 0x1c8c33e43c78e9a 0x1bb639186f68cfb 0x1bba330c7230cc1) (w 0x1b5c33f46ef8e46 0x1ace36b86b28cff 0x198a35fc6d70d7d 0x64c00b46638dae)) (q (w 0x6860d080168327 0x5a0ccc199002d 0x65c00b4195832a 0x67e0cf8016832f) (w 0x5a36bc825002d 0x20dc00b46f38fe6 0x1bf641f80168def 0x5a391c83b002d))) (q (q (w 0x210c00b472f8fa6 0x5e3c680168e67 0x6ba007c00f035d 0x540d740138026) (w 0x14941de83dc802b 0xf760f68814835f 0x2ca23a4c15f1619 0x14c40e3474d82d2)) (q (w 0x1d3e0e782c4838f 0x65a3a9c11d16a9 0x2c023b3c013001e 0xd741d0476f824e) (w 0x1dde21985ca8eeb 0x15662ac855b1389 0x55a2adc6e30745 0x198435e477d8e2a))))))) (q (q (q (q (q (q (w 0x18844f284b08f1b 0x1fce49886228fa7 0x2b0240ac11916cd 0x126457948258b3e) (w 0x178c24d85e6906f 0x190c4e084e49077 0xd9c27c811d107f 0x281e2fe877a9087)) (q (w 0x190a53fc3870765 0x253c1d149a5934a 0x2b5e069847c956f 0x1cda579c0d908f9) (w 0x24cc3114b0d8cc6 0x9842aa8933874a 0x28fa58bc5cb0b8a 0x2c7e0098015001e))) (q (q (w 0x2c02594c4690bc9 0xa844ae4b338232 0x163c1308ab6969b 0x2ade2b185c50b9a) (w 0x2dba5aac31912fd 0x19425b2c6950992 0xc2434d4b6986ee 0x2dbe37183a08d37)) (q (w 0x12c25bdc9c109c5 0x132407a84e3144a 0x3e43e94b7f88de 0x2e0618483b08fa7) (w 0x19025c1c71509c5 0x17442714b7b96f6 0x2e1e3208753170b 0x2d025c4c5970b95)))) (q (q (q (w 0xe043274b8b854e 0x163411885a4971b 0x2d9607a8b64971f 0x64a5c8c0f90961) (w 0xa844ba4b938062 0x1f4e18987d2972b 0x1cfa333c6670c41 0x5945a84b978dde)) (q (w 0x12c25ccc4c901ea 0x2a4c3104b9b81ea 0x278c37187690742 0x1bbc3a24b9d8e22) (w 0x1cf42b04b9f8b22 0x2c340d7469d8d3a 0x2e8629e85d2961b 0x2c825d1c1651601))) (q (q (w 0x1a5448d89310db2 0x2e9e20b86fe974b 0xed41d882330531 0x2eae15085d49753) (w 0x2eb614483730765 0x193c2cd82e5163d 0x181c57a86330c96 0x4540aa4baf90b2)) (q (w 0x2ece2cb85c69763 0x2e1a5dac5e90c65 0x138a5c3c4f9023a 0x19425dbc11909f2) (w 0xbac3094bb985d6 0x16125ddc64b0ca2 0x216458f4bbd884e 0x2efe0bc8aea963f))))) (q (q (q (q (w 0x2a5223acaab08e9 0x14842ed8ac1085a 0x13a434c86509557 0x142428583d48d33) (w 0x1a443ea86511783 0x137a5e1c8590232 0x102426f4bc588d2 0x14842348585178f)) (q (w 0x127c5734bc9826a 0x15340f385cc95cf 0x2f360be83a09797 0x16425e7c9f50c79) (w 0x155455347438e86 0xd42553c61d0c7a 0xa4c1d94bd185c6 0x2f560d785d497a7))) (q (q (w 0x2f5e1fd83f70b89 0x2f662e583ff0b8d 0x16125edc52116a5 0xb542fb4bdd8a42) (w 0x178a5efc61d0c46 0x7141824be18c06 0x2f960c083b297c7 0x2f9e374871d0a09)) (q (w 0x19045f4c99f0a2d 0xe844d4851697d7 0x2fbe5b7873097db 0x21645ed83cb0269) (w 0x8c41e485a497e3 0x14845ee858d00da 0x154c1fd854c97e7 0x2fd61bb835287f7)))) (q (q (q (w 0x17125dfc35d177d 0x25a454a4bf78896 0x1aa40dd49698b26 0x2fe616f82c68377) (w 0x5525fdc35506a6 0x100c4cb4bfd9366 0x4b41a94bff87fa 0x10245e24c01842a)) (q (w 0x16925e2cbf317e2 0x2fc62c685850416 0xdcc601c20b06a5 0x27d44988aa6980b) (w 0x1a4c5118bb6954f 0x2cde59b84b0980f 0x259a604c2bf0601 0x164c58b49678612))) (q (q (w 0xc242f486309817 0x1b8c4fa83a10c82 0x112c28c87310e4e 0x1abc1004ab7956e) (w 0x2ada606c69f0d5f 0xc9c1d74ab78ac6 0x2d5e5ab8518981f 0x192a608c03903a1)) (q (w 0x30442a54c138b3e 0xb741644c118a9a 0x18ca60ac307060a 0x16542c24c17896e) (w 0x306e2b683d49833 0x245a60ec5690a95 0x2b3248bc49f085a 0x18ca60fc3cb0ada)))))) (q (q (q (q (q (w 0x7bc58f4c218c2a 0x30961af83a09847 0x18c2613c35f0745 0x1942614c6090646) (w 0x193a615c59b06fe 0x62a616c60906f6 0x35416346ab8d56 0x2c72617c34f06a6)) (q (w 0x2b32618c16901ea 0xc1a566c3cb07fe 0xc8c3194c33857a 0xd4261bc60b186b) (w 0x194261cc3790562 0x30f62cd8c3b871e 0x174c58f851d15e1 0x18d261fc5e90c12))) (q (q (w 0x164c2b785c703de 0x310e2aa89969883 0x2c7a622c22b0529 0x432623c38d071e) (w 0xd7c575410d81c6 0x13c461e87d49893 0x112c2e64c4b89d2 0x30d62ff8c34989b)) (q (w 0x2ada627caf11821 0x311c3ea4ab786be 0x314627484f10c9e 0x1352629c0f302a9) (w 0xd4262ac3c9079e 0xae42f24c57857e 0x165c6114c598bfe 0x1932611c5c50b9a)))) (q (q (q (w 0x2bcc2f14c5b8b42 0xdcc1d74af38bc2 0x317e15f8b6298bb 0x15da5c3c367170d) (w 0x16541ea4c6183e6 0x1be41e281bc98c7 0x2f605e86630dfe 0x137c271802900ae)) (q (w 0x85a1e2c4b1095e 0x14245d746f98462 0x1c9c2c78bce975f 0x27fc37d840a979f) (w 0x319629185848df7 0x174c2ec82d30bf1 0x319e2cd864c8bf3 0x1d8439a81af0bf1))) (q (q (w 0x2f22fcc3c70dde 0x15c25784b10052 0x165c14585ca817b 0x1d862618b908e6b) (w 0x1c3a5c8c0570df5 0xa40de470f85c6 0x18f2634c4b1095e 0x16c62f5861d0b62)) (q (w 0x1ca21e2c46f0789 0x134a553c727154e 0x31ae2c98bff15ce 0x3196204853518c9) (w 0x1ca44fa89310b61 0xe922d8c5150e4e 0x30622dcc6230b72 0x60c1da4c19881a))))) (q (q (q (q (w 0x24fe49f851698db 0x1992637c3cb0a1d 0x1872136c26d04e2 0x16cc2db863d14d6) (w 0xbd2138c5eb0b62 0x40c0ac45b18ba2 0xf1463284de98e3 0x31964dc89e308de)) (q (w 0xf525e4c06d1791 0x6041d84c7388f2 0x31de19383b098eb 0x31e637787630be9) (w 0x155449d83df1791 0x11a42b4813498f7 0x249a63ec4df1276 0x123463c4c7f92c6))) (q (q (w 0xb66321863d05b2 0x25e2246c4591505 0x2b9c1ea4a8395fa 0x1cc263cc59317fe) (w 0x7bc2e6492b9256 0xf241e784d29903 0x321617583b09907 0x2afa58cc5671631)) (q (w 0xf1255fc5210aca 0x145c39289e31372 0x321e09286fa878b 0x242ec86bb0555) (w 0xa429e81030bde 0x12bc258858f0c7a 0x278c52c8c6513ea 0x49409387250e4e)))) (q (q (q (w 0x2cb428b83c50242 0x104c37f400988de 0x213c5a180088053 0x218c3fa88551026) (w 0x2cec428885310be 0x31f229ec7f510aa 0x24645f984090882 0x214c28b87251372)) (q (w 0x2f122f7c8511686 0x145c39289191372 0x17be42985ef0ea2 0x308a35dcabf1791) (w 0x1794318884b0572 0x18f407a85e9124e 0x15b42e2858f0f66 0x1cc44b1813508ba))) (q (q (w 0x2cda55fc72713ea 0x1c944f18abf08d2 0x321a55fc8630a2e 0x2f1626f84e30826) (w 0x2afa5e4cc1907a9 0x214c3fa88511686 0x2afe42a853d0bde 0x15410e865b0d5d)) (q (w 0x13941a483450202 0x212c4bc8127124e 0xa844a38849057e 0x117455385e90bca) (w 0x213c2348471026a 0x1cc433689631026 0x1c944dc86bb10b6 0x259c311421d8a2e))))))))) (q (q (q (q (q (q (q (q (w 0x40c29c884b1092 0x12c4257812701d6 0x1aec42d821d165a 0x24c439289b913c6) (w 0x21843a885170e52 0x214442a85ef157e 0x14f442988630fea 0x8763fa88551676)) (q (w 0x18ba29ec5a70789 0x82c1ea8c3f0ad2 0x1f542088353175e 0x49c08c85f91096) (w 0x24642d381150d22 0x21644dc8a5909c6 0x217431c884f10ae 0x169c2fc45ef8c32))) (q (q (w 0x11345e287170eb2 0x12e42f787250a32 0x215c29e84b7097e 0x11bc31c8813109e) (w 0x14f22f7c61910ba 0x213c42e85ef0ea2 0x1c922f7c8511026 0x2d0c357c51718ca)) (q (w 0x217c409884f0b26 0x1bbc3b146bb90a2 0x217c35d85ee9097 0x137a2f7c8530fea) (w 0x17842348b2d017a 0x278c48c85a70a42 0x2f628b87251372 0x2174409884f0bf6)))) (q (q (q (w 0x17a463d861c8d77 0x204c42780bd1232 0x24c439289b910ba 0x1aec43085170e52) (w 0x2d0c2f7885310a2 0x2f642a821d10a2 0x17ec3268691165d 0x1a462c9885310a2)) (q (w 0x2a543268c470a1d 0x15542b8861d0bd2 0xf241e5845d132e 0x2aac56546bb8b26) (w 0x1384204858512d2 0x1aec09a8bc308d2 0x26e4498869110c2 0x1cc4392872912c6))) (q (q (w 0x214c3fa88590a2e 0x21542f780bd0b26 0x21544288b43043a 0x2f642a87f51676) (w 0x154210ec1cf1625 0x214a270c1cf07c6 0x2f442a886309de 0x1a460f385508bdf)) (q (w 0x16142c3840f042d 0x164c62586990d77 0x204e29189190d33 0x157442dcb790a35) (w 0x1b94634455d88a2 0xe2c5be486393fe 0x17a4327894786ae 0x25a65a2875a92cf))))) (q (q (q (q (w 0x2cda2fcc5f910c6 0x114428d872513c6 0x213c42b86190bf2 0x11bc27584ed0c72) (w 0x2f8c6284aa78a6a 0x212431185e90612 0x3ac08183eb0aba 0x24c425884af10c6)) (q (w 0x215c392872913c6 0x14d427584ed109e 0x174c2dd89668abb 0x1c240d786e30eae) (w 0x27fc43186ad0e22 0x21842ae851b08a2 0x215c42e87f5154e 0x13ac27684e9109e))) (q (q (w 0x215405e84f10faa 0x214c42f885108de 0x251a356c5350bde 0x1d742e386e304c2) (w 0x17a462385d30ace 0x164c54a851d0ca2 0x1f5427486ad0d32 0x11bc42a80bd09e2)) (q (w 0x17bc429885f10a2 0x215405e85ef1026 0x167c5dd46ad90a6 0x2d0c3564813879e) (w 0x3072356c85510a2 0x79c0e8494787be 0x152c0f68b1e92cf 0x17841ef83fb05c6)))) (q (q (q (w 0x2a9e29081350bce 0x1484039894700d9 0x2f7c2db851a9557 0x278c3b187290ed2) (w 0x2afe43186ef13ba 0x4d42b8845d132d 0x2a5432885db188e 0x1f5427486990b26)) (q (w 0x114455f413589e2 0x11a4430855d0a36 0x215c29a8aa71556 0x173c31c84e9109e) (w 0x217462584eb09da 0x2f42f786ad026a 0x21443fa891910aa 0x17bc3568853026a))) (q (q (w 0x2b0209ac855017a 0x11461ea859f00e6 0x1d442fd8af518a1 0x2f442986ad0bde) (w 0x2f609a84b710aa 0x2f209ac46f0961 0x12ba05ec85516ba 0x17ac4e7455d88de)) (q (w 0x3d42378b508bb7 0x137c51284b48bdf 0x1ab64de83468d33 0x18ca3a8c0f502b1) (w 0x182432747d58c12 0x192c48b862e90af 0x21860798b1090bb 0x17124dec6030c9d)))))) (q (q (q (q (q (w 0x18d2553c3d50866 0x128430a4aab865a 0x178a560c631157f 0x10ac03d4acb8a42) (w 0x2c4e08e84e28857 0x64a4afc52112bd 0x1f5a597c03501a6 0x13bc278887d0702)) (q (w 0x2cee2778c48966f 0x146a5a1c2130b15 0xd4a495c31d1256 0x13fc3c24b5d841e) (w 0xdb427f8aea8f0b 0x21ec26487b496f3 0x2ebe18e887a96fb 0x309a5e1c21106a9))) (q (q (w 0x16325e2c4ef1356 0x7f412d4bf38a42 0x253e4a78c26983b 0x2fb6268831d17d9) (w 0x308e08f81230cc5 0x30fe18b83690741 0xda41d082d50c81 0x98c132865c85ab)) (q (w 0xd7c4c88c26988f 0x312604a825a9323 0x312e09081250cc1 0x58c433838b0fad) (w 0x13c45df4c5182de 0xd6418a83a098cb 0x98c132819c862b 0xd4c16f835498f7)))) (q (q (q (w 0x54009881898fb 0x13bc4364c8790e6 0x13b44f188629913 0x21b4392846f09d6) (w 0x1e440b68aed10d6 0x21c443480950fee 0x218e2d488490b4e 0x13ac27686190bf1)) (q (w 0x21ac4368bbb08de 0x21a443184490afa 0x21f42d384e910e2 0x21d449d854b10f2) (w 0x21f45ff88770b4e 0xf9c1e584b71912 0x17e61fe83f90806 0x218e018825512cd))) (q (q (w 0x21a443583c510d9 0x2543c8816d102e 0x21dc2d488490fee 0x21e42a888630b9a) (w 0x2ba4b3c8751276 0x1e4443388490502 0x5740b6816f0b52 0x21b42e286af10ee)) (q (w 0x11242be87f710d6 0x21a449d887912ce 0x10141fe84b7102e 0xfe4201854b0bf2) (w 0x102449e46af90ea 0xd4c08a8b2b02ae 0x21944b189b90422 0xd5c1af87310e4a))))) (q (q (q (q (w 0x219c0b78aeb0a2e 0x1fdc43682610506 0x21244cb887d0b9a 0x1abc2d385ab10ee) (w 0xfe420184b70bf2 0x2cb22fcc86f07fa 0x3c64346af89e2 0x2eee0b487b492cf)) (q (w 0x13bc3fb886b0012 0x12dc40b886910de 0x2a52644c86d10f2 0x158c3138523177a) (w 0x164c63c8c6b177b 0x21cc644887d132e 0x164c5de8c7898d7 0x125c2f04bbd932e))) (q (q (w 0x7b412c4c898942 0x2d1c15c88649917 0x9e40eb89b9001e 0x172c54f825f0e4a) (w 0x13bc2be85830a2e 0x125c43e85e50bc2 0x10341ea8c790942 0x12dc4398409088a)) (q (w 0x2eec2d588490bf2 0x323643a87f710de 0x25f42778a8310c9 0x125c63c85e510fa) (w 0x12dc43983cf0942 0x172c129858a9507 0x26454183d50b2a 0x3234224807f012e)))) (q (q (q (w 0x21243fb886f1776 0x17e443988750b56 0x2f22541cc6b10da 0x2a0c5e4c5211912) (w 0x2a0e2fc887318d6 0x257c644862715e5 0x1942635c93b0a42 0x25e42cc88650702)) (q (w 0x13c44b1887d0fae 0x14f439884e909de 0x1e4422a816d0a36 0x1fdc435886d10de) (w 0x1034224807f012a 0x16a4424881710d2 0x193c59b8864991b 0x13bc4b1887d12f2))) (q (q (w 0x5b4576853d0e62 0x21a403f80950f22 0x1fdc2d48849102e 0x259a59bc86b10de) (w 0x30f42c0838d153e 0x21f43eb8ae70c9e 0x127c43984ef09e2 0x14f24b3c86d0942)) (q (w 0x2cdc22489671776 0x21a43fb886f10d6 0x127c2d48849102e 0x32341ea886d0942) (w 0x169c43a8c6b10f2 0x21dc43985f9096e 0x13bc1e2453d9506 0x2a0e07a87b492cf))))))) (q (q (q (q (q (q (w 0x21f259bc21106a5 0x5b454a886b12ce 0x205c43484610f22 0x148c2c649678a6a) (w 0x28642e1825a98d7 0x8041a44c8d8422 0x190c2f283650542 0x198420b88790d62)) (q (w 0x20c07e86ff08de 0x249c5a384e30102 0x3234432812712f2 0x258c33689b913ea) (w 0x146c39887250e4e 0x1e4443e816d09de 0x21dc4248461152a 0x205c43485a70b56))) (q (q (w 0x148464446b18896 0xe343a487d6991f 0x321c32787b506ae 0x16fc11881fd0b4a) (w 0x16142c681ed039a 0x14f448b854b0aa6 0x12841e787f710e6 0x1cc42ad8866990f)) (q (w 0x96c28d82610502 0x193c2bf835718a2 0x245c22584b715ce 0x138a2adc4a110e6) (w 0x119a628c5151376 0x13bc43e8c790ab6 0x17e40938c8718a2 0x21e423783cf0896)))) (q (q (q (w 0x10fc3588875191e 0x21bc25084970872 0x14f443989170fee 0x1692628c86b096e) (w 0x163423382770ab6 0x84450c8c8d04b6 0x1fdc2fc8c5110ca 0x10fc21c83cf10de)) (q (w 0x259c43b455b8a7a 0x21e42ad88490b52 0x21ac3588875191e 0x128424b8439087e) (w 0x21cc29e8917096e 0x139a2adc86f0fee 0x21e407e846f0dfe 0x2040418bdd10d6))) (q (q (w 0x21944bc8927024e 0x1c9450c89631372 0x2bb443a88490e62 0x1e442d385a902da) (w 0x1164217845b10ee 0x21cc1ea89610822 0x14f42fc84b7102e 0x116e437855b0fee)) (q (w 0x21b229ec5a91091 0x9e412d445b88b6 0x1ac624b847c8ab7 0x163422d854904bd) (w 0x2a7c0eb825e92c3 0x49c3a687b492cf 0xf5c4b0820f10ca 0x17e421e83e510da))))) (q (q (q (q (w 0x116c43580970016 0x193a1f2c86f0fee 0x103c1f2496185be 0x31e45de881287cb) (w 0xf1427484ef10fa 0x205c434887310f2 0x21bc5dd8bc9096e 0x17e4439886d0fee)) (q (w 0x21d443585a910ee 0x204e1f288490b56 0x1c9428d816d0fed 0x323c43c855d13c6) (w 0x21d422d83d7096e 0x21bc3c883d510da 0x204c225846108b2 0x16ac2d4887710d6))) (q (q (w 0x17e443983e51092 0x1456277851487cb 0x1f5c43e850b08a1 0x21b40938c651322) (w 0xa14433886f12f6 0x21940fe82610506 0x28642c585cb0fee 0x306422c85950a46)) (q (w 0x169c2d588771092 0x10341e7887310ea 0x16542a185c488a3 0x21f2285cc1908b2) (w 0x13a427785e90ca6 0xd1c27185d306ae 0x1c243368a230eae 0x49c2ae846f0e22)))) (q (q (q (w 0x7f4432886d10de 0x162c50c851d10f2 0x21ac1eb858517ba 0x111c12f48138fee) (w 0x289a5dec57f0a92 0x52513c55d08de 0x189c2ff854d0382 0x13bc513887915e6)) (q (w 0x21b44378c83024e 0xf3c1eb84b710e6 0x116c1f1881910d6 0x1634108886507ca) (w 0x16742cc887d177a 0x212420687f71026 0x114428588770b52 0x114622d84b70bf2))) (q (q (w 0x22285c9f31289 0x21a44378bbb09de 0x21e443684b7102e 0x5bc283400990d6) (w 0x1bac080871f124e 0x105402c840b0dfe 0x49c51384e7068e 0xe041c5886510ce)) (q (w 0x258c23788170266 0x1c2451187110cda 0x102e1ab887d0aba 0x1f5c08c876d0f69) (w 0xf8c40c80b30816 0x193c43b85a710ea 0x258c004887d18f2 0x12dc435855d0e22)))))) (q (q (q (q (q (w 0x12041f2845b07ae 0xf5443684a1093e 0x21e443985f908a2 0x2eec28b40098fee) (w 0x31c4bf440b89de 0x190c1d081dd044a 0xd7c6138345165a 0x1bae27782d5024e)) (q (w 0x1c7e3218ac70745 0xc24316862310f5 0x163c3218357075e 0xa0c2e685cb0aaa) (w 0xe412f476d896e 0x8441a7897d0066 0x1bac38f886506ae 0x21c45dd876d10ce))) (q (q (w 0x1b8c27785cf08b6 0x1c9c4fa87310cda 0x12dc20587291262 0x21f41f2845b087a) (w 0x21242d3887718f2 0x2464788750b56 0x21cc2fc83d510da 0x2643787f708a2)) (q (w 0x9721f2c0f51469 0x13bc31e440b850a 0x116e274851688a3 0x137a2fcc49715ad) (w 0x1c7e28b86eb9376 0x1db62738a25095d 0x1362409c2b9069d 0x2f7a26bc4d70796)))) (q (q (q (w 0xa1c53f44d99096 0x14f629e8876902f 0xec2161c2c306a1 0x25412e48198706) (w 0x25160f681d69097 0x25fe5ee8521171d 0x26ee15c85ff0bc5 0xd3a513c1c104b1)) (q (w 0x172a51ac35301aa 0x8e403d4a7f8466 0x55a563c14b029a 0xa9c2ea4b8f8232) (w 0x2ef617182c69777 0x154c2aa81b10cad 0x9e45224bc98a96 0x3cc3e04c518346))) (q (q (w 0x321e16f839a9907 0x274c1d24c918466 0x324e068819693a7 0xc125fdc20f17f5) (w 0x64c12f4c958396 0xc2c4e94c97832a 0x154c0f681d093a7 0x5f43df4c998a96)) (q (w 0x163437c85849937 0x327620185508df3 0x193c32684330a1d 0x32861718630993f) (w 0x162a651c2a70bad 0x292447e4ca58b1e 0x32a615382f2994f 0x29c2655c2e30c99))))) (q (q (q (q (w 0x3172292c3bd0a4a 0x27341794cad8512 0x19cc0384caf8db2 0x8ec2d240718cb6) (w 0xc401985528ce7 0x309e1338c268067 0x23a2535ca6b0c7d 0x158c2a64cb18bca)) (q (w 0x17ac26886669967 0x32d625086308ccf 0x15346088c4f03d2 0x32761ef8c9c996f) (w 0x4da631ca4b18c5 0x171206fc11b01be 0x17ec579411b8ada 0x193265dcc891973))) (q (q (w 0x14bc3b3859b06fe 0x2bd4317898305ba 0x178406c8cbb0c66 0x163265dc5fb0bc6) (w 0x12c265ec5870852 0xdb43f14cbf8206 0x1fec0b687949983 0x32245794cc3913a)) (q (w 0x331e27f8516998b 0x161a664c1ef0c61 0x2d9c4054ccb8b2e 0xbca666c8771462) (w 0x16a443b8ccd13ce 0x1b40d8815302ba 0xf8c12d8553025e 0x45403481970066)))) (q (q (q (w 0x163418482a106a6 0x161c11b823d0476 0x20dc665829d0a6a 0x82c65e83d5093a) (w 0x260c57a82dd0ece 0x14bc2f180d90c66 0x1b62f08cc50c5e 0x2bca14ec1031621)) (q (w 0x1f42036c06d0796 0x19cc1a949e782f2 0x1eb2339ccbd0b0e 0xa044534ccd8986) (w 0x3c37e4ccf8f4a 0x3a668c8f90026 0x1d9a669c27b04ea 0x207266ac27b04ea))) (q (q (w 0x20764458013001e 0x3c0ca819304b1 0x1845c94cd78026 0x20725c9c25b04b2) (w 0x28d45c9481d802a 0x335e00a8cd699b3 0x80c66cccd906a5 0x33764038cd719b7)) (q (w 0x201c00780130de5 0x184a66fc807002a 0x1944670c64d094a 0x29ae535861e99c7) (w 0x3c00980151041 0x20ec4ac4ce59142 0x24fc31049598bc6 0xd54116835099cf)))))))) (q (q (q (q (q (q (q (w 0x33ae290855299d3 0xd3a676c5210a99 0x7a412c4cef85ca 0x33846154cf183de) (w 0x30ba670c37f0b36 0x126423e4cf386fe 0x184e554861299eb 0x3142554c20704bd)) (q (w 0x166c2c34cf78b42 0xd4a67dc20719f3 0x33ba67ec203153a 0x184c3084cef85ba) (w 0x13bc27887ee8c23 0x33fe2c985c68c27 0x184c3f084ff11bd 0x1ea42f587a49a03))) (q (q (w 0x34162fd864c9a07 0x1f2385c70b0269 0x341e05380af0862 0xec2369c9f50da5) (w 0x8446774d0986e2 0x3436108858c9a17 0x335a594c5e91651 0x343e1b9837119e2)) (q (w 0x33c2526cd011499 0xcb41da4d118422 0x34561088a349a27 0x345e1b88d0b0761) (w 0xce01981cd04b9 0x972657ccaf073d 0x3466649802f006a 0x337a68dc3050602)))) (q (q (q (w 0x143a68ec27f04f2 0x347e2528bc1085a 0x8dc0d181a919b9 0x16ac3fa4cdd8476) (w 0x34860e781c91012 0x148c691c2071995 0x349616082b3002a 0x18c431984030e95)) (q (w 0xf2c3a586349a4f 0x34a669386150942 0x171a666cccd0ffd 0x19c1a84d2b83de) (w 0x34b617182eb1646 0x34be118823704b1 0x34c6145829119bd 0xf52699c377075d))) (q (q (w 0x2ee454a4d359076 0x347c3284bb98b26 0x158c2e34d1f8c9a 0x13942048a4e9a6f) (w 0x47428c87251372 0x5d4401880109e2 0xe3c3e8844b0f12 0xe241bf87f90ff6)) (q (w 0x201c2d0845d1a3e 0xdec3264d3988c2 0x34f62c98d3b8c12 0x2bd431a86451a55) (w 0x15bc6404d2b8ade 0x350640389171a7f 0x350431886450b89 0x15bc4038d2b122e))))) (q (q (q (q (w 0x35060be87ac9a57 0x34ca6a1c56f19fd 0x313428d4d45865a 0x5f41d086e1134e) (w 0x7bc1ab87fb0f5a 0x18c43278309065a 0x146a626c4b70ade 0x2fde37089a717ee)) (q (w 0x5e41d182610b8d 0x19441ab83810fa2 0xe044f38bf69a8f 0x12dc2c986511a8e) (w 0x34ca4f3c56f1a56 0x18ac4f387fb051e 0x279e4018d2b189a 0x181c0f7848d0b99))) (q (q (w 0x15bc4f38af50c6a 0x279e4038d3d19be 0x19325fbc3290c69 0x18dc1728c4d8b26) (w 0x130c23a46378c12 0xa9c20f80e107da 0x4e409b85190a2e 0x269c1a28b1301be)) (q (w 0x1b8436589b90d16 0x4741d086d90db6 0x2f0440087d106ba 0x200c0be8a9509d2) (w 0xc8c3fd87ad0fee 0x1ff440383090656 0x18cc2b68609100a 0x310466f86090c6e)))) (q (q (q (w 0x2a52070c9e70ff2 0x60c1d846378c4e 0x9845df87fb0526 0x1f4440184b70b96) (w 0x1fec53c8c649a57 0xf542cf8d2b070a 0x245c24f88010fa2 0x200c31b84e91782)) (q (w 0x15bc2b6862d19be 0x12dc4f387f9100e 0x245c4cb463781c2 0x279e31b80e1100e) (w 0x200c0bf89cb0a35 0x12dc4038d1f06ae 0x1e243fd83fd0896 0x984698828f0b86))) (q (q (w 0x38466f8cff132e 0x182454a40e18c6e 0x60a070c9e701c2 0x11941ea463788c2) (w 0x279e2b188089397 0x193a31bc6370b95 0x13bc4004a79871a 0x1f440b987ac98cb)) (q (w 0x100c1fc893a9a57 0x178c2ff84d29a63 0x7043798cdf0576 0x16a43fa85890426) (w 0x323c1ea8cbd1016 0x134e01c8521100e 0xb142c4c0110df1 0x337c69ec1c50382)))))) (q (q (q (q (q (w 0x17842f385ff1692 0x134c2a64d478a42 0xf5460c8cc50c4e 0xf7c2908807191e) (w 0x17fc5788cde89a7 0xf3c57946278a42 0x2dd466f4cc58a42 0x33144bf8cbb056a)) (q (w 0x1dec06c86f3081e 0x148426986270bc6 0x103463944d387c6 0x8c41068bdd0de6) (w 0xf7c1f1880709a6 0xf5423c86f289a7 0x134c2c68cbd081e 0xf7c1f18521100e))) (q (q (w 0x189e2b5854c89a7 0x2f742ce8d4719be 0x17fc1ea8cbd081a 0x201c26985e10bfa) (w 0x134e1ef83e30a42 0x138c25d84c51721 0x278c4dc84af09be 0x1f4427c863d0ef2)) (q (w 0x1ff406b880102a2 0xbac23487ff100a 0x33457985e90c2e 0x16644088b5308fa) (w 0x2f742c78433086a 0x201c1e78411081a 0x52a066c80f0a42 0x1d4c28b87d102ba)))) (q (q (q (w 0x1c444f1866d0e4a 0x200c27784c1095e 0x16a440544119022 0x10445bac5930b3b) (w 0x19c02e87f90fea 0x2f742c68b490426 0x11e440086f3081e 0x20dc3ff8469093a)) (q (w 0x1046290883b0542 0x337c2b38d3d0a99 0x16344bf82311692 0x18725c8c52117ba) (w 0x1f442aa875314ce 0x68c11781511822 0x1fe415082170f1e 0x337c2b385c88f1f))) (q (q (w 0x16043c78d231a3a 0x337c2b38bca8b93 0x200c26085c91996 0x5443e845c9881e) (w 0x1694421823d0476 0x30423c7c8110b1e 0x210e0d182070af6 0x7042a681f304b9)) (q (w 0x28844218cdf042e 0x3543fc85c90f1e 0x103c379897d0582 0x2e442048443086e) (w 0x12a430088011022 0x10442f085e90c0a 0x3341ea88371076 0xf7c3ff84d3101e))))) (q (q (q (q (w 0xf5c290880707c6 0x104626487d2819b 0x15941ea44d38f5a 0x25fa3e9c5950b93) (w 0x180c3e9857b0792 0x178c41d85ff1087 0x2f7464c8cdf056a 0x2c0358213041a)) (q (w 0x14842a981ed100e 0x1bca106c0cd1276 0x178c10b80d9039a 0x25fe2ff89bb0bc2) (w 0xae437981cd042d 0x26ee2f085e301b2 0x25fc4dd86051085 0x201c118858119be))) (q (q (w 0x24ec290855303da 0x1fd2421c20d019a 0x134c3ff4a678b52 0x11a459783030fee) (w 0xb8c174860316a6 0x26ec40785e90c0a 0x154c40381a912fe 0x134e10680cd0a42)) (q (w 0x3643a7c74f0de5 0x185c2b1859c92ff 0x8344bf85e31076 0x18e410582070fea) (w 0x154c0f684d319be 0x25fe066893b0a42 0x1d3c00682c11931 0x13a4328474f8aa6)))) (q (q (q (w 0x2e462ce87f49377 0x20442ce8d390b95 0x1fd43a785e712fe 0x337c11582070416) (w 0x7b4106884309a6 0x33449d85210aa6 0x73420786f2841b 0x164c40585a90fea)) (q (w 0x161c2c680cd0aa6 0xb12269c521041a 0x16760d481cb19ba 0xf2c30b85e314ce) (w 0x24ec2a981ed0af6 0x16940d4880b019a 0x8342c384d3197a 0x17f403648438a42))) (q (q (w 0x33449d856907aa 0x201c290820d197a 0x1d3c034878e92ff 0x20044bf82bf0ff2) (w 0x20ec2f0859d093a 0x15a41ea85fd106e 0x201c2d281a91086 0x161c06685531276)) (q (w 0x8342c68409197a 0x2f22269c4d30a42 0x1eb4260831301f2 0xad43ff87f71006) (w 0x1f4c4078cdf1076 0x201c26985631996 0x33449d855303da 0x134e290820d0b0e))))))) (q (q (q (q (q (q (w 0x1f4c66f82bb1075 0x154c0f688071996 0x8342c380cd1276 0x257a2cec4d30a42) (w 0xf523a7c3cb0bfa 0x166c3a78b530ad2 0x36415d85e119be 0x24ec2a981ed100e)) (q (w 0x83465e8587019a 0xaee2ce84d30a42 0x134e66f859b0c2d 0x134c0d486030b49) (w 0x178c41d83d50ad2 0x161c65e859d0576 0x24ec2a981ed041a 0x3364038521019a))) (q (q (w 0x8361ca81a9072d 0x194a15dc32718b9 0xc021cacbc1071e 0x11bc34c4397864e) (w 0x16761ff857a89a7 0x329a34cc3270c69 0x25aa3a7c8e30982 0x130c475478f8982)) (q (w 0x2302421c78f0f9a 0xc941da495b92b6 0x23324b5c27b12bf 0xc024bfc84312b6) (w 0x130c4744a6785c6 0xe241d74b538f96 0x18c12c4bcb84ea 0xc0406882c898e7)))) (q (q (q (w 0xe0c66f4c99860a 0x84c0324cc5870e 0x31ce639825c80cb 0x337a66ec43500f5) (w 0x337a69ec28f0512 0x20326a3c32d0656 0x352e4048d49819a 0x18d431884a118c5)) (q (w 0x353607c87ac98c7 0x11bc09a89690bb1 0x314e0af8c5292d3 0x353e25b863512fd) (w 0xf4c29784d50c5d 0x324a6a8c3cd0a66 0x354e1a88353041e 0x25ec3c4817f1005))) (q (q (w 0xa842f482ee82ff 0x4dc1a2864101ba 0xd9c34586cd13ea 0x25ee541886a81bb) (w 0x1d2a215c05f0855 0x5fc661474b8a5e 0x1e3e3c7895a82ff 0x46a3b3c0150ecd)) (q (w 0x6ac67b495b88ba 0x330e103855a9507 0x2cca60fc3cd183d 0x6442924b3382be) (w 0x14960d48ce08323 0x11d23e9c5310fa5 0x130c61844758776 0x1bee1dc86fa9863))))) (q (q (q (q (w 0x2de2670ca491a4d 0x6ac1ca4b7982f2 0x15662938558872b 0x41e083800d0211) (w 0x2fea084c1ab18a1 0x5f45f64bfb8022 0x2076445881c97db 0x185e41d86170bc5)) (q (w 0xeba628c36d14bd 0xe141d74cf7866a 0xeba6aac3211a4f 0x356666b8d578642) (w 0x356e1928321163d 0x7526aec9311561 0x171a6afc2c9001a 0x29126b0c52f0a62))) (q (q (w 0x33826b1c1cb037e 0x8140cf4d658396 0x81615a82c119ca 0x2e4a6b2cd650609) (w 0xfec2bd4d6780ce 0x20dc57943fb8a9a 0x1ac11582169ad3 0x18c2035ca2117ba)) (q (w 0x5ec3d64d6b85d6 0x18c417183029adb 0x35c666283b09adf 0x16926b9c2b50601) (w 0x325a65ec587197a 0x334c0098c97802a 0x1cca669c27504f6 0x23f40078013002a)))) (q (q (q (w 0x234409a88c09aeb 0x233a6bcc8e91aef 0x35f64658d7b8bd6 0x60a6bfcbb91155) (w 0x84466c4d81812a 0x24fe49f86229b07 0x9626c2c0cf025d 0x27043204d87840e)) (q (w 0x101c02349c1976e 0x362621a807c880f 0x335a6c5c0950155 0xaea6c6c37306e2) (w 0x33c1a842bb8512 0x36460a881829b1f 0x2a8a6c9c59316d1 0xafc4ac4aa3851e))) (q (q (w 0x365e2d086509b2b 0x1eb26ccc46f0ba5 0x184462d4d9b8992 0xdc0824d9d8b42) (w 0x23e42f589009b3f 0x17ac6684da191fa 0x4c00a87331386 0x662399cda1001e)) (q (w 0x14b40078013002a 0x368615887669387 0x31726d1c0150325 0x17ac4854da584ea) (w 0x13e446d4da7921e 0x1a8436a4da98fd6 0x36ae13d83ae8dab 0x1a40974dad865a)))))) (q (q (q (q (q (w 0x4d2034ca3506a6 0x15242244daf81ea 0x115428c4a5194a2 0xd4c1be8da09b63) (w 0x24412f4db386aa 0xa1c1468da08123 0x36de15f834e9b6b 0xc0a6dcc4b70d31)) (q (w 0x36ee15f8c09006a 0xd40e18da10605 0x9b613686f09b7b 0xdcc1058db70a49) (w 0x370626481349b7f 0xc126e1c4551285 0x18d26e2c031005e 0x11226e3c3ff07fa))) (q (q (w 0xac430a43e187c2 0x18454e4dc9857e 0x72412f4dcb86aa 0x347668e82589b9b) (w 0x9626e5cdcb069d 0xaf41a74dcf95a6 0x32f411b85869ba3 0x37560e583009ba7)) (q (w 0xc0c18281c51b41 0x138c59486409baf 0x145c4cf8a849653 0x2b065608698933f) (w 0x9ec5134dd98ade 0x16a44b987f51bb7 0xdd469549739016 0x377e2d388089bbb)))) (q (q (q (w 0x34724b9c80b12e6 0x20242d587f50422 0x2d5a3fac1ed0ace 0x171c2e6858f0896) (w 0x37744b9828f0fea 0xdc466f83570672 0x204440184ff06e6 0x1fd61ba87d106ee)) (q (w 0x18c44b9cabf0c69 0x3776196856b1a3b 0x195a6edc2111bb5 0x195e18984c901f2) (w 0xbd26f0c32d0c61 0x33c44e14de3854e 0xcac4e14de599de 0x270a6f0c6311bc2))) (q (q (w 0xd426f3c3230652 0x32dc5624de986f6 0x1ec2562c563189e 0x3c3e28013002a) (w 0x2c3c3274c4f8f8a 0x540078194961f 0x37ae1598300996f 0x30426f6c1170fc1)) (q (w 0x6545474def8ac6 0x270c00a8013001e 0x313429986091be3 0x2d7e1d7828916be) (w 0xe2430c8ca71be1 0x350a5afcb5f070a 0x18c25afcb5f051e 0x49c6f64d438bf6))))) (q (q (w 0x37ce1bb834e9bdb 0x19326fac5ab0ded 0x16ac4784df786ee 0xcac6fa800f1bf3) (w 0x4a6facb5f065a 0xcac1968df51bf2 0x37e400a4df596be 0x2d7c196832b1bea)) (q (w 0x270c19382411bde 0x37d65af832b065a 0xa0c6fccd6119ad 0xcb41958df5163e) (w 0xdf596be 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14564114486),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(20,2988710328605905862662),(25,1040455770549117063),(50,129754184671371),(52,914334090999971996),(53,8966180596340978229422),(54,1121530463943147702),(56,1541626551262151097847801211600902),(57,1139547611231781084),(72,788223404419457159),(94,1425454),(102,16309346334),(110,69289822828910869351608530264234631194),(111,703177750965524787600633831443),(112,1139547611097038878),(131,1491095),(132,9150670557827942441133),(134,381162111102365693441758055586132855504904),(141,1121528814205796553),(154,12618090910408166268950),(191,12886081569),(197,10847144907794660253702),(200,29922832695026112912244742),(201,91819019944070),(202,94018043199622),(203,98416089710726),(204,124804368777350),(206,14905419600110310195234),(207,95117554827398),(208,99515601338502),(215,23757373539),(221,14351810109017361276934),(222,1468229558448218118),(227,623993417178057513059625566343),(232,819750800968704134),(233,1035927981531660455),(234,1035923583082487942),(235,1035927981128999046),(242,128452205509049651562856456),(245,15838306347),(256,1342097980676988938),(258,4929100957977402469016370397888576),(262,1135012671898730652),(267,837765199746654346),(270,127008761110663),(309,864786795631353905),(310,18777373889419200718953653516160606242),(312,37783396492999085485949016),(333,1080969475564880016),(334,26296202859679909463449614),(341,11289668611578937106450),(342,11289920813158069854226),(343,11289920815357093109778),(349,9187564022332975931565),(353,1094478076094660755),(354,837769598330101906),(355,1089971177462849682),(356,1089973376486105234),(362,114859759342597481028821024),(364,517249969341432039186687935647780430217282),(394,11806208973589042167833),(408,136352328261814),(410,136351858475181),(416,1121528814205984976),(458,9335151509361906786461),(459,1121502422369714342),(482,19109721485375914416294164928141738016),(483,14794739153262386675778),(494,136355079839911),(496,936859786657513607),(498,26599578080260235488075790),(509,9150666051479267508390),(515,128104380047494),(517,1085463728604979342),(520,4464634531228745654297),(533,111611974123661),(552,14020088509751603503195),(557,1585388571379564576),(559,125358554357905),(569,12470404365078758055954),(570,282280555275775397087943393298),(571,12470512453668838203410),(582,132506453704913),(617,34760011924705551143452694),(619,2031833),(620,511805285337479959051515661745160391819330),(624,127558852468871),(645,12654903332112488210463),(650,12987070831177367224400),(655,1621353595046060072),(657,16242229475),(658,1139547061408456877),(670,131953610571830),(684,2454431560583041301546289728946210),(685,1085463729074946190),(686,12618090910408166268998),(688,13282160193960348811304),(698,1117024664621465768),(699,1080992019110232232),(700,1117020816129196200),(701,1117024664621220008),(708,1017924578943811731),(712,1639371844329504812),(718,1117024664621293736),(722,1135039063399170220),(726,213862528630830),(728,93696068076206599713513494),(732,931027628072796158036596424736),(740,8892380109250076770508),(749,309521584070535900715876286496),(758,13872496542212319518776),(759,284753715345052483775252078606),(762,13724918087124272185396),(763,13724936101522781667380),(764,14564352151),(775,1135043461982863572),(776,9150688575525389566132),(777,1134992874514653275),(778,1135041812513849524),(779,9298276039463032750258),(787,1121523315976249510),(795,1085497264380846236),(810,14351864145614343323654),(811,4464580488031405129753),(812,14499438098204019736582),(813,14647012050793696149510),(814,14315123789751604543522),(815,2312442300355490579888528234397714),(816,14942159955973048975366),(817,15089733908562725388294),(818,15089887040847405711394),(819,309521584070576447955929595929),(820,3481969),(821,3514655),(822,3547451),(823,1445753894462185570),(824,3285257),(825,9298240001317547622554),(827,3481873),(830,3318037),(831,3350805),(833,3449113),(834,3514649),(835,3547417),(837,3416349),(838,3514653),(839,3547421),(840,1044962120431968425),(844,1121523865061171383),(845,106114683740217),(846,2271889873848535090615370251567138),(847,14647165183078376472610),(848,14794739135668052885538),(849,14499591248083033849922),(850,222108865839150),(851,102816082608267),(852,3186983),(853,14462706746241732370438),(854,1562782060006162458),(855,29319808829438021958082586),(856,14564352146),(857,3350827),(858,1364621477110235174),(860,3186995),(861,1062973769357050028),(863,3350835),(864,2892087),(866,69823878667341090608521391),(868,3547447),(869,3383611),(870,3416379),(873,1878131345130750012),(874,11695686131284848214050),(875,80273610948675),(881,3547457),(882,3187015),(883,2028448957264014187361744988487686),(884,14647165200672710262850),(885,1589821252104241226),(886,3318087),(887,14942313105852063088706),(888,15052993570294320398402),(889,80273610948638),(891,1035908187906162790),(892,1017924578943811722),(893,3689727158897085054986),(894,1089951383434608754),(895,2804242887868810346502),(897,3187027),(899,101167352135815),(901,284755528881373903497283764246),(903,134702725243034),(905,11437373169657520209951),(906,2842911),(908,3514715),(911,29319845736440270149992480),(913,1080944184179867760),(918,869297544366366874),(919,702641815480746012),(921,76171477310752275358351477),(922,132505111208081),(924,3481959),(929,1783487032405360684),(932,26296350451642499535708185),(933,1080992019110232231),(934,3579060201952221806617),(935,125906430140503),(936,10551929440923711381518),(937,11585118278274758623261),(938,1135043453391888414),(939,3416435),(940,3449203),(944,12618009843415447429145),(947,1026919683100868776),(950,27506309415048039130251290),(951,86441553801713006451875865),(954,11806208973589243494429),(955,1085489020191482032),(957,1121530463808970968),(958,1562766664964194318),(959,1121530462130938039),(962,37782510927659966457446429),(966,11326598117525976858630),(967,991321),(984,80273610948632),(1001,1085497817962438868),(1002,1139547609419415733),(1017,1896081970556502072),(1018,106115557187614),(1033,1094478076094881962),(1034,86441553801710807428620317),(1035,869289846577012881),(1036,869295895300276381),(1038,837768498281513018),(1040,864771402066083904),(1042,626472622171585122908373622984),(1044,98967590600790),(1046,80273610948698),(1048,80273610948704),(1049,7822338331537795268742),(1051,133605831188693),(1053,133605831123122),(1055,37782916774058281436413978),(1057,16643727447),(1059,1135006073687965820),(1061,96768768655505),(1067,1139547609687883957),(1069,36574286156395326617550880),(1070,76473745668182069678473425),(1072,16926990841650492131713038),(1073,100067437764751),(1153,8855473062466563088465),(1163,125359158403281),(1164,16108011694),(1165,3383583),(1166,19647258394216945615552526),(1167,1445673074652561430),(1168,125358554308808),(1169,1292568831210160160),(1170,136355548889177),(1171,10551947470165694996502),(1172,86447346525242053827764246),(1173,299610809205174961963494801433),(1174,19647110820264355939139598),(1175,102816283074587),(1176,3449209),(1177,36573843362462369216593952),(1178,1445722008624889912),(1179,36574286156377732283760672),(1180,1292599621294161976),(1181,133606233923782),(1182,114362766901263),(1183,36573843403009611417452576),(1184,1121529911972389045),(1185,36574286124865180886564896),(1186,1049465169229701254),(1187,136904701657289),(1188,2892063),(1189,1589788262728384526),(1190,3088695),(1191,309517654212968340240143351840),(1192,1585381974309797920),(1193,1589803657770385434),(1194,1080943081916342302),(1195,100617260703894),(1196,9298276039463032791218),(1197,136905372827849),(1198,100617260548153),(1199,869295345208991904),(1200,1139544860908757171),(1201,3547423),(1202,102816082608270),(1203,8486322025257252274310),(1204,34760233285634986286137366),(1205,869295345141883040),(1206,11806425149669892284448),(1207,1080949679992873053),(1208,86441553801713007995387935),(1209,76171514217785310546690228),(1210,101167352135703),(1211,12987016787981636935697),(1212,10551947470165694996494),(1213,100059182260247),(1214,1094477525801844870),(1215,2031705),(1216,11437526296992653131814),(1217,837771247731761298),(1218,11806479192865622130736),(1219,1080959577744744497),(1220,950360688727310483),(1221,10551974489564368805902),(1222,2028466291749516060052333485178886),(1223,139104596893867),(1224,37781330205425513064038426),(1225,1445688469694595114),(1226,1400637078378823694),(1227,139104396050640),(1228,1044962122311065775),(1229,1139547611231568050),(1230,139104396001482),(1231,309521584070576447957808676896),(1232,1139513522008596634),(1233,80273610948694),(1234,1292601819780579388),(1235,3514721),(1236,2892097),(1237,1445708812874547232),(1238,1085473625417785504),(1239,3449143),(1240,1896046233139855382),(1241,1292586425543950368),(1242,3121473),(1243,56826413437437686706446470),(1244,3383643),(1245,139104060145757),(1246,1139544311153000629),(1247,2580767),(1248,309520072064724675183499272221),(1249,124806650757288),(1250,2028448957264014187371642338213922),(1251,1139531664957218976),(1252,1040432131049119914),(1253,8892357580805304320145),(1254,3383607),(1255,36574286084320138514333728),(1256,2629943),(1257,19647073926779507122053142),(1258,1414228693312036890),(1259,2810167),(1260,1292563883072208918),(1261,16980418780),(1262,3449175),(1263,2810143),(1264,26599578080260235488083990),(1265,3383639),(1266,3088727),(1267,1121528814003601438),(1268,1292563332980850710),(1269,869298093920985248),(1270,1139516820342284448),(1271,1116998272918667321),(1272,1040432131183337622),(1273,2892119),(1274,3416445),(1275,9187573042176412975271),(1276,1116998272918749241),(1277,7121294490094010843182),(1278,1044962120432017583),(1279,14315123807345938333762),(1280,16980418748),(1281,86441553675596823252877329),(1282,846779546028261515),(1283,9187573055923462799573),(1284,1585381974309830688),(1285,1139547611231617208),(1286,869297544769192109),(1287,133606032556210),(1288,16309330098),(1289,846779546229497995),(1290,103366643826827),(1291,102816149790886),(1292,129755929600175),(1293,1085473625686343855),(1294,1400652473420890154),(1295,1139547611231699122),(1296,133606502359210),(1297,3416411),(1298,2842967),(1299,1040428282691272873),(1300,133606166642866),(1301,9298280537558256320614),(1302,9298028305192797995054),(1303,1139547611231748312),(1304,1121524407836917846),(1305,1040432130981970062),(1306,103366643761299),(1307,9187577559523492823249),(1308,1089997560506671187),(1309,1134992872366907451),(1310,8929061886975671803965),(1311,783706608773414958),(1312,85768349671451),(1313,16309330130),(1314,74962293209726508034556072),(1315,869297544702107818),(1316,16711983288),(1317,132505715417264),(1318,16912711773),(1319,13557538989),(1320,5111761502976456159723668949491854),(1321,131955691233424),(1322,11806208971939372072977),(1323,3039547),(1324,3383667),(1325,7084382987553988771984),(1326,1715907196183052320),(1327,37783211921949166198521888),(1328,2842935),(1329,103366643761203),(1330,9298010295746184970396),(1331,1103483076057931942),(1332,102816753819802),(1333,37783396497499936803749944),(1334,53332085841953),(1335,1116994424628740273),(1336,2028404384168011861222355525255174),(1337,1693481561117065272),(1338,13872496542762679066649),(1339,47283362537527),(1340,1139544860908757149),(1341,66526225375289),(1342,136343804387383),(1343,1085497266528559277),(1344,6863008486290155315225),(1345,9335169526511208620205),(1346,14020088512500852293692),(1347,3121467),(1348,15167873163),(1349,11806461178466844147744),(1350,126457864372369),(1351,139104396001450),(1352,102816149790862),(1353,139102985822269),(1354,139104597450972),(1355,66526225309751),(1356,1445686270402904086),(1357,139104060407989),(1358,103915594293390),(1359,96218677321870),(1360,11585073225236054728730),(1361,1085473625686335657),(1362,1085497268072218825),(1363,72846340947973834312122568),(1364,96218878623886),(1365,1121523865061171369),(1366,2028463815567242959403672777801746),(1367,1693488158186602552),(1368,1693481561116835896),(1369,113647919311264158063460408),(1370,1139544860908855483),(1371,5050916748228279694518374927654944),(1372,1080943079768596527),(1373,1396207697464320022),(1374,9150449786876590481433),(1375,1135041812513890484),(1376,623997044361371742119478616244),(1377,7084401006900703273116),(1378,5050916748232080304823492670832814),(1379,544755278406032920444406988938),(1380,1116998273120764077),(1381,134156727935154),(1382,76171514204266814009647305),(1383,13872496542762007986201),(1384,113643639274792352479641625),(1385,1121515066820534441),(1386,96218408665227),(1387,14228807831),(1388,8486326530506415587462),(1389,106115020226720),(1390,8855306449626147848336),(1391,9150454358654328406176),(1392,9298280542513307254996),(1393,1094477526070542490),(1394,869297544030929050),(1395,139104060383445),(1396,85767678812187),(1397,29319845722916825407553568),(1398,12987016787981636993041),(1399,1094477526070509718),(1400,1121523315976634537),(1401,134156727894228),(1402,136905573990569),(1403,6715398548333900587023),(1404,1589839395724034140),(1405,1292581477406097430),(1406,1292586425544015904),(1407,29319845722898681519357974),(1408,10551929440923711389721),(1409,11585118260681431556122),(1410,1094498968359362743),(1411,27808651491856696322809878),(1412,693282995252667918627511648273),(1413,1292566082363932698),(1414,30831261152755906758393862),(1415,139104597278893),(1416,16926990841650492131688462),(1417,12765561280206010277917),(1418,11806479192865420607517),(1419,596758433233301074223644999712),(1420,1085497268072095913),(1421,1121528813870252208),(1422,29319698144468883111936022),(1423,810743601982406702),(1424,7626978365443625745080110658355225),(1425,134702725243050),(1426,29319698112917294823981078),(1427,10551803340134145040406),(1428,7708172377343631389729685710012442),(1429,12765709902292852490266),(1430,29319845736440270149648410),(1431,116009685147786),(1432,1099011914909311159),(1433,10551947485558790660121),(1434,15167996043),(1435,103366643802266),(1436,26599578080272879938953242),(1437,309514329630174497402702397472),(1438,1544765462205054998),(1439,1292563883072307222),(1440,16926990841650492131721238),(1441,129755929501835),(1442,3514711),(1443,12765561280205473407007),(1444,1094477525802115206),(1445,1562802403186180128),(1446,100615380738099),(1447,1544752266454679566),(1448,26599578134303431016497166),(1449,133048558100567),(1450,18943527341844850648433164718503567378),(1451,37782916796576829731733536),(1452,1085494518957400233),(1453,12987052816778924392473),(1454,846779546028163211),(1455,1139547611097211064),(1456,109413756493959),(1457,8486331036855090659496),(1458,10588976081698453446681),(1459,10551929453568162258970),(1460,1139540462862344379),(1461,2515308503280075497729613917339700),(1462,824256049930616982),(1463,1950094376806318112),(1464,869295345343209638),(1465,1044962122311065769),(1466,139104126099486),(1467,1121529913046130869),(1468,4612122915974116933661),(1469,37783211921963461326110746),(1470,1116992769119412278),(1471,299616249518986732073845473305),(1472,106115489857593),(1473,1292583676697788442),(1474,104576400452743212436971546),(1475,940939013525403965817992208413),(1476,132505111232685),(1477,284744042757759830836367278102),(1478,1139544860908806301),(1479,10551947455322220896270),(1480,16107552798),(1481,792729753094414482),(1482,101167351095319),(1483,13318999627365622546498),(1484,36573216146123571549315086),(1485,12617969311018800898073),(1486,849303339624973870246088081440),(1487,277331515718236839119298248748),(1488,13651113095330674655303),(1489,10551929440373620023313),(1490,710650428004830577800832614425),(1491,4021727996733640753158),(1492,72542670448848202592682128),(1493,1666430276203339874),(1494,1085473625619144864),(1495,9150404751430072582169),(1496,1288114707726852118),(1497,132506721845421),(1498,136903694680181),(1499,12765709898993713274909),(1500,139104395952309),(1501,13651113095330338922551),(1502,1103514961828012178),(1503,29319845722916825340444701),(1504,1139536064882999453),(1505,102816284008602),(1506,309514329630138468605683433504),(1507,1558357077675171922),(1508,571996609764109550677930729494),(1509,1139516820946280621),(1510,11806353092076122865689),(1511,1589900968979234908),(1512,1103485275349622938),(1513,1085473625686147217),(1514,13652184952592550117426),(1515,132506990485703),(1516,132506990485680),(1517,76171477315283916290687186),(1518,133606502359242),(1519,931043344219167655751412547668),(1520,1139544311555596466),(1521,1040432681274646678),(1522,869298093987963025),(1523,2515266406971510306941989988876316),(1524,1715924790516842528),(1525,37783211944482009621430304),(1526,4464548965583463874585),(1527,1589806406616678432),(1528,9298240001318688735419),(1529,133606166577322),(1530,1139516821147566234),(1531,1121523865061089449),(1532,1089975025887764626),(1533,8929066404873044705419),(1534,29319845686869884500394006),(1535,139104395927753),(1536,103366643654795),(1537,103366643785882),(1538,106115422855322),(1539,10588994098295986184221),(1540,1094477526137757862),(1541,626470505333424719107692363808),(1542,247603725590029681966163705866),(1543,1121502422705299632),(1544,8560329705972183711912),(1545,1139544862318362829),(1546,8929061901822569136274),(1547,136905573728345),(1548,16175087821),(1549,9187564044325960188108),(1550,96768768458795),(1551,9298280542513911234761),(1552,76171514204260216671240372),(1553,123615100291544634567647238),(1554,11806479192865622130720),(1555,96718677547955175890878481),(1556,1139547610493149365),(1557,139102986395821),(1558,1139547609687875765),(1559,8929070911221921120426),(1560,3579060207452397232153),(1561,842273746773524627),(1562,1121529912375042229),(1563,1121515068766740661),(1564,842273747780214938),(1565,1139540462862180509),(1566,139102986281117),(1567,11806479223652350337056),(1568,1139547611097399465),(1569,139104395853929),(1570,7084346957107501006992),(1571,117269494144196338226946082),(1572,96768768688273),(1573,122407096840658888262115334),(1574,139104597450940),(1575,98967590600728),(1576,37783211921949165929889821),(1577,10551785325185745502233),(1578,1777869),(1579,1094478076094898330),(1580,1121529911972421813),(1581,1139544862318100653),(1582,869297544769175725),(1583,73450729886136926427529384),(1584,1080992019110232241),(1585,75264524669134864467296432),(1586,68725987057694),(1587,139104597016749),(1588,103375185313602399407587400),(1589,133056343654570),(1590,869295894964699280),(1591,121509726724252),(1592,10551929453568162258958),(1593,96768768655499),(1594,869298094524833937),(1595,1121502422705299616),(1596,1139543212178481356),(1597,122105197422654854925770786),(1598,102816485294234),(1599,15975290227836303171606),(1600,1085495067505270953),(1601,52780249374743),(1602,1103488023927365792),(1603,9298023808193931870364),(1604,133605831155925),(1605,1049435481946013865),(1606,8892272006913349509262),(1607,133606166700245),(1608,9298023808193931911324),(1609,98416425255046),(1610,1040432681274695830),(1611,564555066033151200969620537478),(1612,8929061902373466046630),(1613,53332354277409),(1614,127008157278374),(1615,1139544860371943580),(1616,1121523862913589427),(1617,13651113095329265180727),(1618,13557383277),(1619,15369437304),(1620,11437499272096421175334),(1621,1139540460714762419),(1622,1085473625619234989),(1623,19647258430258388293517350),(1624,1098993769745629280),(1625,1121528813870399654),(1626,1121523865128444088),(1627,8412526040113959207050),(1628,1139547611231699156),(1629,1139547611231699126),(1630,1135039062660710570),(1631,12617969311018801094687),(1632,702630267789516861),(1633,132502896615566),(1634,869298643206905886),(1635,12987070831177165439005),(1636,1121530463204548777),(1637,132506319167658),(1638,6510288926),(1639,8929021365024385925136),(1640,8929034874177625145458),(1641,8412584591307564245134),(1642,68915892971992665942253714),(1643,8412526042313250930856),(1644,846779546095444138),(1645,846779546095444141),(1646,1067447679351627914),(1647,98967590600734),(1648,9187577558973266985127),(1649,9335169527061367193780),(1650,864790096045736000),(1651,36574286124867380446691360),(1652,102816283992218),(1653,133606166544550),(1654,133606233923750),(1655,102816753819818),(1656,101716571013289),(1657,76473487157030168680571050),(1658,14832787602),(1659,9150454358654328373421),(1660,139103388934314),(1661,139103388950701),(1662,842269349196808334),(1663,139104396050608),(1664,138548934877277),(1665,9298248963432396005392),(1666,1139547611231781052),(1667,435806883542358030672054009992),(1668,869297544769216672),(1669,102816753819823),(1670,124258371461295),(1671,564558995558641345920847175850),(1672,102816753770665),(1673,1121502421899878560),(1674,103366643802259),(1675,869297544567840928),(1676,806241102067851402),(1677,6789226074625692450954),(1678,9298280542513306992820),(1679,9335115476167445512380),(1680,100616522227742),(1681,132506319184045),(1682,596756620582720688440323932307),(1683,1139516820946329776),(1684,5111783787408652626005323712725159),(1685,85768416796702),(1686,134702725243019),(1687,130303873360038),(1688,133606166700233),(1689,1139516821147680944),(1690,8966144564796388343986),(1691,1121528814205984944),(1692,1139543210903052318),(1693,1139547610761617589),(1694,1085473625149415454),(1695,1121528812326559913),(1696,53330676293662),(1697,1139547611231748280),(1698,9335174003719671251113),(1699,1121502422503882782),(1700,15503081502),(1701,7651246110),(1702,47832447041559),(1703,15570763865),(1704,2040037),(1705,6936818041062713122950),(1706,1139516820879220912),(1707,869298094457921712),(1708,564558995521729838427049132200),(1709,7121276478999942758446),(1710,1896143544348508216),(1711,599232499111751435999570624679),(1712,16175112368),(1713,614091105974070521880817033383),(1714,75264635363083714307678358),(1715,792729752087707787),(1716,134156727894237),(1717,1121523863249158325),(1718,53328528785425),(1719,9187523484988258820246),(1720,7121271967153038532638),(1721,1094475876803190950),(1722,1116991675178483832),(1723,1540294300922478614),(1724,1540364119910842390),(1725,1134973634403524694),(1726,1135040155125456982),(1727,8892321541011289374784),(1728,96218073235599),(1729,103366643810479),(1730,85772310077578),(1731,96768768712870),(1732,1067447680156934282),(1733,7674638264414590042248),(1734,68915893012529460567990440),(1735,846779546229465235),(1736,66497856779740531735527564),(1737,1139543211641413819),(1738,76171477315281164759933111),(1739,1139543211641372845),(1740,13651113095330339184727),(1741,66526426882078),(1742,76473708765689468830515373),(1743,13355901074),(1744,8412557571359201657000),(1745,68915413320611904489603206),(1746,869297544769167533),(1747,9298249016208954138736),(1748,1089956880120168541),(1749,869298094524981417),(1750,1121502422705234089),(1751,103367400738063698075312153),(1752,12987016787981905428497),(1753,68915671624569631903293594),(1754,68915893003520062491336849),(1755,1094478076094898346),(1756,1121523863517585497),(1757,1094477526137757831),(1758,68915671629080378624761991),(1759,9335169500120043937965),(1760,103367622207080622914215958),(1761,299616552525231908976138125329),(1762,101167351849095),(1763,136903225057464),(1764,9298262511619103187123),(1765,6899884020519922909323),(1766,824254950485901447),(1767,75263602093209058765250726),(1768,846779546565165203),(1769,1135039062660751530),(1770,1040432681274720431),(1771,69823878640316744065187990),(1772,5111783787408689352836095596200105),(1773,1040437629345456297),(1774,76171514204268461733347497),(1775,15435964446),(1776,9187577554575019221164),(1777,11437499272096421175318),(1778,8375664084311025746090),(1779,1121521114201645228),(1780,1139513522210095258),(1781,828762948898177171),(1782,85765866643483),(1783,75264524642109965081100456),(1784,9335137994163635978408),(1785,1139516821147631786),(1786,1139547611097211052),(1787,1139544861982597307),(1788,8892141388229699272872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2048908,get4 s2048908 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2048908 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d7c2e3862918b5 0x164c6fa83890512 0x1ef4430886a9beb 0x40c07987bc9bf7) (w 0x37fe2d588c69bfb 0x235a700c5ab0f8d 0x16ac4824e038b56 0x381e2d589069c0b)) (q (w 0x4c00a800f1061 0x53402d807a9c13 0x49c3e8405b82a6 0x4643ec4e0b823a) (w 0x1fe407a88829c1b 0x37f44bd4e0f8f6e 0x5940b4879c92f7 0x5e00980169bfb))) (q (q (w 0x1bda704c8e31c11 0x23c40098015001e 0x384e1c283b09c23 0x1f2a668c01519a1) (w 0x11842e64e158626 0x24e649c8c529c2f 0x1e740bf82670745 0x40c17b4e19913a)) (q (w 0x387608b8c529c37 0x33e270fc2b917c1 0x82c6db4cf98416 0x388e0b387c09c43) (w 0x389618581670741 0x2aaa21ac4350b49 0x27e470d4aab8ad6 0x200c46081b110de)))) (q (q (q (w 0x239442a825f1466 0xa524fcc5a70b52 0xa9c232886f13fa 0x15945ec8aa517ae) (w 0x109c2878bc10baa 0x2ee42c5851d0a46 0x6944718593151e 0x36625ebc8e90352)) (q (w 0x11142c688c10a3a 0x221c5eb88e713f2 0xbac17185e9069e 0x180c47486090c1a) (w 0x103c2a2858493f3 0x164c24682170b8a 0x6a4471860d13f2 0x6941718b630602))) (q (q (w 0x239c3ad86c705d2 0x27e642a88d10b52 0x11842c385450b89 0x18fc70c81fd0b1e) (w 0x27e4476835f068e 0x239c40188d1024e 0xc0442a85e90b52 0xba40d282e316c6)) (q (w 0x22743c086d10dc2 0x363c0c949f9910e 0xc0c01a82eb1a5a 0x2f5e17182e90602) (w 0x36e46bc49f993f2 0x1bea696c5ff0ac6 0x12ec27184e7082a 0x23a46bc846f098a))))) (q (q (q (q (w 0x12ee46888c111c2 0x180c3028ad717b5 0x7fc69688eb0976 0xa4c3ce8085049e) (w 0x288c4ee85a911ce 0x49c49386930d2a 0x574130880311a2 0x1adc4fc83b1075e)) (q (w 0x2d8c42a82eb11c6 0x3ac18081b1034a 0x221c17482e30606 0x388c44e44bb97ae) (w 0x2344493815d0762 0xc0c07582eb1006 0x12ec33582e305d2 0x172225dcbd7110e))) (q (q (w 0x23942908c111832 0x238c2d485ab11ce 0x35e2262c60510aa 0x174c25b875b168a) (w 0x37bc2b1851d0c6a 0x234446088e908de 0x99c042892c8b93 0x23ac20887c08c0b)) (q (w 0x694474846f0b92 0x12ec43782e90bd2 0x16ac47285a911ce 0x131442a88d11182) (w 0x21bc64184bb034a 0x328a25dc8030976 0x12344cb44c588de 0x136c32045c98c1e)))) (q (q (q (w 0x1d5c4fa83450bae 0x1afc3b244db8d9a 0x17d616982ad0bea 0x190428b85e9182d) (w 0x14cc297862e8c1f 0x2ae413588a48d6f 0x1afe0f7829684d7 0x9623b2c2810765)) (q (w 0x27024fcc34f05f6 0x17924e0c36d09f2 0xa1c1d94ab9857e 0x2b260d48ac897b7) (w 0x29c2356c6ad09c9 0x12cc31181e1003e 0x278c49883a50222 0x1c9439486e30d0e))) (q (q (w 0x2fb428b835b0e62 0x146c34187289907 0x1414071841b021e 0x308c32a87210cf2) (w 0x45c091811f024e 0x56448d86808a0b 0x141400f80250222 0x2e7425884b3090a)) (q (w 0x3d464184e911be 0x49c46988af1056 0x14160b3811f0246 0x9423b8c230e09) (w 0x278c0ac84b10966 0x176c1d086d91236 0x320c28284fb06be 0x234c091811f02ce)))))) (q (q (q (q (q (w 0x3d4093882b115e 0xb6c341810e88ef 0xd6418a89cf0dba 0x22fc46880f508ee) (w 0x11de3c78167024e 0x55407589d5060d 0x1b640f4891b0d96 0xb2c1ac8315066e)) (q (w 0xcc61ce833102ce 0x19e41f880e30225 0x14c33186550de2 0x269c0ab83470a36) (w 0x13ac48d86cb0d06 0x1b7437084f109da 0x59c1d08bed0db2 0x2712029c0f101da))) (q (q (w 0x189419b83ef03b2 0x13ac32785e905d2 0x145c28d84e909da 0x1b743708931134e) (w 0xd661ce86190612 0xc242748aaf0c9d 0x19d4137808a8a0b 0x195432c865d188e)) (q (w 0x2d1c07680f100aa 0x258c4dc815502ae 0x59c28b87310e4a 0x195404388508117) (w 0x3c403f865d04ba 0x55c0ec81e901da 0xba44b1833702aa 0x13a4282864f0ee6)))) (q (q (q (w 0xd641d282610116 0xd5c1af835b119e 0x59c1ce86190612 0x22e41388c3115a) (w 0x22c1d08053123d 0x230c41388c1117e 0xcc43c78167115a 0x14e30c830908ee)) (q (w 0x114417844f1649 0x19ec33886a1078e 0xeec1ae835b01c6 0x12541fa801f0176) (w 0xe841d2852703c2 0x44408784b10966 0x277436c86230c42 0x1a5448d89310d06))) (q (q (w 0xcc402980f51602 0x1864184878f08ee 0x25ec5c5404582ce 0x72c697405390d6) (w 0x8f411b80ac8117 0x23344bf892a8177 0x55a137c7bd1182 0xd660938331810a)) (q (w 0x164223bc0850ffd 0xc745e645058e8a 0x13f427d86f08c4b 0x19d627788be8ce3) (w 0x372a382c97b0ffd 0x4ac4d14721841e 0x24ae0b387bc8e8b 0x2abe1bf837b1051))))) (q (q (q (q (w 0x2e2e4658d7d1775 0xe7a5ddca6d1181 0x1aa40c54c83936a 0x1aa61038a208317) (w 0x1ef2651c4ef0a31 0x2eac1a74d2d97da 0x25c4d14bab94b2 0x175452b83429b33)) (q (w 0xfb41128b9e94af 0x145c32184830826 0x269c3bc84e30a32 0x1ab436886cb0e32) (w 0x13bc0938991068e 0x1ef26dcc16f06be 0x372e36586d91c4a 0x22b470ccdb9117d))) (q (q (w 0x389e44c81fd1186 0x231a714c1230ca9 0x38b62908e2b8b4e 0x22fa713ce270bc6) (w 0x158c3184e2f824e 0xd7c6e583429c63 0x5626e5c86b1132 0x308c07f82f70046)) (q (w 0x246c4e686cb068e 0x297c26686d90ce2 0x23344f789cf0742 0x21ac41388c3115a) (w 0x273e44c816f06be 0x1484313c1c10c4d 0x22fc2d38db89c67 0x231c0fe88c3115a)))) (q (q (q (w 0x273c2ff88291c66 0x7f444c8e270bd2 0x1a7c3a149cf840e 0x232c1538dca8d3f) (w 0x23040fe886b139e 0x9e441447438ffe 0x1d0c44149cf84fe 0x22fc0938b2a8e87)) (q (w 0x19d43214dcb8812 0x372c2c5858f1c4f 0x1b6436d89b913ea 0x23041af816f0742) (w 0x1654206858a9c6b 0x38d653b8e349c6f 0x1ffa71cc5971051 0x38d644c886b1c6a))) (q (q (w 0x9c0d78c230e6d 0x26046f183451716 0x22b44e686cb14b2 0xa9c1af8639104e) (w 0x16d45cf40279196 0x89424583f30842 0x188430f8a850c7e 0x1b643b48779130a)) (q (w 0x23344f78d7d004e 0xd7c31c88c3115a 0x9e43588cb1132 0x108644187431c69) (w 0x11f2245c1710f79 0x249a3a1c5e71076 0x1b4c349498592f6 0x1fc21f89790b96))))))) (q (q (q (q (q (q (w 0x3fc02a80288da7 0x25e4014c51901f6 0x1b4433589a7124e 0x96c0fe83470d5a) (w 0x230414184ef0da6 0x209c46385a71192 0x17a45bd46d3824e 0x2dee2f385e308d2)) (q (w 0x2dea71ac5450b99 0x230409384ef0a42 0x1b4e3ff88bf0da6 0x220a5bdc2130b19) (w 0x1b4e210886b0da6 0x38ee2778afd1405 0x113c4fa8b9f05b1 0x1a4c3c784cf0996))) (q (q (w 0x25ec5018e3b17fa 0xecc0c087990f7a 0x2324460828309de 0x230c45688c70b4e) (w 0x258c4c244cf824e 0x179c23484e30e36 0x23042778521024e 0x1ffc2e788bf099e)) (q (w 0xd5c1b383650fbe 0x1b4e21088830da6 0x2ca64fa8a231651 0x307271ec3871051) (w 0x30760ab834700fe 0x307271fc07f04b9 0x2caa60ec9630cda 0x269c49389790052)))) (q (q (q (w 0xd14368866b0e32 0x1bea014c4ef024e 0x164209846d07da 0x2cac27185170a32) (w 0x1b3451187250692 0x13bc4c286931236 0x49c43582a71186 0x250a236c8831182)) (q (w 0x22fa4c2c97f0626 0x11b63ff88cb08da 0x11b271ec3831c79 0x5b446046d38da6) (w 0x1ef2720c2810f32 0x7a44254e4382d2 0x57c3cc87df1c7a 0xecc1da87bd02ca))) (q (q (w 0x1b4c3ff815d1c82 0xcac31944218842 0x25fc6e146d38bfe 0x11546514dc39182) (w 0x391627c88be9947 0x25ec1858a991c49 0x1084150886b0f7a 0x1ffc441889906be)) (q (w 0x841f686e69533 0x107c0268495016a 0x55428b85190c82 0x1de409c813702ae) (w 0x1b2c346866b134e 0x45c27f83450da2 0xa445f4e4786ce 0x209c721886b0053))))) (q (q (q (q (w 0x115437786a49c93 0x104c1f684cb0a6a 0x2c1c71d84cf17fa 0x22b445f812709de) (w 0x1ef472182411186 0x2f92267c7ff12f6 0x133c3cc8be58502 0x1f7c724835706ca)) (q (w 0x230c4138e431c8e 0x133e2e787ff115a 0x392609384ef17f9 0x220c21082a1099d) (w 0x1ffc721846d1532 0x9d416e88288843 0x11b61d983b104f6 0x286a210c4211181))) (q (q (w 0x1ef2267c2df05ba 0x20a254cc79902f6 0x33fa725c38d071e 0x2f645e04e4d8ace) (w 0x1aa2727c5a10ca2 0x23242d388c70b36 0x154a354c8c51c9e 0x1484728c25d088e)) (q (w 0x23242d388c70382 0x192c300848c9ca7 0x164c2e58bd91782 0x2512729ce53118a) (w 0x249c45f49458062 0xe9436c891b1cab 0x1ffc43582610616 0x233c7298e4a9caf)))) (q (q (q (w 0x132c23a4e598842 0x138c17a8517054a 0x104c51189af0e4a 0x2ff434986951236) (w 0xf9c0938927160e 0x193c2748bc1117e 0x394c35488290c06 0x173c44188c51186)) (q (w 0x108446788c11cb2 0x22643de830b12f6 0x1aa441442a590d6 0x395c15243e79ca6) (w 0x22643de87ff12f6 0x1b6471242a59106 0xd7408b8c531236 0x220c3de82a50fbe))) (q (q (w 0xa963ff889910d6 0x231c2d38cff1191 0x187a23ac1c103da 0x20a2265c76903c2) (w 0x20a2354ce4b137a 0x19ac72a49bd8b42 0x21ac4bd8de30d8e 0xa9446588831ca7)) (q (w 0x226443587bd0616 0x13432a42a58ffe 0x2c9c0ab80fb01fe 0x24ac152404d822e) (w 0x2a52152c8990ffe 0x112c590492b8bd2 0x39662fd864e9caf 0x378a72dc59317b1)))))) (q (q (q (q (q (w 0x232c1898aed0d82 0x1aa43de897b12fe 0x9d413d88cd10d6 0xa043cc82831192) (w 0x370a354c8c11c82 0x22fa360c64f0bd2 0x280e3de897b1406 0x33fa6e1c2e90c9d)) (q (w 0x1b044644e4183ee 0x1e646e188291c82 0xebc0c08309066a 0x1084467838b0766) (w 0xa944608e43119a 0x1cc450485ca8d83 0x45c2788c1d0b26 0x39044de4a099106))) (q (q (w 0x108454a88ce937b 0x1cc44b18e549b87 0x13a44bd897f0a2e 0x64272ace431182) (w 0x16f404083630abe 0x19a40ab8aa10baa 0x3fc4b1866d14b2 0x1cc4392872b01f6)) (q (w 0x22fc278851917fa 0x1ffc35487df022e 0x1e6413088c108aa 0x233414188c90502) (w 0x19442c785e90596 0xa9c17483b102ba 0xe1432786031196 0x21ac13a827b1052)))) (q (q (q (w 0x23243988db08103 0x45c2788a09183a 0x2b2c46341919106 0xbd446485570542) (w 0x24c44d78dc30c46 0x24e434a88cb0bd2 0x25ec1898e1d00a6 0x1f7c08b87bd12fe)) (q (w 0x2044358e430d82 0x220c21088cf054a 0x39543ff88cd1182 0x2063ff88c11106) (w 0x9d4414838510ad 0x644460436384f6 0x1e6423a884a8323 0x1f7c3ff88bf0322))) (q (q (w 0xe141c4838b1052 0x2041b1819186ae 0x1ffc7218421119e 0x232a23ac2a51182) (w 0xebc72c83091ca6 0xd8c3ff8e4308ea 0x233c04088c11106 0x20a21b1c2a50842)) (q (w 0x258c50144758712 0x1e6422a85190e62 0x37d446484e90502 0x155e3ff88c11c86) (w 0x13420f83ed13fd 0x4e428b8519091e 0x1a3433589a7026e 0x390c0c8404d822e))))) (q (q (q (q (w 0xd8c2ab87ff1182 0x108446782a50102 0x11545fe41919106 0x60445f8799024e) (w 0x31221f6c7ff09d2 0x14c46585fb131e 0xfb43ef8183022e 0xc24195882912f6)) (q (w 0x6441d983af1b5a 0x220c4608e430aae 0xa940408df51192 0x108446783630ffe) (w 0x16340fe8e1880a7 0x231c0138dcb0a42 0x1b642d485ab1372 0x230c45689ef0742))) (q (q (w 0x9e44c816f06be 0x23244638675156d 0x9c040c5a90b56 0x226442888c102de) (w 0x14c44187ff119e 0x2065368080804f 0x148449d8c191589 0xa962aa8e168323)) (q (w 0xd1c026c04d0da1 0x26521b1c11709fe 0x25ec3cc82f7010a 0x5741b187df0302) (w 0x21ac41388c3115a 0x287417943ed9182 0x25646428616883f 0x232c210c5210bc6)))) (q (q (q (w 0xfb420f82a1054e 0x16ac46388cf10d6 0x1e6471d88be87db 0x6043de897f12f6) (w 0x5741b187df091f 0x21ac41388c3115a 0x190a1b1c8c1119e 0x163c02586630ce2)) (q (w 0x2f7437c84cd01f6 0x1de46e5862305ea 0x1b2c38c8931135e 0x15541a186d10d9e) (w 0x1484210854d0542 0x21ac41388c3115a 0x231c46780271106 0x233402988510b56))) (q (q (w 0x157e4988a728aaf 0xd0c28e86cf0a9a 0x232c6be82a714ae 0x220c43583630aae) (w 0x16ac46388c1004e 0xd0e466805310a2 0xd0a266c4cd0a3d 0x21ac1f681b1036e)) (q (w 0x14c42880271106 0xd0e4b18978836f 0xfb66e5871b117e 0x2fcc46582a71bf5) (w 0x2304435815d07da 0x372c53082f28aaf 0x233c2108bf30542 0x1b0c26d88be8d1b)))))))) (q (q (q (q (q (q (q (w 0x232c6be82a71952 0x155c46688cf0d1a 0x6dc0fe824b0492 0x2304013888310d6) (w 0x21442d588c7119e 0x1ffc4358a9700a6 0x57424741b7919a 0x93a247c8c1119e)) (q (w 0x5a4588424f8d6a 0x1ffc43587bd12f6 0x85a26dc2a11182 0x2b42e580bb00ba) (w 0x1e64346829308c2 0x136c03f8085049a 0x2324460886b0842 0x123c2d588c70b52))) (q (q (w 0x233c0db83670fbe 0x14c42880270ffe 0x133430f405d9106 0x2e2c52c87690c42) (w 0x199439b8741035e 0xd942d588271186 0x2ee6be88cf06c2 0x1e6430f82930549)) (q (w 0x93c4e680850ed2 0xa9c05d81b305e6 0x220c02e88cb1afa 0x23043ff802710d6) (w 0x14c42885a91192 0xd5c5c081b7119a 0x6dc1b387df091e 0x220c01387ff119e)))) (q (q (q (w 0xeb4149879880bb 0x1a341f6830902da 0x2c320d7c8cf17e6 0x56c5c580fb01fe) (w 0x1b1c361866b0eae 0x29c20d9c827115a 0x32a407d80ff0622 0x6bc46581b305f2)) (q (w 0x9240ff833f0676 0x123c02e81fd0496 0xd9c1b283610fbe 0x230c45681b706ae) (w 0x233c4358883104e 0x232446087ff004e 0x21442d588c70b52 0x1f7a02ec8cd00a6))) (q (q (w 0x233c247836306ce 0x260c6e5858881f7 0xd5c36383ad0e32 0x1084150841f05e6) (w 0x220c467886b01f6 0x231c29088c1004e 0x2a5c02988510b56 0x2ea07dc8cd10d6)) (q (w 0x32a420f89cd0996 0xa9c6be82450486 0x91407d8a971196 0x233402e82610486) (w 0x23043ff888310d6 0x385a02ec05310a2 0x209c01440bb8526 0x64446582a7119e))))) (q (q (q (q (w 0x5b443588c5118e 0x16ac51880bb0f32 0xa642885a91192 0x1d5c39b85e917a9) (w 0xc2434986651c62 0x1ef46fd898b061e 0x2144042836506c2 0x230405d879902da)) (q (w 0x231c0c888cb054e 0x209c467886b118a 0x17451880291186 0x220c2d485ab1192) (w 0x1ffc013805310a2 0x28c470b40279182 0x47c71440299192 0x3ee1448b8880bb))) (q (q (w 0x190207fc32b0761 0x16a446441af89de 0x6de2d588508367 0x10e42e541ff80a6) (w 0x14840358585049f 0x16a446482a58b26 0xc46013805310a2 0xa9c6578243083d)) (q (w 0x21ac44183111196 0x231a19dc05310a2 0x264c1cf433f8622 0x232c15382450492) (w 0x21ac441833b067e 0x27bc463805310a2 0x1232124c1ff1132 0x164c1a0885d0c0e)))) (q (q (q (w 0x16a44648a310677 0x21441b0c8c7118a 0x32ea1b1c02700a6 0xd8c12443ed8a42) (w 0x16ac19f424983fe 0x172219fc05310a2 0x19342848bc10aca 0x16a446485930ca2)) (q (w 0x231c19f8363918a 0x9c02988510b56 0x9241ae87df06ae 0xd82124c8991106) (w 0x2144124833f8b56 0xd8a124c02700a6 0xe1423a441f8716 0x5740268aa08843))) (q (q (w 0xba41d887ff15d2 0x194432684e90c22 0x2c6420f87df0842 0xc4446488cb0b26) (w 0x209c46188ad0b52 0x14c428886b1106 0x231c4608249004e 0x13602988510b56)) (q (w 0x14c20fc5a910a1 0x9c0268df51192 0x364162404d8492 0x18c2a184488493) (w 0x38dc60c840d042e 0x172424681a90a1e 0x194432684a50c22 0xc441b188c90b26)))))) (q (q (q (q (q (w 0x14c42888c50b52 0x231c0268357004e 0x7fc1b0404d83fe 0x9c026805310a2) (w 0x1362c985ca804f 0x14e44c8a7710d5 0x18e27781271651 0xd120ffc883117e)) (q (w 0x1b6c0ff82a11c5e 0x5bc1d086d90d96 0x1ffc44188c106be 0x5f42ed41ff919e) (w 0x233446087bd12fe 0x233c1af81ff1196 0x7fe4668a7b1106 0x18e09389d500c5))) (q (q (w 0xb1619183291051 0x162a188c2070b15 0x306a1b0c22b046e 0x10862e585cd0b46) (w 0x1084231c4631395 0xa44145882888eb 0x20c05f86fe891f 0x190c1a2841d00b2)) (q (w 0x36e44bc8927168e 0x22fc2778127178a 0x246c36589b913ea 0xe8c3cc86d90db6) (w 0x230c4568261050a 0x233c1af88c1104e 0x190a02cc5af1106 0x1c6c3c18dcb194a)))) (q (q (q (w 0x49c6dc8c1d03fa 0x230c45688bf09de 0x233c02c835f1182 0x1ffc2d788511106) (w 0x1e6465188be80b3 0x38aa05fc8c104ee 0x269c05f82590396 0xb141d082070dc2)) (q (w 0x220c467835f0612 0x2324013885103fe 0x3ac49340bf80b2 0x169c4638c95117e) (w 0x246c20ec0271106 0xd7c1d186d90997 0x389a266c883119e 0x133426587790b6a))) (q (q (w 0x233c1af88c1017e 0x16446488511106 0x31cc68c40598ffe 0x2fe0e58c950602) (w 0x2304441808100b1 0x16644c81ff119e 0x20667082e31a51 0x230444c8a6d00b1)) (q (w 0x220c02287bc80b3 0xd12022c7ff119a 0x246c3658927172a 0x7fe09383a30db2) (w 0x180c414827f07cd 0xd5c1ae864d0fbe 0x346a1f3c5931106 0x22fa265cd6300ca))))) (q (q (q (q (w 0x220c1f384cd83fe 0x133444143e7804e 0x94454744cd804e 0xb8c6ea83010a46) (w 0xf9c26683570c9a 0x98413c827f1052 0x9c46285930996 0x19321f3c7ff008a)) (q (w 0x2b5a265c2e905ca 0x180c2f283030932 0x31cc68d44cd856a 0xf9e1f388c889b7) (w 0x150e2e58bd91a3d 0x22622abc523151d 0x2c3a1f3c05907ce 0x1b844d3851909d2))) (q (q (w 0xe543ef835d0742 0x172c5ec86290896 0xb144e789bd0b8e 0x9c44183090646) (w 0x12dc5df87de8b13 0x15b431984e91782 0x273c61486091772 0x9c44188c504c2)) (q (w 0x172627888be8b47 0x45c18180eb17fa 0x392c4d187df1a4a 0x15bc68d8d1f0392) (w 0x33fc0328bd90896 0x164c2d180bf009a 0x16240138883118a 0x23041f387ff1192)))) (q (q (q (w 0x2262032c0591132 0x37146cc4045808a 0x1b341a481fd1466 0x34420e81270d26) (w 0x37543ff88bf0542 0x220c2d388c7192a 0x11442883e7804e 0x2a72022c85100ca)) (q (w 0x81c2c58d05088a 0x1114519441d8b36 0x161c2c5841d0a46 0x9c162859b040e) (w 0x350c2018c60883b 0x100c5e045899416 0x168e5058d431cb2 0x194022841d07cd))) (q (q (w 0x3672022c05910a2 0x1ac032c8290466 0xf9e2c984cb03de 0x14642f484e91529) (w 0x1b8449889a70c3e 0x347c1ab83a10dba 0x33fc5ec844b0aaa 0x164c6ff83e7009a)) (q (w 0xc244668241118a 0x10760fb8b7287cf 0xf9e46083e70365 0x2f82308cdff0089) (w 0x1392346c521056a 0x1b2c4dc834703d6 0x1f7c1ae83a30db2 0x23145e088bf15d2))))))) (q (q (q (q (q (q (w 0x119455241eb89d2 0x2264130829503d6 0x90c4a9435d8b26 0x7ac28c835715d2) (w 0x2f642258d1f1782 0x2ee4274835d009a 0x220c46281a50352 0x11412088991182)) (q (w 0x347a0f5c0590b26 0x39345ec8829045a 0x23140358a21009a 0x112c137406b8b26) (w 0x1941308567132e 0x3262032c24100d6 0x347c1168a8f0a8a 0x33fc7268bd91052))) (q (q (w 0x7ac0358065009a 0x9c46285930c22 0x16402283e70482 0xcfc02281b31132) (w 0x23045368059008a 0xb9418040459132 0x7dc2e3406585be 0x9a4014879880d7)) (q (w 0x6ce0df8c988053 0x7ae2778afd06b1 0x1c2134cc630b8d 0x3c4211804f0452) (w 0x4e41a3864301da 0x1a3c33689f5164e 0xd9c398872712c6 0x2f6c4144071822e)))) (q (q (q (w 0x11419083251c7a 0xa3471e40f1804e 0x11407883b1076a 0x158c1418b6281e3) (w 0x1e34157426f864e 0x245427788dc86bb 0x119666e815087cf 0x175a308c2671515)) (q (w 0xf146a545d788de 0x72426d46a98b56 0x1b061e28d488d6b 0x1fc440084ef0d51) (w 0x18ec28b46a98ffa 0xafc29087428c77 0x16ac3d083c50f4a 0x1e2c3cb879b09de))) (q (q (w 0x4c0c983068d87 0x1b3e6d08015001e 0x385a37cc09904bd 0x8b41cd47378ace) (w 0x2aa3a0c35106aa 0x118404985cb1b12 0x196c34481288f17 0x8ec11883528253)) (q (w 0x1a4c4fa860e8cb7 0x12d2307c91b0e4a 0xd72344c3b70776 0x1e6a1aec18f0186) (w 0x15bc2e6478d810a 0x146c22986708f2f 0x3346ef485d8a2e 0x2cfc5b349399016))))) (q (q (q (q (w 0x1b541b749538206 0x1b5604b8a9e86df 0x9a24acc0851239 0x35c35849838ade) (w 0x24610880909327 0x34da4cac1b112c9 0x25624dec23b0466 0xf14406495984ce)) (q (w 0x24e4138880c9397 0xa3c4c142719016 0x31741158ae49307 0x280e08c8afe93ab) (w 0xac466a8d3d1721 0x15ac2a84a09900e 0x295e26187b8943b 0x29862b7856b1231))) (q (q (w 0x18c424f840309a9 0x13bc3854a6d8c66 0x15bc14885cc94e7 0x9dc12d4a7b88c2) (w 0x2b162d488d89517 0x1ed256bc5a90f91 0x1ee2574ca7d175e 0x24fa53eca7d157a)) (q (w 0x25ec6a6493f89de 0x2bfe1058cca957b 0x2c36230828b1635 0x972588c2470749) (w 0x64259fc27d037e 0x29cc45341918ac6 0x4c65b4b479136 0x20542788afc96e7)))) (q (q (q (w 0x54009812e9703 0x2e2e49085849713 0x16a42d589e71015 0x145c2748c3c93cf) (w 0x1a42c54b958e62 0x38225d7c20b0b36 0x26ea5dfc37f06f6 0x1e8c260870b0b26)) (q (w 0x6f24ddc7a70f4a 0x164c5624bc58dea 0x2f662c9890c97ab 0x22925f0c5930f45) (w 0x162a5fec5a90b26 0x2eba60dc215081e 0x13c45014baf86fe 0x290e52188f89407))) (q (q (w 0x19442f484e919cd 0x164c4734c1d8c9a 0x23e46684c618b52 0x270c5b9858698c7) (w 0x300e1bf8c02990b 0xc02652c37f1b2d 0x3c0098ca98326 0xf4c28789da995f)) (q (w 0x13bc46c43d187a2 0x13bc3cd4cb7921e 0x31944084cd18f52 0x1fa41b6890e98cb) (w 0x3466030812e99bb 0x346e3f4811911b1 0x2f9a5e8c37917a1 0x2e241aa4be791a6)))))) (q (q (q (q (q (w 0x34e40704b8996e6 0x2dd440588090682 0xe8a692c5a90b56 0x1b3436c83470486) (w 0xd02121c6931236 0x13043544d398b26 0x2c9a6a6c80f1022 0x25d630782a112ea)) (q (w 0xf126c4c1c51931 0x92c4c84d9789d2 0x49c1218979048e 0x149c30e4db986be) (w 0x310c452452b8a56 0x310e2b186348c3b 0x32124e8c9d11c35 0x370e2c9804d0516))) (q (q (w 0xe926e5cbd10c65 0x26c24e8c16f13a2 0xd4a4d8c695048a 0x36845b14ddf8412) (w 0x1d1609687449bf7 0x3866005800d025d 0x377a5c4c7671711 0x30044be4ddf86fa)) (q (w 0x5400b4e2786a2 0xb8c3b34017801e 0x2c00681309c53 0x38be29089188263) (w 0x326271bc28b1765 0x38ee31a8a0b03da 0x32a2657c767195d 0x13a45dc4ca9832e)))) (q (q (q (w 0x1ba438084569c87 0x145c24283e909da 0x14ac34484b10966 0x246c49889dd0e4a) (w 0x13044938b250d2a 0xe3c6824457824e 0xa4439b438f8b36 0x285438381948e03)) (q (w 0x4ac4184737869e 0x165c11f4e4b825a 0x18ca11fc0770416 0x7a42a64dc99b92) (w 0x15fc6b44e5383ee 0x338a72ac64d0c9e 0x13bc4844cab9956 0x397e1bc88289cbb))) (q (q (w 0x4c00780150e5d 0x39862b586308e5f 0x4c00780150e45 0x23cc45b89c49cc7) (w 0x8b435d49c59072 0x9242f14e658b0e 0x29343214e678bc2 0x39ae11d85869cd3)) (q (w 0x1f6a736c5ff0c61 0x158c19d4e6f82c6 0x93e1278a4e8677 0x2dca738c22b16e5) (w 0x39ce1a8835506e6 0x270a73ac11702ad 0x2e3a73bc389070a 0x35d24d9c4f11366))))) (q (q (q (q (w 0x1d0a73cc389070a 0xbac2f14e7b8ece 0x25e44084e7d85be 0x546574e7f912a) (w 0x180c266864e995f 0x6940d48298899b 0x3a0e0b18b269d03 0x3a161448597049d)) (q (w 0x2f6a5c0c1631701 0x13c43e84e8786e6 0xe146574e899002 0x35343ff4e8b8712) (w 0x1fb426081ea9a9b 0x25d2746c7ef0fb2 0x223c4bace4706ce 0x20e447988b70fd2))) (q (q (w 0x22bc4ba4e47921e 0x1f8446f88d31056 0x5b40f54975910a 0x3a3e14483ae83d7) (w 0x1824748ca6d0c9d 0x1ee274ac38d1d27 0x350274bc16f02d2 0x29b472c4d4182de)) (q (w 0xcec3e34e998bf6 0x1ffc4bf86c08677 0x3a2469288011012 0x1b062d587f10ffa) (w 0x398219dc33b0f91 0x7bc64c4d258652 0x339415281c51c9a 0x194461e8bb90702)))) (q (q (q (w 0x2f0422e8aa49cc3 0x2ff445188a51cc2 0x280c3ed85ab0b52 0x228474b80f50986) (w 0x226c3fd87b91132 0x270c73d4bfd8482 0x12145f34e61802a 0x146c28b84530836)) (q (w 0x2e640ac891b0e4a 0x22bc07a878d0f36 0x4c007882c97cf 0xa1c6274e7b802a) (w 0x3a260b681690f0e 0x7142b58d431931 0x237450187ec9d37 0x2f8e5f18e8a9d3b))) (q (q (w 0xd4450a8d850605 0xebc1d881831b6a 0x5a40b187aa9d3f 0x164c58c4d2b9a56) (w 0x3a8e3f387e91d43 0x2b145ea8b1911ad 0x3d44634ea58b56 0x280c0758be30f8e)) (q (w 0x16ac7458ea31d4a 0x1c8a5f1c3d10b52 0x54009800f151e 0x2f8c1928e7716e6) (w 0xf442d48389070a 0x1fa407a8a0297c7 0x16a456287c91192 0xebc14981829d17))))))))) (q (q (q (q (q (q (q (q (w 0xa946ce4ea38762 0x1f9c39782a59b7e 0x280c5ea8c1c8e5f 0x1f1a5eac97f1d3a) (w 0x231a6cecc4f054a 0x367407a8829054a 0xc84192872f17aa 0x2f8c7458ea30612)) (q (w 0x1b041e885ab12fe 0x130c74542a58482 0xc9c5af833f0676 0x16a42d586c1054a) (w 0x367a152cd2b07a2 0xc14180855101a2 0xa3c0f381f31232 0x2141a1888e8d83))) (q (q (w 0xa643d18dbf172a 0xd0e2d48241158a 0x246c5dc872508b5 0x3d44dd808502b2) (w 0x1cbe5f388dc88b7 0x116e4bf84cd08b5 0x1cba4ddca01195d 0x116e4bf863908b6)) (q (w 0x1efc3e58d971771 0x25fc22d87af0f76 0xd8c463445b899a 0xa244dd84cd08b6) (w 0xebc0c086c10686 0x4cc2d485ab0762 0xd0e120897f0716 0x223a1b1c8f51cc5)))) (q (q (q (w 0xd8c6df8b9518fe 0x16a456287c901ea 0x35d42c98c1c88b7 0x6ac1448e4e899b) (w 0x13364bf838b099a 0xc94266845b1191 0x25fc1a183090642 0x30f21a1c2a50b52)) (q (w 0x1b044dd890b1b2e 0x2b1441c88b70986 0xcec6078e951d32 0xc9c5af833f1aa2) (w 0xe2c2d485ab0482 0x33427489ca8677 0x2dd43f888090ca2 0xd0c40087ff0ffa))) (q (q (w 0xe2c2d5833b12fe 0x34f440540cd854a 0xecc19083251d12 0xe2c066815d0762) (w 0x3365fe85a9054a 0x39ea152c18117b5 0x1344449433b91aa 0xd0e09e8650867f)) (q (w 0x37ca22dc3230fa9 0x1e7c00b44cd96e6 0x175e2f485d6802f 0x1cbe5f9823117b9) (w 0x26ee66f82a50f11 0x35344e5c3590f31 0x145c27788ce96bf 0x220c5af891b0e4a))))) (q (q (q (q (w 0x2e5641482a516bf 0x2c0462782a50f0d 0x211a5eac12706b2 0x112c277890f01f6) (w 0x1c9428d85170b52 0x2143c940fb9236 0x383c1528bdb82b2 0x353407d8bd5103a)) (q (w 0x134448a4b95972a 0x25fc5ca4bd58f9e 0x1c25cac3270642 0x209c45687df06b2) (w 0x353444187bd119e 0x1c63988963149a 0x1eda5eeca4d0a2e 0x2c0c3e7433f867e))) (q (q (w 0x25e4580824b0f56 0x2ccc3ec424b9c16 0x35341258b038f6e 0x2f7439889630cda) (w 0x2e54526897f0a2e 0xa943cd424b864e 0x17cc3324b958676 0x1c943108b0910ba)) (q (w 0x1a5448d89310d06 0x3d410c808502b2 0xcec46e8b95117e 0x20ac3df88af11a6) (w 0xc841848d4d11be 0x3a0a5eec24b064e 0x1efc44287e101ea 0x22fc39889631002)))) (q (q (q (w 0x2f8c526851697c7 0x92c4bf8bdd17cf 0x26ec3e8424b864e 0x3a243d6817302f6) (w 0xc84125815d0766 0xd6458087868497 0x2140ac4359824e 0xd647078bda9377)) (q (w 0x2c2439e851e86b3 0x3d43518dc109b2 0x22f447f891508a6 0x13ac2778cd10f9e) (w 0x1c9428d85170836 0x246c498868313ba 0x2d7c6a683590d2a 0x272c3ff473d92fe))) (q (q (w 0x130c35449cb9106 0x272c1ac88110f5a 0x1aa6398896306b3 0xa2413782e3195d) (w 0x9be3bf86991492 0x7ac65184b71192 0x220c3ff88cf0f32 0xad42908b629397)) (q (w 0xa244238b5f96ee 0x2bb42f7890f1226 0x319466887cf010a 0x2f6e120851709de) (w 0x1f243e78ca30f0d 0x2f6c25b84c304de 0x1aa639e86a91396 0x1efc45f878d0ea1)))))) (q (q (q (q (q (w 0x272e39889631002 0x6f4001803d0219 0x1b9416585ab0966 0x27fc34189dd195e) (w 0x114c27d86950512 0x56446c867f0836 0x2bb442e851b0a2e 0x22fc3c684c301ea)) (q (w 0x1efc45788d30f36 0x272c40088df11aa 0x57409981810d52 0xe12583af0762) (w 0x112201eca4d12e9 0x2d8c2a385691242 0x32bc171860b0602 0x25fc35b86990efe))) (q (q (w 0x184c1208517096e 0x3a2c7238924821b 0x151e30984fb8b52 0x1f4466f8e0b01b9) (w 0x1c9c2a388110ff2 0x2945628613021a 0x3a8c0c182870142 0xec41d7815d0006)) (q (w 0x2bb465b40038496 0xeba086c51719a2 0xc125c3250d82 0x4ac39b40038482) (w 0xcec2a3cda11872 0x130c0c0810d0512 0x23543df88bf1d3e 0x211a34cc3af0762)))) (q (q (q (w 0x25fa2a3c9010a8e 0x13bc28b84b704de 0x9be1d782890a8e 0x151e3e784c3119d) (w 0x1c6c4b1815513cd 0x3ac20485471656 0x37141f183050892 0x294c2bb8197039e)) (q (w 0x4b43bf86150796 0x25fc15e82bf022a 0x28344ea84b71a9e 0x9bc7408299021a) (w 0x1a641d783b10306 0x2312137c2410006 0x184c74f85170e9e 0xec434c826f0302))) (q (q (w 0xa4c1b1426f8006 0x35742e64613850e 0x56408686950512 0x22fc07a82a5010a) (w 0x1efc19d8b9511ba 0x145c526851b0896 0x3ec5d8469992fe 0x211c07a820b06a6)) (q (w 0x1a6427787cf119e 0xc9c6a6897f0a2e 0xc13783090642 0x6043c6815884df) (w 0x1efc45f8e9f01ea 0x1a661d8880111aa 0x4ac18187070209 0x26ea354cc390562))))) (q (q (q (q (w 0x34f4627879f01ea 0x1b061448829195e 0x55c58080850f0d 0x1e6419887fe8e6f) (w 0x1d3c39b8a088e9f 0x28344ea82bd022a 0x60c35486c10532 0x2ccc46246a98482)) (q (w 0x3a7c40387c50fca 0xebc34c86a90302 0x2b3a34cc9630762 0x35d44148d950e66) (w 0x1aa61848c4f1386 0x55c360c1151809 0x4541618d028e67 0x1e9c5808acf0d86))) (q (q (w 0x25fc3d487870f32 0x172c11e80aa8587 0x3a2c05d8461080e 0xa941438c051c32) (w 0x1ccc03f80850586 0xc9c6a6897f0d52 0x24c434c83090642 0x9bc398872912c6)) (q (w 0xe120824b0006 0x337c0bd82870f11 0xc841928e890f5a 0xc0ae83b10766) (w 0xf601e88008007 0x18c471885451979 0x3a3422b87d88497 0x2f8c2d480711406)))) (q (q (q (w 0x35344bf8e9d0a2e 0x41400882170496 0xc0c5b1870701d6 0xb7c1758065149a) (w 0xc12081a90706 0x172c27d8ccc80e3 0x92e28b85190896 0x1d4c06f84870be9)) (q (w 0x1f443208b871626 0x13ec40887ad0ff2 0x19b44dc89f50c6e 0x1cc439287270d1e) (w 0x293401e83b50496 0x32bc1c382330476 0xd5c17886191492 0x2f9a01ec0710006))) (q (q (w 0x249a06fc33b070e 0x313c40e80f501f6 0x3ee4bf83871c7a 0x8ec1da86371d15) (w 0x37c07d83990466 0x1c401e8d4d12fe 0x267c47c403d8006 0x329c59884ff09a2)) (q (w 0x313c4e185330fca 0xdd41b98caf108e 0xc1ab803d06e2 0x29947428e8a807b) (w 0x35344bf80df01f6 0x318c526866680e3 0x313c4e18d751b2a 0x1c41ba8373108e))))))) (q (q (q (q (q (q (w 0xf41848321064e 0x313a01ec00306ae 0xe0c662838702d2 0xf6001803d1a56) (w 0x344a038c28f0f2d 0x1c206fc28d0302 0x1c628d810d0896 0x3ee14681810769)) (q (w 0x130c07a894b0219 0x1e343df88bf1306 0x183a086c1a71002 0x1c94038854709de) (w 0x1c608683591236 0x7142b3893b1931 0xf5c2d58ac511ae 0x1e343df88bf07ca))) (q (q (w 0x353439e897f034a 0xd5c1ba80fb00e2 0x1c601e83250006 0x79c0f98c091581) (w 0x260a086c325034a 0x9be192824b834e 0x3a2c1928a611a9d 0xe643fa824104de)) (q (w 0xf40d181a500e2 0x2c3c5426f8006 0xc1418080d1020a 0x60c05d81ed03f2) (w 0xc940d1828f076a 0x1fd4137897f1d16 0x69400180710732 0x35b2001c03d0346)))) (q (q (q (w 0x5a43c3407182da 0x3ec038c0710f12 0xf419280031a56 0xf619289ac8007) (w 0x3262137c4c30f8d 0x35f432042a580ca 0x2c02161c8cf119a 0x16409384ef15fa)) (q (w 0x21fc3dc88ab1136 0x33400187fb1d2e 0x164261889880b3 0x16606680030f72) (w 0x30e21acc4ef1135 0x1cc43ed89631762 0x130c07a85171406 0x22ac1ac889b1132))) (q (q (w 0xc3fd8e970f72 0xd644554457819a 0xd4408a8b0086b3 0x1f6c15f896306fa) (w 0x145c5018b470e62 0x226444d84c301ea 0x3a5c22b8ce506b2 0xc3dc88ab0ff6)) (q (w 0x3a202cc059019a 0xd660a4814f094e 0x229422bc52116b1 0x2d1c2d585a91146) (w 0x1ee445584c301ea 0xc3fd8e9700b2 0x3340018899019a 0x16630584d48007))))) (q (q (q (q (w 0xeb2066cca70ecd 0xe0c19d43ad850e 0x6045e944fb870e 0x199e1c58c748c83) (w 0x135234cc767143d 0x350c5058c890ae6 0x1aa61ce80028ae7 0x1aea361c0850bdd)) (q (w 0x277c49347338b26 0x2bba39ec1350e6f 0x36242914753805e 0x6040784789834a) (w 0x1e2e73f88de81e3 0x1e3644a812711bd 0x25423cfc181102d 0x6946c447a9896e))) (q (q (w 0x292415d8dfa8f8b 0x100c61047f5864e 0xac456085770796 0x376240bc32716c6) (w 0x163242ec325034a 0xe247474921842a 0x4c0078da29297 0x25d61c48c6692a3)) (q (w 0xb224c1c5fb19c1 0x79c6d0499f85c6 0x28046998303060a 0x16ac40449ad86ee) (w 0xa6611b82989377 0x272e5248d291931 0x32624f3c2b5189d 0x1f82504cb631abe)))) (q (q (q (w 0x1ec250fcb27124e 0x7cc2a64a658256 0xeb25a3c1c51627 0x103c65443ad86e6) (w 0x1f2426188c8972b 0x1edc26188829763 0x1eac26187de97b7 0x2f8e2b484d497bb)) (q (w 0x11a37bc5a70ded 0x100605380ad0802 0x101a559c44b1565 0x8f421a41f983f2) (w 0x9ae120826a847b 0x377a203c2f11579 0xa343094435825a 0x3c607880448c27))) (q (q (w 0x35ba42acc6110a9 0x3446c74abd8646 0x2fce0d28ddc97cf 0x3a5a11fc28b047d) (w 0x37d442e4bfd9d12 0x29166b08a4490bb 0x2e7a566c3cd1599 0x14a434f4b9f8a52)) (q (w 0x30161948e3a8d3f 0x18124acc16b12b1 0xca474d4c1d82d6 0x10860d584209843) (w 0x2b0223ac1ab08e9 0x29246944ac1864e 0x20652480809873 0x1362134cd6104d1)))))) (q (q (q (q (q (w 0x14842f044d98a56 0x8fe1be823e98c3 0x3012566c3fd1599 0x6946104c05834a) (w 0x11d614584749843 0x1e12501c1631405 0x58c4d9478582f2 0x319e0cb83549367)) (q (w 0x133263ac23116e5 0x47435744cd8ece 0x1e4c0bd87b68d5f 0x257e146895e98ff) (w 0xd1265bc3211c25 0x169c4724cc58cda 0x340e2d488e6999b 0x2c9a694c5ab11c9))) (q (q (w 0x169c4734d3d81ea 0x35763548d029a9b 0x1efa6afc5a91215 0x35b6400879b02ca) (w 0x4c00a8193072d 0xdc408680cd001e 0x8cc1938a490c32 0x6940f98ac0819b)) (q (w 0x35be34488ac821b 0x65a6c4c5a7120d 0x33344734d8f857a 0x36760e583fa9b2f) (w 0x368e44184c1110d 0x161a6dfc0d10209 0x2b6c6fc4dd98a46 0xf601e80bd0506)))) (q (q (q (w 0x27aa6eec4ef0a2d 0x57c3f149eb870e 0x37e622a8cd09bbf 0x22326fdc3871c11) (w 0x38664478e138b4e 0x38ee48785a71211 0xeba0d9c1a50365 0x384271ec38704ea)) (q (w 0x16a405e4e478b4e 0x1f1619287c49c9f 0x398e1b381170689 0x39ee3e5815f0fd5) (w 0x242273fc6a91005 0xc8440c4e818b56 0x3a0e2d58e109033 0x270c29887670bc5))) (q (q (w 0xd8a4bac9750c9a 0x37b44004e859c8e 0x5b45764e899c16 0x4140678d529d17) (w 0xc04128834e9aa7 0x31ca747cda11d1b 0x14e43f94e95837e 0x32f274cc6950fe7)) (q (w 0x8bc2004e9b832a 0x35043fd422f84b6 0x50c0554e9d9d2e 0x169c4524143815e) (w 0x1bdc3914e9f9146 0x3a8e2778bec8def 0x2fa62778be9035d 0x652752c4f10e15))))) (q (q (q (q (w 0x3a9e1a98351057a 0xd52737ce6f0ff5 0x16e2754c211057a 0x1cc439486e31262) (w 0x16ec2db89328b73 0x1f422dcc5b90a36 0x24ce737817902de 0x321a737c5231669)) (q (w 0x16ac4294c879996 0x3aa41088c6690a7 0x214e42988d698cf 0x2c9449886d91cad) (w 0x49c72bc6951236 0x6240a64eab924e 0x209641283d49d5b 0x2fa274ac27f1d29))) (q (q (w 0x11644124eaf86be 0x6fc12c4825879e 0x422759c27f1d63 0x16ac05e41098b2e) (w 0x2d765ae8ea69d6b 0x258206cc0d91311 0x2626164896185c6 0xd1202dc18900b5)) (q (w 0x1b8436883a1169a 0x14bc29885c4969b 0x297652e863e9d6f 0x1632203c4070e09) (w 0x67c74d470580d2 0x83c4b3419f8332 0x3a6e47a83d492cf 0x138a53eca7d10cd)))) (q (q (q (w 0x249c38a8eb9824e 0x3af61af8bec9d77 0x1c43e08dfd1005 0x3afe1c180fe9bfb) (w 0x3b0640881690f9d 0x1ab608e83670d59 0x247a64dcc9b1135 0x1432761ce2501e6)) (q (w 0x1dea762c3c90796 0x165c66f4ec78bfe 0x3b262e685cb0ade 0x37f2216c42d0eed) (w 0x2b6c704477797a6 0x109c1b0842c9d97 0x3b361498ada885b 0x2fda767cebf1c11))) (q (q (w 0x1b340314ed18ade 0xcb45698d1280c7 0x344e13d8d1295a7 0x200a769c5a7121d) (w 0x24cc44e87e302c2 0x227471188029267 0x27640aa4e239d3a 0x31be1e48c6e93b3)) (q (w 0x37f2662ccc50e61 0xd1274ec15d0eca 0x2ba41d24ed59c16 0x314e08c8c529daf) (w 0x3b663e4830b10ed 0x315c033812b0329 0x4ac0cc4edb9b6e 0x28760e08a1c8333)))))))) (q (q (q (q (q (q (q (w 0x25f40958195069d 0x66609681989dbb 0x4a76ec12d1db9 0xd5c66c4435886a) (w 0x29ba76fc3a104c2 0x29be1d983b115ba 0x2b7624c84a51571 0x162276fcedf0749)) (q (w 0x270c34c4ee183de 0x3b8e2b785c48d33 0x19e62b80671b6d 0x2a12772c37f1c41) (w 0x25ca543c345150e 0x34dc71885630b42 0x3684677830292e7 0xbc12f4ee78d9e))) (q (q (w 0x3ba615e82ff032e 0x1f2a6e6c02f1b99 0x37d44894eeb81ea 0x25ec20387f69ddb) (w 0x1ab627c86ac880f 0x3bbe2cb83610b95 0x2822778c9df0969 0x1fd63fa8b6305be)) (q (w 0x1f9a0ebc03103ad 0x1f1c44688090e92 0xcb41958cd68e93 0x9644a2825a9de7) (w 0x5544938e0c928b 0x541b88be69c1b 0xc0c1cb8dbd020a 0xaec42e8a491b42)))) (q (q (q (w 0x11dc3cc485d864e 0x3bd6174832e88ef 0x199277bc9a90a35 0x299c3194ef98632) (w 0x1dc0c24efb8646 0x13443e540778156 0x3bf60f781b28157 0x299e1918a671c61)) (q (w 0x3bfe00580110209 0x3c0622485830aa5 0x52419182ed14d9 0x1b9a0a7c359029e) (w 0x1b9a062c485018a 0x29fa242c493016e 0x1dc05746e78b42 0x2be303877a80ef))) (q (q (w 0x29fe1a082371635 0x34da77bcef714a9 0x2dc0aa4f038b2e 0x217a05bc0ed021e) (w 0xa3463140ed8b52 0x3c1e0b487ca9e0b 0x242a782cf050769 0x10bc2c54f0981da)) (q (w 0x359e0088d669e17 0x2f4786c211153d 0x3c4620280469e1f 0x3c4e2648ba51601) (w 0x251c0f48cb507a9 0x203265ac56b0a9a 0x3cc3e54f1582d2 0x94c1288f009e2f))))) (q (q (q (q (w 0x3bb6776891084a7 0x2592780c4ef09bd 0x278c2584f198392 0x3c7609a889a9e37) (w 0x65a78fc4691571 0xd520cbc6f9012e 0x1ee2790c2bd019e 0x3c841814f2381ea)) (q (w 0x37340824f25857a 0x17ac4f28ace9e4f 0x288c26f4f299b82 0x27cc2594f2b8e12) (w 0x3c7e2f48f1e9e5b 0x154a797c3290605 0xc44e4f318396 0x389e76e8e269e67))) (q (q (w 0x32c6234846f1961 0x293a76ec2e514d9 0x371c26a4f358872 0x15bc2e381ef0c6a) (w 0x15bc66485cc9b8f 0x3cde23784e69993 0x182431982e50c9d 0x3cee070880e9e73)) (q (w 0x3cf60228c2d1051 0x1f3a38ac71509cd 0x69455f4f3f82ce 0x4c0078c969e83) (w 0x30ba661ccc3192f 0x18a43264f4399de 0xd22314c04d0b82 0x1b0c3e04f458542)))) (q (q (q (w 0x89c11083469e8f 0x29f65748a7c8443 0x30ea7a4c9990179 0x1c544bc4c3b8b42) (w 0x251c4194f4b824e 0x54009800f0b3e 0x123453f83411386 0x2bc62085330c12)) (q (w 0x3adc6f840af8ef6 0x155a419c9970ade 0x20cc11586e71a0a 0x18a22abc5930b96) (w 0x155c304863305ca 0x3822057c0af132e 0x1b844d385191e6a 0x155e1ab844b0742))) (q (q (w 0x2a744d980850179 0x226c3ed889d0f2a 0x112c2ab87fb19ca 0x2f0421f846102fe) (w 0x132c68f864b09d2 0x2bd43198a370612 0x117435b848d0c0e 0x221c3ba87e28aaf)) (q (w 0x38344424629913a 0x155c05746e7943e 0x1f045208ec2815f 0x22622abc89d10de) (w 0x1fc54e483394ae 0x28de2c98d1e9367 0x194252bc27919b5 0x1684547842d045a)))))) (q (q (q (q (q (w 0x3cc0b389d2885b 0x37c6677863293a7 0x136a706c1671d85 0x3cd61948ec3837e) (w 0x31a276fc2111dbd 0x13245cd4f4d88d6 0x3d3e15089529737 0x2a2a7a8c4f91651)) (q (w 0x334c12e4a8b840e 0x3d560b38b009ea7 0x1b8c4b183a1125e 0xb7c2f2492f82ce) (w 0x81c7354f5785d6 0x36ae1928daa9cd7 0x36946d58e8f075d 0x3d660d683711d1f))) (q (q (w 0x18c44f78c830585 0x226429181cb0a8a 0x163c204883e9907 0x13e464185870b1a) (w 0xdec1aa88cf022a 0x325c6778b2305be 0xd5c46281e704aa 0x27ec11982610422)) (q (w 0x1ffa41fc3390482 0xe8c36c891b171e 0x20fc12f807f0916 0x2264130821106ae) (w 0x122e19c824113f6 0xed241fc4610b95 0x8441418cd91a1e 0xfcc1548aac9907)))) (q (q (q (w 0x17542e985010a06 0x122c16185db0c3e 0x22b446188cb1afa 0x1b6452c88cf119a) (w 0x1b7449886db13ea 0xb0e1308357073e 0x233a280ce4518a1 0x10c0f245039c8a)) (q (w 0x1a7c5cf8559036a 0x190c09c806f0452 0x231c28085f10a06 0x1a2c4fa82c30a42) (w 0x233c36d86df02ea 0xde41bd839f0fbe 0x2f0c1a7811506ae 0x16bc45688270422))) (q (q (w 0xa0c44c82610a3a 0x273c16582850f32 0x38e441f4043919a 0x23020bac701091e) (w 0x2e3c45f41b58a32 0x7960ba87ff08ee 0x289c2a28bb31051 0xb0e10889cf04b2)) (q (w 0x5d43cc81771181 0x5de161885103ca 0x1f7c3de81731181 0x792078c0f103cb) (w 0x5745e981e586ea 0x2eec44c439f81e2 0x107a1cfc39f0a03 0xe7c4648adb0502))))) (q (q (q (q (w 0x7941d9439f82ba 0x3a1c1cf8829051a 0x3c6280815d01e2 0x3c60788a991181) (w 0x17320f2c37d1cbd 0xb946b5439f8ace 0x3c453b83a48a03 0x98413380288a07)) (q (w 0x6940d482968053 0x28bc3d48cc8852f 0x3c465285fb1e7a 0xdcc13a8cd88ab3) (w 0xcac73646df8406 0x29de57c8ddc8f53 0x2a661b883731051 0x2ab63178ef50c69))) (q (q (w 0x20ec57cc0d708f9 0xae473e83510bce 0x8ec11b8d828bcf 0x7045898a26971f) (w 0x28845c788291627 0x14842f3841f0422 0x2eee7158bb3804e 0x75e12d81d704b1)) (q (w 0x29a2635c5cf18d5 0x34147a14ca5822a 0x232a687c22b046e 0x11145274d6b9776) (w 0x8440d48c2f153a 0xbcc1088a629c73 0x1b6476f4a63939a 0x3c41c08a631cbf)))) (q (q (q (w 0x14c0788e5e9cdb 0x3bd6013841f1132 0x8442458a271c55 0xdec41488bf0b9e) (w 0x1f7c77a8a6306fe 0x9c20f886b1cda 0x298e0298d6b1132 0x3142715c1cd0df1)) (q (w 0x1d143ef84f9170a 0x2f0c08a88bf1c56 0xbcc2d382a1118e 0x3b7c36c89cd1372) (w 0x298c46780f10422 0x21ac44c8d6b00a6 0x148a531c027083e 0xddc54c8cbd1bb6))) (q (q (w 0x1ffa5c2c6df0422 0x294460d4c5182ae 0x268c0348097140a 0x2cdc51a8e2b0e8a) (w 0x1b7c10885af197a 0x84436f8cbd0a46 0x16bc20f8bbb170a 0x1122502ca63004e)) (q (w 0x25942a48c9f14a6 0x11b409e8cd90502 0x15f41088b37069e 0x3464034858d1bee) (w 0x2cdc09e8a350b5e 0x2946108834f08da 0x4f452885230e09 0x11b41718a0512c2))))))) (q (q (q (q (w 0x2e1459b834f185e 0x16bc53182111776 0x268a236c027083e 0x2cdc51a80610df2) (w 0x8444b2825913f6 0x9c20f82410672 0x22fa382c46d0362 0x122e1c087df0916)) (q (w 0x2542238a1d053d 0x1c142d785231c72 0x6c4108825912ca 0x2816013841f08da) (w 0x2814528c4450b19 0x107c01389650422 0x28165dd846d0362 0x9c108848b04b1))) (q (q (w 0x122e20f846d0362 0x6940d48091053d 0x28d461780611346 0x259438285af166e) (w 0x6c4013821104b2 0x3142531c41f08da 0x17525c2c0f1022a 0x2f0c150848b1afa)) (q (w 0x1fc4658a63170a 0x233423681b112ca 0x3b7c36c8a591236 0x1c1444c8a0513de) (w 0x38b401380f1083e 0x122c53147058a3a 0x374c2d388c71766 0x6c410882590e0a)))) (q (q (w 0x9c2d7841f08da 0xa84107834e883f 0x6c40e689811346 0x97c37c8d9888db) (w 0xdec591864c8917 0x26061088a8e8e0b 0x1732502c4cb19c5 0x1a721eec3dd087a)) (q (w 0x260401341e183c2 0x38c234ec41f1192 0x8444148cef1646 0x232446686271a46) (w 0x29aa313c027083e 0x33641ab8a9913de 0x232401385550b82 0x298e2c78619083e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,100611824025647),(4,14564114486),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,810742502202146832),(19,12483739734),(20,9186937963152710967343),(25,1040455770549117063),(30,8892199938872944361518),(33,41210956492128173798057942462054727735),(34,12886425686),(38,139104395854000),(41,105565330784313),(44,1121531011953918133),(45,544755279586764162646475440272),(46,117570471193471488694116358),(49,1032515439619671655611281924127),(50,103916131229862),(51,1094478076094898315),(52,914334090999971996),(53,1085497264984948905),(54,1121530463943147702),(56,9664471073),(57,1139547611231781084),(59,62871226962413673457500296),(64,623997044361407791257462661287),(69,1067480117562171565),(72,842269348726972551),(85,1089937637928345689),(87,1139547611097399488),(91,708186330525489717430808944659),(93,132506721984657),(94,1425454),(95,1040432681274704047),(98,16617236416925606785221221818539524102),(102,76171513983568989845381297),(108,116010826260627),(110,69289822828910869351608530264234631194),(111,1121502421430018193),(112,1139547611097038878),(118,133052584837233),(120,704545),(125,869295894494945425),(127,1121502422705283232),(131,1491095),(132,1117025214175502509),(134,76171514204247570341306537),(141,1121528814205796553),(148,1825580289944514897476308764278790),(152,12483518599),(154,12618090910408166268950),(161,62871116281940435107168392),(167,616550965829870257711048966284),(186,1085494515870081110),(187,708174548775287480635718549533),(191,12886081569),(197,14352026281799475060742),(200,75264598474125008059154606),(201,91819019944070),(202,94018043199622),(203,6604722601792438943887),(204,1022419930287661190),(206,14905419600110310195234),(207,1135039057291722886),(208,99515601338502),(215,14020088509750865256508),(217,8929061902373466005673),(218,1585317652141309984),(219,11677786198),(221,14351810109017361276934),(222,1468229558448218118),(227,623993417178057513059625566343),(232,819750800968704134),(233,1035927981531660455),(234,1035923583082487942),(235,8486322025807343861928),(240,2271889873848535090615370587144226),(242,851283145185796182),(245,309514329630174494103362068497),(252,15637487750),(255,3732416480631746550397719739105311),(256,1342097980676988938),(258,4929100957977402469016370397888576),(262,1135012671898730652),(267,837765199746654346),(270,127008761110663),(272,1414190210337841178),(279,435807790716392139002450395270),(286,138554573168781),(287,1085470326144606353),(289,86742825904327641916506138),(292,950361788171845811),(293,1121528811319918761),(295,1085497265253384365),(297,8523332619639836762283),(308,1121528813937164464),(309,1080969473349263407),(310,18777373889419200718953653516160606242),(311,1035883995898519639),(312,72540161407885065270788126),(331,1080969475833340078),(332,8855504605810728960144),(333,1080969475564880016),(334,26296202859679909463449614),(338,8929075414271926919334),(341,11289668611578937106450),(342,11289920813158069854226),(343,11289920815357093109778),(349,9187564022332975931565),(353,72846304049963393420222550),(354,1121498024323154006),(355,1089971177462849682),(356,1089973376486105234),(362,114859759342597481028821024),(364,517249969341432039186687935647780430217282),(392,129755929501869),(394,11806208973589042167833),(408,10551749296938616569873),(410,136351858475181),(413,98967590600794),(415,1116994968679555130),(416,1121528814205984976),(417,9335115454173991379099),(428,56826155070416369027793036),(430,282270278373146871828672757766),(432,13557440685),(433,1080962878159519856),(439,2515266397298923014271456770277404),(455,1139547611231264925),(458,9335151509361906786461),(459,1121502422369714342),(463,1085494517749383337),(470,7121285486748886106257),(482,19109721485375914416294164928141738016),(483,14794739153262386675778),(488,16980418716),(494,1117025212095135911),(496,936859786657513607),(498,26599578080260235488075790),(499,1135043453593067613),(502,1139547611231740086),(509,9150666051479267508390),(512,53198934889708114599313542),(515,1490967),(517,1085463728604979342),(520,4464634531228745654297),(526,1040455771153162409),(527,12214739030),(528,9187564032779745624237),(533,111611974123661),(534,1139543212044165293),(538,8412557569709195894923),(552,14020088509751603503195),(555,1094507216105824425),(557,1139547609419407541),(559,125358554357905),(561,1085492868750647441),(562,4807475826508591366795195292188810),(566,421988520253898032098287860821870896488503),(569,12470404365078758055954),(570,1121528812594897041),(571,79170608947215),(578,16617236399593237087901235419493253126),(581,788223404419465302),(582,132506453704913),(583,1085466478122246230),(605,134702322532448),(610,111829918476942290041921591),(613,139104060121269),(614,76472970675220451356410024),(615,1085473625216540847),(617,34760011924705551143452694),(619,2031833),(620,62476231120297846563851675032787419202),(621,828762948562706598),(624,127558852468871),(637,869298643206905946),(640,136904768463029),(641,1441199164121079856),(642,1819515829424324652),(645,12654903332112488210463),(650,12987070831177367224400),(655,1621353595046060072),(657,16242229475),(658,1139547061408456877),(661,206716307021912),(670,131953610571830),(673,9335137998564903846064),(675,138546787393625),(683,58035154658959353117409311),(684,479159614510969757535611572467770248142934),(685,1085463729074946190),(686,12618090910408166268998),(687,1896143544348737592),(688,13282160193960348811304),(697,9335174031210079256745),(698,1117024664621465768),(699,1080992019110232232),(700,1117020816129196200),(701,1117024664621220008),(708,76473745663680668939780273),(712,1639371844329504812),(718,1117024664621293736),(721,76473745663674069051441309),(722,1135039063399170220),(726,213862528630830),(728,93696068076206599713513494),(732,36574175444400737622622240),(740,53332555776029),(747,13651694059681800183858),(749,309521584070535900715876286496),(755,133605830910133),(758,13872496542212319518776),(759,284753715345052483775252078606),(762,36272091640008663909163026),(763,13724936101522781667380),(764,14564352151),(770,19647110815760756311769105),(775,710652844971044110869247524896),(776,96718529974000387191210001),(777,869293696008462448),(778,1135041812513849524),(779,9298276039463032750258),(782,9334989355580159500352),(786,11806461196059701379097),(787,8523413675636901740630),(788,96721149956649937485103136),(795,1085497264380846236),(797,106390084339080283384422432),(800,1085473625686122641),(810,14351864145614343323654),(811,4464580488031405129753),(812,14499438098204019736582),(813,130304678666394),(814,14315123789751604543522),(815,2312442300355490579888528234397714),(816,14942159955973048975366),(817,15089733908562725388294),(818,15089887040847405711394),(819,1139516820946133137),(820,3481969),(821,3514655),(822,3547451),(823,1445753894462185570),(824,123315045737123898500644930),(825,9298240001317547622554),(826,68725987057750),(827,3481873),(830,3318037),(831,3350805),(833,3449113),(834,3514649),(835,3547417),(836,188022327369750),(837,3416349),(838,1139544311891157173),(839,3547421),(840,1044962120431968425),(844,76473745663674068514472104),(845,106114683740217),(846,1139534962753921110),(847,33853944681719847509622818),(848,14794739135668052885538),(849,14499591248083033849922),(850,222108865839150),(851,102816082608267),(852,106115153797167),(853,14462706746241732370438),(854,4612095886679368613917),(855,29319808829438023770046493),(856,14564352146),(857,3350827),(858,828762948562706567),(859,16711983320),(860,3186995),(861,1062973769357050028),(863,8855301948225745174700),(864,106115422855195),(865,2332702436106670014641409597054993),(866,69823878667341090608521391),(868,3547447),(869,3383611),(870,3416379),(871,68915671624575129729958038),(873,1121529912375124149),(874,96218677321867),(875,80273610948675),(879,106115422871725),(881,3547457),(882,3187015),(883,10552375365456609140758),(884,14647165200672710262850),(885,1589821252104241226),(886,3318087),(887,14942313105852063088706),(888,15052993570294320398402),(889,80273610948638),(891,1080990364205138054),(892,96218677297287),(893,3689727158897085054986),(894,1089951383434608754),(895,2804242887868810346502),(896,132506654679185),(897,3187027),(898,1139540460647653546),(899,101167352135815),(901,284755528881373903497283764246),(903,134702725243034),(905,11437373169657520209951),(906,1292583126337929242),(908,3514715),(911,29319845736440270149992480),(912,842270998598623371),(913,1080944184179867760),(918,869297544366366874),(919,133606166577325),(921,9335137993064527020204),(922,132505111208081),(923,12654876294568583880726),(924,3481959),(926,284753715345052498618726211606),(928,76169411027718040785748122),(929,133605830836370),(930,842259452384034902),(932,69520097519254220300582954),(933,1080992019110232231),(934,3579060201952221806617),(935,10552186175790359248922),(936,10551929440923711381518),(937,8965959893569615552647),(938,1135043453391888414),(939,3416435),(940,3449203),(944,12618009843415447429145),(946,869298093920878737),(947,1026919683100868776),(950,27506309415048039130251290),(951,86441553801713006451875865),(954,11806208973589243494429),(955,1085473625686147105),(957,1121530463808970968),(958,1562766664964194318),(959,1121530462130938039),(962,4612122915974116999197),(964,8929246551057766998185),(965,10552672619530864033806),(966,1135009369000501275),(967,991321),(971,1121528812326486185),(975,106114483200145),(980,1121529913448865973),(984,80273610948632),(994,8929264569304701395113),(1001,1085497817962438868),(1002,1139547609419415733),(1017,15532703502249109282872),(1018,41377130308686209539849217613772472488),(1033,1094478076094881962),(1034,86441553801710807428620317),(1035,41875732786451682312077987517155360936),(1036,869295345544462493),(1038,837768498281513018),(1040,864771402066083904),(1042,76473708761179824573751496),(1044,98967590600790),(1046,80273610948698),(1048,80273610948704),(1049,105559626555456),(1051,133605831188693),(1053,133605831123122),(1055,132506990280849),(1057,16643727447),(1059,1135006073687965820),(1061,96768768655505),(1065,15436464218),(1066,139104127139936),(1067,1139547609687883957),(1069,36574286156395326617550880),(1070,9187568552321285054647),(1072,16926990841650492131713038),(1073,100067437764751),(1153,8855473062466563088465),(1163,125359158403281),(1164,16108011694),(1165,3383583),(1166,19647258394216945615552526),(1167,1445673074652561430),(1168,124258371461259),(1169,1292568831210160160),(1170,136355548889177),(1171,10551947470165694996502),(1172,86447346525242053827764246),(1173,139104395952245),(1174,19647110820264355939139598),(1175,1072112597870639041122626953241),(1176,3449209),(1177,12886179873),(1178,1445722008624889912),(1179,36574286156377732283760672),(1180,16309420062),(1181,133606233923782),(1182,114362766901263),(1183,309521583664748077786442694688),(1184,1121529911972389045),(1185,36574286124865180886564896),(1186,8597218666330316988586),(1187,136904701657289),(1188,2892063),(1189,1139543209829400749),(1190,3088695),(1191,309517654212968340240143351840),(1192,1026919682631073959),(1193,26296202859679909463449626),(1194,1080943081916342302),(1195,100617260703894),(1196,2398346971400487747601),(1197,136905372827849),(1198,100617260548153),(1199,869295344739156113),(1200,139102986346675),(1201,3547423),(1202,102816082608270),(1203,69520134529876093897367686),(1204,34760233285634986286137366),(1205,869295345141883040),(1206,11806425149669892284448),(1207,1080949679992873053),(1208,86441553801713007995387935),(1209,616567288468577138173910843565),(1210,76473561196214090502406312),(1211,12987016787981636935697),(1212,10551947470165694996494),(1213,12214067223),(1214,1094477525801844870),(1215,2031705),(1216,1139543212044017839),(1217,76473745663680668939780263),(1218,614054833771673477131127750681),(1219,1080959577744744497),(1220,9335142493365619548306),(1221,10551974489564368805902),(1222,2028466291749516060052333485178886),(1223,139104596893867),(1224,37781330205425513064038426),(1225,14564352155),(1226,102816082411559),(1227,139104396050640),(1228,1044962122311065775),(1229,1139547611231568050),(1230,139104396001482),(1231,1103514962096447634),(1232,1139513522008596634),(1233,80273610948694),(1234,1292601819780579388),(1235,3514721),(1236,2892097),(1237,1445708812874547232),(1238,76471679376112044857458838),(1239,3449143),(1240,10588683330128273858582),(1241,103915594293263),(1242,3121473),(1243,56826413437437686706446470),(1244,3383643),(1245,15435423774),(1246,1121528813870096557),(1247,2580767),(1248,37783211917454912755327005),(1249,124806650757288),(1250,594245071879327059109264850984),(1251,1139531664957218976),(1252,1040432131049119914),(1253,5111783787408652625982233968566452),(1254,3383607),(1255,1085466478122491990),(1256,240186664156269352916145717279),(1257,2398324453952576544793),(1258,869297544769151130),(1259,2810167),(1260,16926990787607296603275286),(1261,16980418780),(1262,3449175),(1263,2810143),(1264,26599578080260235488083990),(1265,3383639),(1266,3088727),(1267,8965941876972485672984),(1268,1292563332980850710),(1269,869290946961080477),(1270,1139516820342284448),(1271,1116998272918667321),(1272,1040432131183337622),(1273,2892119),(1274,3416445),(1275,9187573042176412975271),(1276,56826413437437686773571754),(1277,7121294490094010843182),(1278,1044962120432017583),(1279,14315123807345938333762),(1280,16980418748),(1281,3579078226246335963158),(1282,9335169527061367193785),(1283,9187573055923462799573),(1284,599232499111769452597506064552),(1285,1139547611231617208),(1286,869297544769192109),(1287,133606032556210),(1288,16309330098),(1289,846779546229497995),(1290,103366643826827),(1291,102816149790886),(1292,129755929600175),(1293,1085473625686343855),(1294,1121523314097250473),(1295,10552240204141474078742),(1296,133606502359210),(1297,3416411),(1298,2842967),(1299,1040428282691272873),(1300,133606166642866),(1301,9298280537558256320614),(1302,9298028305192797995054),(1303,1139547611231748312),(1304,1121524407836917846),(1305,1040432130981970062),(1306,103366643761299),(1307,9335137994165582364860),(1308,1089997560506671187),(1309,1134992872366907451),(1310,8929061886975671803965),(1311,783706608773414958),(1312,85768349671451),(1313,15369650290),(1314,9150670557827942449320),(1315,869297544702107818),(1316,16711983288),(1317,132505715417264),(1318,16912711773),(1319,13557538989),(1320,15167996047),(1321,131955691233424),(1322,11806208971939372072977),(1323,1085470876840091821),(1324,3383667),(1325,7084382987553988771984),(1326,37783211994006760236449824),(1327,37783211921949166198521888),(1328,136904835449001),(1329,39383105627228854651120282486273114198),(1330,6899789433930282745880),(1331,9187564043223428407462),(1332,102816753819802),(1334,136905574031544),(1335,614090802156015483349516943504),(1336,2028404384168011861222355525255174),(1337,309519770017737215563647942678),(1338,13872496542762679066649),(1339,309520072655047512639608127520),(1340,1139544860908757149),(1341,136905372278929),(1342,136352328237113),(1343,1121528813870252205),(1344,6863008486290155315225),(1345,9335169526511208620205),(1346,14020088512500852293692),(1347,309521584070553912365539541018),(1348,15167873163),(1349,96218878451854),(1350,126457864372369),(1351,139104396001450),(1352,102816149790862),(1353,139102985822269),(1354,139104597450972),(1355,66526225309751),(1356,869298644482064470),(1357,139104060407989),(1358,103915594293390),(1359,96218677321870),(1360,11585073225236054728730),(1361,1085473625686335657),(1362,1085497268072218825),(1363,72846340947973834312122568),(1364,96218878623886),(1365,1121523315305357481),(1366,9187523502581048852648),(1367,1139514622124294230),(1368,1693481561116835896),(1369,113647919167118731203190840),(1370,1139544860908855483),(1371,5050916748228279694518374927654944),(1372,1099011913835569335),(1373,1396207697464320022),(1374,1121523862846480534),(1375,1135041812513890484),(1376,76171514204269011489185972),(1377,7084401006900703273116),(1378,16106864687),(1379,544755278406032920444406988938),(1380,136352328261805),(1381,134156727935154),(1382,1135044011537080521),(1383,13872496542762007986201),(1384,113643639274792352479641625),(1385,1121515067424448672),(1386,96218408665227),(1387,16106512408),(1388,8486326530506415587462),(1389,106115020226720),(1390,1094496219781619895),(1391,9150454358654328406176),(1392,9298280542513307254996),(1393,1094477526070542490),(1394,869297544030929050),(1395,139104060383445),(1396,136351656190009),(1397,29319845722916825407553568),(1398,12987016787981636993041),(1399,1094477526070509718),(1400,1121523315976634537),(1401,134156727894228),(1402,136905573990569),(1403,6715398548333900587023),(1404,14228807835),(1405,1292581477406097430),(1406,1292586425544015904),(1407,132506319282349),(1408,10551929440923711389721),(1409,86445058993852981432500255),(1410,1094498968359362743),(1411,27808651491856696322809878),(1412,693282995252667918627511648273),(1413,1292566082363932698),(1414,1121528813869965457),(1415,139104597278893),(1416,11806208971939372072975),(1417,1040455770481967273),(1418,11806479192865420607517),(1419,596758433233301074223644999712),(1420,1085497268072095913),(1421,1121528813870252208),(1422,29319698144468883111936022),(1423,810743601982406702),(1424,7626978365443625745080110658355225),(1425,134702725243050),(1426,29319698112917294823981078),(1427,10551803340134145040406),(1428,1032515441575152628765896966170),(1429,12765709902292852490266),(1430,29319845736440270149648410),(1431,116009685147786),(1432,1099011914909311159),(1433,10551947485558790660121),(1434,15167996043),(1435,103366643802266),(1436,26599578080272879938953242),(1437,309514329630174497402702397472),(1438,1544765462205054998),(1439,824254950418817166),(1440,16926990841650492131721238),(1441,129755929501835),(1442,3514711),(1443,1040455771018895529),(1444,1094477525802115206),(1445,1562802403186180128),(1446,1059731987518848873676346228762),(1447,1544752266454679566),(1448,26599578134303431016497166),(1449,133048558100567),(1450,18943527341844850648433164718503567378),(1451,37782916796576829731733536),(1452,1085494518957400233),(1453,12987052816778924392473),(1454,6936818045462168944774),(1455,75264598217393437865787560),(1456,109413756493959),(1457,8486331036855090659496),(1458,10588976081698453446681),(1459,10551929453568162258970),(1460,1139540462862344379),(1461,2515308503280075497729613917339700),(1462,824256049930616982),(1463,1950094376806318112),(1464,869295345343209638),(1465,1026919682631098536),(1466,139104126099486),(1467,1121529913046130869),(1468,4612122915974116933661),(1469,124258371362955),(1470,1116992769119412278),(1471,299616249518986732073845473305),(1472,29319808829440772280672285),(1473,1292583676697788442),(1475,940939013525403965817992208413),(1476,8412557569709464420508),(1477,1062974871553343688),(1478,1139544860908806301),(1479,130304678682797),(1480,16107552798),(1481,792729753094414482),(1482,914331891708084358),(1483,13318999627365622546498),(1484,36573216146123571549315086),(1485,12618117929806504124441),(1486,849303339624973870246088081440),(1487,33853944717761840547381292),(1488,13651113095330674655303),(1489,10551929440373620023313),(1490,710650428004830577800832614425),(1491,4021727996733640753158),(1492,72542670448848202592682128),(1493,124828527693248773672034402),(1494,1085473625619144864),(1495,139100771688604),(1496,131948912320601),(1498,136903694680181),(1499,12765709898993713274909),(1500,139104395952309),(1502,1103514961828012178),(1503,1139514622124294240),(1504,1139536064882999453),(1505,102816284008602),(1506,1765467133854670854),(1507,1558357077675171922),(1508,571996609764109550677930729494),(1509,1139516820946280621),(1510,11806353092076122865689),(1511,1589900968979234908),(1512,1103484725190959258),(1513,1085473625686147217),(1514,1135043453861503065),(1515,134702725259445),(1516,1139547061072363632),(1517,102261091672122),(1518,85768417255452),(1519,931043344219167655751412547668),(1520,1139541007517220880),(1521,1121524415823814868),(1522,869298093920854161),(1523,103366643605651),(1524,37783211944481459865616416),(1525,37783211944482009621430304),(1526,4464548965583463874585),(1527,1589806406616678432),(1528,9298240001318688735419),(1529,9298280542513239957673),(1530,1139516821147566234),(1531,1121523865061089449),(1532,1089975025887764626),(1533,8929066404873044705419),(1534,6641625096034969722911),(1535,139104395927753),(1536,103366643654795),(1537,139100771688602),(1538,9335174016363987919017),(1539,10588994098295986184221),(1540,1094477526137757862),(1541,626470505333424719107692363808),(1542,247603725590029681966163705866),(1543,1121502422705299632),(1544,8560329705972183711912),(1545,1139544862318362829),(1546,8929061901822569136274),(1547,136905573728345),(1548,16175087821),(1549,15839223947),(1550,2398328957001978265617),(1551,9298280542513911234761),(1552,9335174024610325127337),(1553,123615100291544634567647238),(1554,11806479192865622130720),(1555,96718677547955175890878481),(1556,1139547610493149365),(1557,139102986395821),(1558,1139547609687875765),(1559,8929070911221921120426),(1560,3579060207452397232153),(1561,842273746773524627),(1562,1121529912375042229),(1563,1121515068766740661),(1564,623997044361407791257462669479),(1565,1139543211641249949),(1566,139102986281117),(1567,11806479223652350337056),(1568,1139547611097399465),(1569,1121528813870317752),(1570,7084346957107501006992),(1571,117269494144196338226946082),(1572,96768768688273),(1573,122407096840658888262115334),(1574,139104597450940),(1575,98967590600728),(1577,10551947467966604615705),(1578,1777869),(1579,1094478076094898330),(1580,1121529911972421813),(1581,1139544862318100653),(1582,869297544769175725),(1583,73450729886136926427529384),(1584,134156727935186),(1585,1089970077414260850),(1586,138544975421470),(1587,6899906538516784431238),(1588,103375185313602399407587400),(1589,126457394577523),(1590,869295894964699280),(1591,14832705692),(1592,10551929453568162258958),(1593,96768768655499),(1594,1067478468093370536),(1595,1121502422705299616),(1596,1139543212178481356),(1597,122105197422654854925770786),(1598,102816485294234),(1599,837748702038147105),(1600,1085495067505270953),(1601,8892357570358467223712),(1602,1062974868466008232),(1603,623994625919256556317969825948),(1604,133605831155925),(1605,1049435481946013865),(1606,8892272006913349509262),(1607,133606166700245),(1608,9298023808193931911324),(1609,98416425255046),(1610,1040432681274695830),(1611,8412526041763293757582),(1612,8929061902373466046630),(1613,105559626563617),(1614,127008157278374),(1615,1139544860371943580),(1616,1121523862913589427),(1617,106390084321065885076029457),(1618,102816753819675),(1619,15369437304),(1620,828762946549137542),(1621,9335169527061367193779),(1622,1085473625619234989),(1623,8412544060560386654376),(1624,9002812801486598889555),(1625,1121528813870399654),(1626,75264155693717694357012649),(1627,1139516820879220896),(1628,1139547611231699156),(1629,1139547611231699126),(1630,1135039062660710570),(1631,12617969311018801094687),(1632,702630267789516861),(1633,8892357563210836279438),(1634,1589803657770450970),(1635,12987070831177165439005),(1636,1121530463808782505),(1637,132506319167658),(1638,15435964512),(1639,8929021365024385925136),(1640,1134986277444886544),(1641,8412584591307564245134),(1642,68915892971992665942253714),(1643,8412526042313250930856),(1644,846779546095444138),(1645,846779546095444141),(1646,9298239962829606625341),(1647,98967590600734),(1648,9187577558973266985127),(1649,9335169527061367193780),(1650,864790096045736000),(1651,36574286124867380446691360),(1652,102816283992218),(1653,133606166544550),(1654,133606233923750),(1655,102816753819818),(1656,101716571013289),(1657,76473487157030168680571050),(1658,14832787602),(1659,9150454358654328373421),(1660,139103389049005),(1661,139103388950701),(1662,842269349196808334),(1663,139104396050608),(1664,138548934877277),(1665,16106913839),(1666,1139547611231781052),(1667,435806883542358030672054009992),(1668,869297544769216672),(1669,102816753819823),(1670,124258371461295),(1671,626472922447491476327232839853),(1672,102816753770665),(1673,1121502421832769696),(1674,103366643802259),(1675,869297544567840928),(1677,1080949679992332315),(1678,9298280542513306992820),(1679,9335115476167445512380),(1680,100616522227742),(1681,132506319184045),(1682,1121530463137489065),(1683,1139516820946329776),(1684,15435825199),(1685,10469777441),(1686,4464548965584873201724),(1687,130303873360038),(1688,133606166700233),(1689,1139516821147680944),(1690,8966144564796388343986),(1691,1121528814205984944),(1692,1139547611097522384),(1693,1139547610761617589),(1694,86441406101644783734988825),(1695,1121528812326559913),(1696,6510092321),(1697,1139547611231748280),(1698,9335174003719671251113),(1699,1121502422503882782),(1700,15503081502),(1701,7651246110),(1702,16106971232),(1703,15570763865),(1704,2040037),(1705,846779546028138630),(1706,1139516820879220912),(1707,869298094457921712),(1708,564558995521729838427049132200),(1709,7121276478999942758446),(1710,131954348843055),(1711,133057014022191),(1712,16175112368),(1713,614091105974070521880817033383),(1714,75264635363083714307678358),(1715,96768768565387),(1716,134156727894237),(1718,9664413729),(1719,22951780374),(1720,7121271967153038532638),(1721,1094475876803190950),(1722,1116991675178483832),(1723,1540294300922478614),(1724,1540364119910842390),(1725,1134973634403524694),(1726,1135040155125456982),(1727,8892321541011289374784),(1728,96218073235599),(1729,103366643810479),(1730,85772310077578),(1731,96768768712870),(1732,136354877866097),(1733,7674638264414590042248),(1734,68915893012529460567990440),(1735,842273747645841542),(1736,66497856779740531735527564),(1737,1139543211641413819),(1738,76171477315281164759933111),(1739,16108011616),(1741,66526426882078),(1742,74962256293718160435437736),(1743,13355901074),(1744,8412557571359201657000),(1745,102262702284858),(1746,869297544769167533),(1747,9298249016208954138736),(1748,1089956880120168541),(1749,869298094457872553),(1750,1121502422705234089),(1751,103367400738063698075312153),(1752,12987016787981905428497),(1753,68915671624569631903293594),(1754,68915893003520062491336849),(1755,1094478076094898346),(1756,37782289463144991374442527),(1757,1094477526137757831),(1758,68915671629080378624761991),(1759,12013723782),(1760,103367622207080622914215958),(1761,76473450448203899634778257),(1762,101167351849095),(1763,9187564045974153863337),(1764,623997043402050974995499638963),(1765,75263602106724806187786394),(1766,824254950485975175),(1767,75263602093209058765250726),(1768,846779546565165203),(1769,1135039062660751530),(1770,1040432681274720431),(1771,69823878640316744065187990),(1772,133056746537130),(1774,12987070831177367224352),(1775,702614320642777113),(1776,9187577554575019221164),(1777,11437499272096421175318),(1778,8375664084311025746090),(1779,1121521114201645228),(1780,1139513522210095258),(1781,828762948898177171),(1782,85765866643483),(1783,75264524642109965081100456),(1784,9187577545776241746090),(1785,1139516821147631786),(1786,139104932995265),(1787,1139544861982597307),(1788,9297807593624872656977),(1789,7121294491748782022752),(1790,1179681),(1791,15435743279),(1792,15435423768),(1793,15435776047),(1794,133056342933551),(1795,136354877866031),(1796,98967590600800),(1797,85768014356507),(1798,2398346975798534291481),(1799,12482723863),(1800,1035926881885814886),(1801,126456320368698),(1802,1089937637928017975),(1803,132506721845393),(1804,131956831895610),(1805,11437373169657520111647),(1806,10551803352778528759833),(1807,1139544311555645621),(1808,1094478076094898349),(1809,1572897),(1810,11806208974138932191257),(1811,1094478076094685318),(1812,1103507265045233832),(1815,133606770761902),(1816,1121530463808970936),(1817,1121529913381609641),(1818,8892371099850456301735),(1819,132506721820817),(1821,138554573111420),(1822,869295894897729693),(1823,96768768655375),(1824,1139543209292464297),(1825,139104395632733),(1826,68725718564893),(1827,1035926881885814897),(1828,309514329630138465305336471574),(1829,842259452384034912),(1830,1139543212379472041),(1831,1425521),(1832,1040455770549117094),(1833,127008761127081),(1834,1139544862452318379),(1835,390684202673022125654865013973965024206870),(1836,1139547611231649980),(1837,139104395796656),(1838,9298194897145512566875),(1839,15200959386078618779680),(1840,1094500065857601704),(1841,11585118260681968443421),(1842,1062973769558474926),(1843,9003105606937009897652),(1844,14020660488895653052476),(1845,124257498947757),(1847,133056343392395),(1848,1026919682966642856),(1849,68915893003518413156712602),(1850,10551803340134145040398),(1851,1139535513248047272),(1852,9335169500120178032760),(1853,1089956879381307423),(1854,133605830926517),(1855,106115153387550),(1856,138553901154351),(1857,1035926881885814831),(1858,1080990366487117992),(1859,869297544030847121),(1860,10469466139),(1861,12987016787981636984849),(1862,56826413432934087280435375),(1863,68915893008025861477556399),(1864,1139547611298496696),(1865,1139547607540367541),(1866,1085468127255666827),(1867,105559626096671),(1868,10588976090494949449784),(1869,1080980472493310064),(1870,106115489980449),(1871,131956831944768),(1872,1139543212379611305),(1873,37783396411922195417628697),(1874,284755528844466903997535723542),(1875,6936818045460759527558),(1876,842273747377537171),(1877,328052308252839988871399135960322678136854),(1878,66498004475291961021071504),(1879,309520072249192119219465445408),(1880,824255500577489065),(1881,1085468127255675049),(1882,1425511),(1883,16175112400),(1884,12765561280206010277919),(1885,27808651527885493341773846),(1886,37783396411922745173434393),(1887,1121502422235349149),(1888,138546787393569),(1889,828762948562706601),(1890,16913244361),(1891,9187573055923462799541),(1892,9187564030578843320350),(1893,7121235940555579719776),(1894,1085473625216385169),(1895,75262753488934623635546208),(1896,1121528812863414441),(1897,138554572243047),(1898,11585257889863274291250),(1899,11807033199941621514272),(1900,1080963973643771961),(1901,8965964399369407144070),(1902,1121530462466449589),(1903,11806758476516061282336),(1904,76473745663680668939722921),(1905,1121528814205796521),(1906,1139544308938367149),(1907,68915671624570731549229206),(1908,56524034381555443589898378),(1909,1089933787825168407),(1910,8929309605296813834354),(1911,132505111445677),(1912,1292580927314640918),(1913,75264044855604722401665196),(1915,240186966941167111731060932625),(1916,1012665177679264893948108488729),(1917,1121515066753458342),(1918,8929061901823307538601),(1919,1237131),(1920,12765709902292852555850),(1921,1121528813869990061),(1922,599221316474133020535635976306),(1923,1089933788496273439),(1924,133057014513778),(1925,114912724074666),(1926,102816082632846),(1927,102815679758382),(1928,119308287025286),(1929,4888575734109611359928573638164505),(1930,1089933788496273433),(1931,1089933785677684759),(1932,842273747377438855),(1933,1860035030454779926),(1934,103370241644737440403423254),(1935,1094477526070108243),(1936,842273747041968275),(1937,864738961506164759),(1938,842274297670353043),(1939,824254950485975186),(1940,309521584070549423609117614102),(1941,1544785255830536266),(1942,1589819052812451862),(1943,1121496924475957398),(1944,1040455772025577647),(1945,105565397712943),(1946,1121496924341788841),(1947,12765664862997775466522),(1948,1139547609688113333),(1949,1139543208419590174),(1951,1134975280180633631),(1952,1135041812513890473),(1953,8929070911222122463402),(1954,1414228693244788762),(1955,2332714816413794306795509387616273),(1956,1044962122311065646),(1957,27506087995559712257204238),(1958,846849518089044367295929557064),(1959,54102640413455298880331802),(1960,1032515441575152628214060523546),(1961,8412584591307429953678),(1962,10551929459065653248025),(1963,133604757184693),(1964,7121285486749557366959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2048908 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16342e1843b1521 0x122a535c2110b0e 0x18fc1ab8a3508da 0x1b6436d89cd13ea) (w 0xa0c44c89ef074a 0x186443580f104c2 0x9c10885870b1e 0x1732236c41f1192)) (q (w 0x11b45138a6314d6 0x232401382110b0e 0x24d458a446d883e 0x1864078889913de) (w 0x24d62778ce68917 0x233c3138d7d08d9 0x10ec2c6446d8d3a 0x10ee4a2825b0b9a))) (q (q (w 0x232401382110506 0x8440134627883e 0x107c464843b14c7 0x230422888be94d7) (w 0x1b6c2c7845193ea 0x9841d282110b0e 0x189c44c89ef14d6 0x233c01380f10c32)) (q (w 0x18c2313c46d0d3a 0x161c6778b230b82 0x23245c2c211139e 0x10ec4644bb3919a) (w 0x9c5d98211083e 0x10ee313846d083e 0x17ac4668b8514d5 0x1a74467846d0876)))) (q (q (q (w 0x232c20f88c9004e 0xe9433780428877 0x984141889913de 0x107c464886b01e2) (w 0x297a236c0270a3a 0x22644f787df1c8a 0x33641ab8a9903ca 0x3c44678d7d08da)) (q (w 0x38c446681a51196 0x148c1618cef1646 0x10ec108841f1192 0x164c382446d804e) (w 0x148c161821108da 0x107c46480270876 0x45427b84e48587 0x120c1aa84730dde))) (q (q (w 0x17542e982a10552 0x158439d873f0e06 0x230c310861f07e6 0x6d21f9c409115a) (w 0xfcc2f48a9509d2 0x24c44d388cd13de 0x1b8462089b914b2 0xe8c63c86d90dba)) (q (w 0x22643ef844b084a 0xd5c1c0899704c2 0x7642b38e4d1632 0x1c146798829185e) (w 0x232c462886b01e2 0x162c29185350a3a 0x107c4648593004e 0x118c14a8e5a87e7))))) (q (q (q (q (w 0x155449b443b9a3e 0x11b62e585c504c2 0x182446689ef0876 0x226446280f11052) (w 0x193432884a50bd2 0x10ee20f88c90b26 0x194467189171881 0x159c4cb81a50b26)) (q (w 0x172428c44738a46 0x1f7c37089a71182 0x11cc1ab83810746 0x3c42b389970896) (w 0x98444c8523118a 0x20a41bd843a88e7 0x11cc726443b804e 0x107c46482c30876))) (q (q (w 0x9c1f9820b0a46 0x11ce09e818287e7 0x34cc17182931bd2 0x37dc50283b119c6) (w 0xfcc6fa837716d2 0x107c46480270b26 0x25fc1898ce687e7 0x233407888c10f7a)) (q (w 0x23346be88c10cea 0x107c464886b0682 0x120e1f988cf0a46 0x17543ae89630e9d) (w 0xa8414988cd1afa 0x2c8c1d78e31022a 0x15fc7a18353069e 0x232c20f88c901e2)))) (q (q (q (w 0x148c28e82c310a2 0x1ef227bc02707e6 0x186407888c1130a 0x310a2e4c44b1afa) (w 0xcac6f0805980b2 0x17244668563159a 0x21ac0d484f70906 0xfcc291841f1192)) (q (w 0x15fc58c88288907 0x23242418c2f0416 0x120e0138523083e 0x18fc3c1896302ed) (w 0x1f7c2c788cd1afa 0xdc41ba8b1917e6 0x9c24183571532 0x233c291841f1192))) (q (q (w 0x35f452e417787e6 0x120e46780f1061a 0x1e0c37180290745 0x19d446044f781e2) (w 0x120c46684f70c86 0x233c29185350b1e 0x310a241c3571132 0x296c27bce31157e)) (q (w 0x233469b89bd091e 0xc343c785da8b93 0x3c41ab84830b92 0x233c29188511196) (w 0x1e3c4a144839132 0x21ac18680f11182 0xfcc6be81771132 0x15fc61745c98896)))))) (q (q (q (q (q (w 0xc346be85c908da 0x5dc241889901e2 0x107c46482c307e6 0x9a2eac02710d6) (w 0x296c69b4627985e 0x120c313820b0afe 0x9c43582c302ee 0xfcc2ea88cd09ee)) (q (w 0x5d420f88c90a46 0x5d620f88c90a46 0x9a4280857f1e85 0x107c46485631a6e) (w 0x69414a80270a46 0x5dc16181750352 0x157e2af86dc8907 0x35f42e486110b9a))) (q (q (w 0xa5424188cd13de 0x214443580f10f32 0xfcc20f88c90586 0x6a40d281771132) (w 0x11443b5448382ea 0x189e2aa85d58c3e 0x1b74498878f0c41 0x189c2e68261074a)) (q (w 0x35f42e4846d0b1e 0x232407888cd13de 0x22641f988cf083e 0x2eac36c43f382ee) (w 0x140e281886a8b93 0x17242f48f431c61 0x11841a0857f0a06 0x2264013851d1196)))) (q (q (q (w 0x158c280848302ee 0x107c464852307e6 0x22641f9802902ea 0x2144291853502ee) (w 0x32d431740298586 0x17a42f588cd1822 0x23142c785bf0c7a 0x231c22c80291196)) (q (w 0x233c16188510b56 0x3c428c872713ea 0x107c46488c10896 0x5d433a88ce82eb) (w 0x230421c85850b26 0x5d6014841f1192 0xa4161828f1821 0x5de20f88c90b9a))) (q (q (w 0x27bc1d284510db5 0x233c07888cd1afa 0x32d457843f39132 0x265c0bb83f31bde) (w 0x9842d588c71832 0x23142e285cd0b1e 0xb0c428841f1192 0x19320bbc1750052)) (q (w 0x11b42f48d7d155e 0x35f42ea43f381e2 0x163c2c98451919e 0x9c44c89ef07e6) (w 0x23342b3855502ea 0x107c46481770ac6 0x23342aa84508907 0x5d42e5858f0ac6))))) (q (q (q (q (w 0x159c54c83af0612 0x9c20f88c902ee 0x107c46485cb0b26 0x18346fb445182ea) (w 0x3c44bd81588a07 0x24c454b861e8b93 0x35f443585c90d2a 0x155442887ff08ee)) (q (w 0x20a42818563119a 0x170414985670512 0xb0c0bb848308a2 0x11de013841f1192) (w 0x231422885c11715 0x23240bb85650052 0xfca014c477083e 0xa444c89ef0fa6))) (q (q (w 0x159c2b188cd08ee 0x5d420f88c9004e 0xb0c4288dff02ee 0x5d62c984ca8053) (w 0x20a41478e41075d 0x107c464802706ee 0x37d419a894a82ef 0x37da161c41f1192)) (q (w 0xb0c0bb86030b26 0x9c014841f1192 0x112c4bf894282ef 0xf542b885cd1182) (w 0x233446280f10b3e 0x180c4e786010bd2 0x180c41489cf0a86 0xa446289ef189a)))) (q (q (q (w 0xb0e20f88c902ee 0xcd657a89171991 0xcd44148cf518b1 0xb0c2fd8e591a2a) (w 0xa420f88c9118a 0x2fbc2ac42c3804e 0x350c19a83091182 0x226446280f10ade)) (q (w 0x107c54a88c887e7 0x172c22581b488a3 0x269c22884e90c92 0xfcc4f783a10dc2) (w 0x5dc44c802901e2 0x9c1bd89cf06ae 0xe820dac41f1192 0x23344f785c70abe))) (q (q (w 0x6d42f485fb0c8e 0xd5c1bd8829139e 0x232407880270586 0x5dc44c8029083e) (w 0x191c246846c836b 0xb0e2f488c501e2 0x1e6446089ab0c21 0x11b4274844b08c6)) (q (w 0xfce46280f10ca2 0x23344f782c30b26 0x21ac2f485fb0c02 0x2264014841f1192) (w 0xb0e0da885102ee 0xcd646283351199 0xd5c2748d2d1181 0x107c4648c4d152a))))))) (q (q (q (q (q (q (w 0x2302228c1771132 0x233419a856f0ab2 0xe8437089a708a2 0x2264626835701e2) (w 0x107c464802902ee 0x15bc6a14335804e 0xb0c19a830913de 0xa420f88c91052)) (q (w 0x69421d42c382ee 0x6d60da81770586 0x214446689ef07e5 0x295c68285e90c02) (w 0x6d41bf85a118b6 0xa420f88c910d6 0x5de0bb8899004e 0x37fa0dac49915f1))) (q (q (w 0x107c46482c38ace 0x178c1a58c86866b 0x7942d588c70a42 0x23240bb8029066a) (w 0x2a6219ac027083e 0x107c46483350586 0x8444a242c3804e 0x27ec54c8567066b)) (q (w 0x2f420f88c90672 0x22fa1f9c0270586 0xa42f2846909ce 0x9c5e181150812) (w 0xe8c50c86d91372 0x75c13085c11922 0x107c464817701e2 0x8441f9889906ae)))) (q (q (q (w 0x9c0f282c3017a 0x39ac73e839a8877 0xa40f2843b0a42 0x9c16180bd02ee) (w 0x9fc64543f387e6 0xb0c05e821107e6 0xb0e20f88c9004e 0x2a640f2848b0fbd)) (q (w 0x231c5188567119a 0x233c20f88c9004e 0xb0c2f4855502ee 0xcd21f9c5ab03cb) (w 0x23241f980bd139e 0xb0c1758027083e 0x188a0f2c1e50a6a 0x55434a893112fe))) (q (q (w 0x101c1998a69022a 0x3c41d783090ffe 0x23340f28555004e 0x218406182ae8587) (w 0x1ae4122824713b2 0x30e61f8ed7188e 0x14401185f306b9 0x56417a82f70c3e)) (q (w 0x246c4e6893102aa 0x25ec06186d90dba 0x3c445688271186 0xa42e7833910d6) (w 0x15540138177119e 0x1ef44f78899119a 0x148457f40c38ffe 0x2f219ac5ab118e))))) (q (q (q (q (w 0xb0c06183f39b06 0x3362161c1e5004e 0x6dc0f2802714c6 0x107c4648567118e) (w 0x16ac51842c38586 0x9c1f9841f0586 0x8441a742c383ca 0x10ee4e782b907e7)) (q (w 0x9c0148a31036e 0x107c46482c303ca 0x231c29085e6836f 0x30c14488290b56) (w 0x9c20f88c90052 0x30e0db82c303e6 0xb0c061843b0179 0x107c464802903ca))) (q (q (w 0x140402140c3804e 0xae4061886b1cfa 0x273c01380530052 0xfcc20f88c90506) (w 0x107c46489cf0572 0x3042021c0270052 0xa446380538a42 0x15320dbc0430186)) (q (w 0x231c0db852103ce 0x21442d580c30052 0xdd41d740438086 0x69402941b78612) (w 0x14841fb8d3480a7 0x171c21788c51276 0xcd401341e58b9a 0xb0e20f88c90052)))) (q (q (q (w 0x71c21b8b490b19 0x794161893b0a42 0x17342e3842f004e 0x9042d588c700a6) (w 0xa40bb80c30086 0x1732014c41f1192 0x30c108825b087e 0x2144021841f1192)) (q (w 0x335a013c0270052 0x1312014c37d06f2 0x40c65f8de30c36 0x1d644ee871b0d92) (w 0x1bc2021c46f0e2e 0x2c82029c4b9097e 0x39c2061c6d90ed2 0x5de1d983b103de))) (q (q (w 0x4d20e3c4c30a35 0x796261851b13e6 0x6c11182d714e1 0xe9405b810f03be) (w 0x12ba161c1590222 0x114c4ff4335931a 0x14dc2ec43f3889e 0x1af437a82ab18d2)) (q (w 0x49c0928c4b0cb2 0x12c407e8101197e 0xaae2ae83eb08de 0x28d46db8e6f0e45) (w 0xfae10881c90396 0xfde1bd837f06c5 0xc0a1f5c1bf07d6 0x23d46d0836305ca)))))) (q (q (q (q (q (w 0x26cc0ab441f837e 0xc2458a86d91236 0xd3440581610606 0x22941f5890f022a) (w 0x107c1be87e906e6 0xd345718dd8869b 0x72c20f823b045a 0xd340e48b5c869b)) (q (w 0x35459a872287d7 0x72c29181c907d6 0x1c8a06ac34d1b6e 0x352096c12b025a) (w 0xd34101834f0406 0x1c8c1088dd081ab 0x23d406a8da11426 0x7241f5834d037e))) (q (q (w 0x25921a6c6a701ab 0xaf439180d50132 0x35606a8307069a 0xa7a161c2c30741) (w 0xd36639825f011a 0x1c8a1f5c91f0741 0x35412f8dcd00c2 0x58448f83a2883f)) (q (w 0x325c1308371114a 0xd5c47a8a9d1726 0x1843f481151016 0x6fc0e48723025a) (w 0x3c840758355083e 0x5ac48e441f81aa 0x33543d188a51016 0x3ba403f808d04c2)))) (q (q (q (w 0xac417f825f04b2 0x3ac47a8357083e 0x3ba2046c0d51e42 0xd4c17f825f00c2) (w 0x84406a808d069e 0x2362378b6480c3 0x35646c8127111d 0xed220fce971139)) (q (w 0x3361938c77019a 0x398a21bcc0718a5 0xa9c70e843b937e 0x118e13f8a2688a3) (w 0x3d6223bcd8d1ab1 0xdcc4fc44838642 0x122e6d282750406 0x12cc29bc9d71bc5))) (q (q (w 0x156663c80ae8a87 0x1f2a2afc4030aed 0x103c5bd45658616 0x172678b81548ae3) (w 0x1e922eace1d0f95 0x2a3c48545e397ca 0x180648285230b4e 0x1846144828f18c5)) (q (w 0xec40f782e918c5 0x7cc4cb461b8766 0x254786461f809a 0x18fe10880bc8c4f) (w 0x191e0818ef118e1 0x15dc1e584031b91 0x192615882bf1a3a 0x363c6e282ff12c9))))) (q (q (q (q (w 0x2ffc14d466f85fa 0x2142d487a28537 0x1a766fa89188ceb 0xa4448c429b8536) (w 0xa4620181fb0536 0x2ea414c83430305 0xdfc6fa89d51a66 0xa4467c800e8537)) (q (w 0x100c2a88d1d0a46 0xdc01682ff057e 0x363c17e866f1492 0x15a448c42918562) (w 0x19bc14886350ada 0x5a43e3429185fa 0xed21a1c80911ca 0x59c20f46a79b6a))) (q (q (w 0x37f43538e22883f 0x156448446a782ba 0x24642d5885d1832 0x148c33782fd1492) (w 0x2bfc00746bd857e 0x347437ac91914c2 0x19bc15886bd0c72 0x363c29182fd1492)) (q (w 0x1af633780bd057e 0x30ac6018bc1025d 0x23044b488d08e07 0x25246ee470591d2) (w 0x1cee3ff88cf02aa 0x1d6639d89691abd 0x8e457580a7130d 0x3404648818506ae)))) (q (q (q (w 0x1d6408a8db306a6 0xa8438286a90006 0x26d40d74003857e 0x16a45d841af8746) (w 0x3ac56280031a06 0x2924353802d1b8a 0x82c38182fd017a 0x15ac28e89c30ac6)) (q (w 0xa4435e85530aa2 0xac415e8a490cde 0x363c01b82ff05fa 0x8e626187868007) (w 0x1ffa148c44b03c9 0xbf640687ad03ca 0x229c17fcf1d1131 0x10962128f0a8cdf))) (q (q (w 0x239a35ec54711d9 0x101426a47039762 0x18d431881fb0942 0x229466e83a28eb3) (w 0x209e63288028fa7 0x1122428ccc11139 0x25643d044318862 0x41242ec8a31012)) (q (w 0xe15e80030016 0x2a4053843906c1 0x1d9c21a8075030a 0x21ae00581f90ad6) (w 0x230e10a8a890ce5 0x21ae158886b1231 0x21ac462cd5d0179 0x7b421a486b9aa2)))))))) (q (q (q (q (q (q (q (w 0xc9c06683050306 0x30e42a288c2819b 0x2ccc46448c3860a 0x2b1440587e90f92) (w 0x24de36c891b0b52 0xc240fb83a5086a 0x2f4799826b1186 0x3366a88dfd019a)) (q (w 0xafc066808f10d5 0x306a066c0030562 0x1d4200486b846e 0x9ac49b83a480eb) (w 0x23c03a426b9266 0x614799886b04d6 0xca43b38435017a 0x33468e8ac10612))) (q (q (w 0x2c15882bf1aa2 0x97c17d864880eb 0x83c04b86d51466 0x292464b407580ea) (w 0x3a5412f855b05f6 0x23e158820f012e 0x33618284f703a9 0x75610485231995)) (q (w 0x158c2a8843d14fd 0x1d9c06682fb03aa 0x2c00182b1057e 0xca42b78d1c819b) (w 0x23c6a880cd03ab 0x1d615882bf00ea 0x7541828dd70101 0xac415f87670652)))) (q (q (q (w 0x1aa4418408f8006 0x1d418280bd039e 0xc9c00182bb102e 0x122c0d182bd057e) (w 0x19d42f788d0819b 0x200c47487c11182 0x1a9c05e8db50d52 0x25fc0d58cad18ba)) (q (w 0x75606682bf0916 0x230407a8f2911a1 0x200c47488ed0f82 0xc2405e86a911d6) (w 0x122c15f80cd03aa 0xafc1938524819b 0x36d414d8ce283ab 0xafc0ea8c5d046e))) (q (q (w 0xdcc0d581a30562 0x2462066c0cd0916 0x300464980370aa2 0x79c0f98db50306) (w 0x2a8c1d883af135a 0x28043b38dab064a 0x75606682b106ee 0x3674104c5a711e1)) (q (w 0x3a3c13d80610a5a 0xa6e1d78d5d017a 0xa0c70486a9163d 0xac41d7829b1546) (w 0x2dfc460429b819a 0x23ac4688a4d1482 0x1f0440182bb91d2 0xdd40ea82bf0d52))))) (q (q (q (q (w 0x35846c644f7817a 0xd2c27b82831d66 0x19264e18cbc89ef 0xac4324827b1d61) (w 0xa6c1a584f7118a 0x161a14dc1d5019a 0x1aa46ad84f78422 0x1d9c4e18e090a62)) (q (w 0x334158829b064a 0xc9c653808e8537 0x3340ea829b0c32 0x120c0df8cae811f) (w 0x8545f381a0819b 0x329c6578a4706e2 0x24620d0c3270c32 0x17f40eac4d51496))) (q (q (w 0x79c68e8bf70c62 0x6840d281ed038a 0x283406683030e0e 0x23c1cb8619194e) (w 0x1aa451f41a1864e 0xa6e50a8be71062 0x1c1c06681a106ee 0xe5c6538a0d0606)) (q (w 0x6860478619064e 0x23c383829b0605 0x2f43548d288537 0xa6c1b88caf038a) (w 0x23c1808a0d019a 0xa6e0678ea8819b 0x58c47a8ca3002d 0x201c141828111aa)))) (q (q (q (w 0x64c10783551ace 0x2a143c089a70536 0xd5c1ba87e509fe 0x318c38383030602) (w 0x28340d6852d1662 0x14c46fb8901034e 0x23f435488590a66 0x5c74683ae802f)) (q (w 0x33447186a910b2 0x358200bc1a1011e 0x169c47a40cd8506 0x266447880cd02c7) (w 0x14bc47186a91ab6 0x33600b852d0356 0x11dc5b983a7069d 0x68619283210916))) (q (q (w 0xc8470486a91ab5 0x82c1a7420f864a 0x68410783730537 0x5e00b808f019a) (w 0xc046ea82511bb1 0x180c2658d5505c6 0x2f2c657408f8c9a 0xc242f48ce6819b)) (q (w 0x23c4bf8e9d019a 0x36ac326865109d2 0xc9426d408f9402 0x32ba066c27b037e) (w 0xf440d0ccd7074e 0xe241c58385019a 0x3340d0408f811e 0x6862988389070a)))))) (q (q (q (q (q (w 0xa0c0c983fb0ded 0x5466b80131386 0xaac46b420f801e 0x24144048835118e) (w 0x38642d385bd0692 0x278c52c86691ade 0x1c94395844b0cda 0x145c1fd83e10e62)) (q (w 0x7f42c0857f1782 0x37346e2818312fe 0xb2c6d5858f0a62 0x3554140826102ba) (w 0xa8465b830501d6 0x23c0d08a1b056a 0xc044b084e9002e 0x25c56a42ab8642))) (q (q (w 0xc846f582ab1952 0x232438588d88557 0x574155890b124a 0xad465b830501d6) (w 0x13a404781a11436 0xaae190830112c2 0x324177864508c9 0xacc1818183019e)) (q (w 0x17c6c842cb9952 0xbb4291858d1512 0x60a02fc64f0c06 0x17c32282ef0282) (w 0x17c15a8e6e80bf 0x72412882cb0396 0xc846aa82810556 0x14c46d5820f196e)))) (q (q (q (w 0x23c2cd808f0342 0x203c3b788dc80bf 0x23e28b873112c6 0x27b40ae80171126) (w 0x17c46684e90f9a 0xe242cd865112fe 0x3ac0aa880e8283 0x32546c441a182ba)) (q (w 0x36c439889630342 0x286c140890d0f4e 0x32dc1908d5502ba 0x50402f8dab1aea) (w 0x83e0668e788343 0x13a44b08dd51b11 0xc8450d890d0342 0x5041078dab1aea))) (q (q (w 0x49c407414180be 0x17c00b88930282 0x35d202fc05f11ba 0x50640c896b13d6) (w 0x1f34466897f011d 0x2374277814102ba 0x17c48a80171126 0x121c2e885f4811f)) (q (w 0x13bc3578beb018e 0x25fc6638cc506ce 0x47448a836705e2 0x47600b88930fda) (w 0x1fb408e81730f99 0x23e02f88dd011e 0x27ac627816919bd 0x34ac0ae896b1032))))) (q (q (q (q (w 0x3674723411d817a 0x27ac01e89c306c6 0x50605e896b1032 0x337c0938b011051) (w 0x134428b873112c6 0x207442384ef189e 0x1dbc4084173819a 0x233c28b873112c6)) (q (w 0x1bda0d0c7cf17aa 0xd2429181fd166a 0x133c15982b50392 0xc0c1828c950542) (w 0xc84093892701d6 0x145c398866d12c6 0x23c3c787ff041f 0x11a47ab880c8557))) (q (q (w 0x1f4459680dd170e 0x26e4398866d1c16 0x145c39389f50e4a 0xe0c50d827085db) (w 0xaac260820f05da 0x4740b983210342 0x5c05e805f011e 0x2c9407a88ce8343)) (q (w 0x204451681271bf2 0x6041d787cf17aa 0x13bc52681410706 0x4740b983210342) (w 0x5c05e805f011e 0xad46ea8e128283 0x220c5cd846f1122 0xe0c50d87b7111e)))) (q (q (q (w 0x1c944f181730642 0x50444a84ef0a2e 0x2f402f808f023a 0x3ac37341a1802e) (w 0xc8400b82b50606 0x22442378882841f 0x6843ec8bb7041e 0x26e4398896302e6)) (q (w 0x225427785170e4a 0x17c047811d0282 0x5043fc8017017a 0x5c0a0833f002e) (w 0x5ce00b833e8283 0x11c40ce867d01c5 0x2c2408785f10be6 0x1edc7078acf1736))) (q (q (w 0x38f43cf83090f26 0x206c44482190266 0x24c44f187310d0e 0x145c39288830e52) (w 0x2f408e889509de 0x220c39889631606 0x225427781730a2e 0x17c047811d0282)) (q (w 0x96a0b9c017017a 0x1fe20cec275040e 0x2bf20b9c01702e6 0x148c49c89790f1e) (w 0x72c12b84450b1a 0x68613a8d8700fe 0x68421f84451ddd 0x243a0d0c19d011e))))))) (q (q (q (q (q (q (w 0x1c94576851b1566 0xc246688bd51262 0x38f43cf86951236 0x6842778a4d0f16) (w 0x9d4047805f002e 0x5040b9819d00fe 0x361a08ec0bd023a 0x5ce13a81418396)) (q (w 0x23620cec5a711b1 0x5cc46b85a70212 0x3602084c241023a 0xc9c54e83b51c7a) (w 0x4240b9c275181e 0x22fc3a887be8213 0x8c46b141a19002 0x3332107cf5304b6))) (q (q (w 0x42413a88e70282 0x6ac0d4820e8213 0x10fc2e5414184ea 0x5cc084814104ea) (w 0x1ab2084c1090b2e 0x161c2c281fd0812 0xf414186368283 0x5ce084824119c2)) (q (w 0x1f8c47685230281 0x2e545a1414191a2 0x5047ab80d3165e 0x1946ea87070606) (w 0x221c1c2838305be 0x5c0668e090642 0x249c46841418212 0xd240fe8f26841f)))) (q (q (q (w 0x1a4c36688d1024e 0xa840758803041e 0x72c6ea8c951bd6 0x286c1d8815d1b2e) (w 0x33470483210282 0x50600b88870212 0x23b41ab83831cd1 0x9c61908d55075e)) (q (w 0x169411e843302a1 0x41416580e5019e 0x3d12072ceff0306 0x72437c870703fa) (w 0x9c41d480e482a3 0x5444fa81410b1e 0x1a4c36688d1024e 0x57440180eb041e))) (q (q (w 0x4240668e090642 0x2eda072c017110e 0xbac47687e31962 0x133c50d8d550706) (w 0x234446080e50506 0x4240668e090642 0x3ac10786931446 0x5c443815d1006)) (q (w 0xd1c0fe8c4881cb 0x45c59386930d9a 0x6041d787e306ae 0x57440180e50502) (w 0x38241908017110e 0x3960758109019a 0xec447386c51999 0x238c120803d076a))))) (q (q (q (q (w 0x4240668e090642 0x32542678d968283 0xc840a080e50606 0x39608480cd1c12) (w 0x148c02f82511979 0xb7c15a8d651aae 0xc0c64a84cf05c6 0xc840728109060a)) (q (w 0x5060ce88d680bf 0xa0c0728241023a 0x11540f287b682a3 0x224444287931106) (w 0x13bc75d420f911e 0x242c464823d88de 0x169c51688d91016 0x17e461a420f841e))) (q (q (w 0x90400b820f1282 0xa0414180eb01ca 0x83e0a8815d00be 0x240c4048e4911ad) (w 0x3a4c107888d1212 0xea4141828102a2 0x3ac19080e5002e 0x1f82107c15d00be)) (q (w 0x287c48d8725198e 0x22fc46f84c11002 0x23c08e815d110a 0xe0c0728241002e) (w 0x3ac1078d55075e 0x362a047c32100be 0x1f467081730b7e 0x13540c18eff079e)))) (q (q (q (w 0x33843bf856d1e22 0x694084808f0a02 0x1941c186b500be 0xc8410783af05d6) (w 0x15ec2ce83e0811f 0x1354529825282e7 0x160c0b9877f0ad2 0x371401b89fd0aa6)) (q (w 0x37ac0d281051e4e 0x17c6ea82e30506 0x23c0e580bf0502 0x33840a8405f8642) (w 0xec403282eb0d8a 0xc8402f803d076a 0xf60848241035a 0x4241938d51195d))) (q (q (w 0x33419d405f807a 0x3940848241023a 0x33402f403d807a 0x13545fb403d807a) (w 0x16940f683c9079e 0x414068824b0602 0x292c2d2405f864e 0x2b042fe84d50792)) (q (w 0xc140f68bf70c62 0x18646538caf00be 0x1774732405f864e 0xc140f686311582) (w 0xc9c00b803d1e5e 0x3363548d96811f 0x3441258301038a 0x2f402f808f020a)))))) (q (q (q (q (q (w 0xf430c8ca7195e 0x33202fc327075e 0x70c12587590ad6 0x32bc01e80bd00be) (w 0x17e1938619194e 0x17743548b471b2d 0x4341478b710c62 0x2f402f81e703e6)) (q (w 0x18646538caf007a 0x26fc76a405f864e 0x1f8c40188d11a7a 0x23e44387c11182) (w 0x30846fa803d1231 0x329c657805f002e 0x230202fc3270c32 0x2f2066c92701ea))) (q (q (w 0x18da072c03d1a06 0xed41d783870476 0x17c19380e50512 0x17e01e80bd0d52) (w 0x3960ae895f1bf9 0x1f12084c03d1189 0x37ec3f1410d88ae 0x37f40af80e517a6)) (q (w 0x42405e8e7f02ba 0x34a2072c03d0f82 0x2f40848e09021a 0x35e2086c017007a) (w 0x230421c80f50e5e 0x23942cb85cb12fe 0x277408682890b56 0x39fc46880cd0d2a)))) (q (q (q (w 0x221c08480bd00be 0x39401e87c1002e 0x17e01e80bd0d52 0x12ea066c6a90179) (w 0x2f41c28c4d0d52 0x2d7a072c03d00be 0xf4066410d834a 0x1aec2e08d56819b)) (q (w 0x38c431885230fea 0xc840d481a5021a 0x25fc2f788c0821b 0xa4c0ae879d010a) (w 0xc8405e8d570762 0x47601e87c100be 0x23a408e83830575 0x43446888030f82))) (q (q (w 0xf402f80cd0976 0x2d8a00bc0e5002e 0x12ec00b82b51596 0xc840d2803d019a) (w 0x3b346fe401780be 0x247c407403d82ba 0xc246f380eb0742 0x2dca02fcc0915de)) (q (w 0xc1a066c1e914d2 0x17fc71840e58bba 0x292c26a410d8646 0x4767188c430942) (w 0x130c0a8c0f90965 0x258409e806882bf 0x1a61bb8df317ea 0x4220b9c43b164d))))) (q (q (q (q (w 0xc1824017802e 0xe401b8aee8007 0x4260188752806f 0x83e790822d17cd) (w 0x8b406689c3141d 0xb940f482bf15c6 0x1f447a8881084a7 0x1b6c48d81571002)) (q (w 0x3d4434942718db2 0x1f6c44d88ab02ae 0x9c613883a10ff6 0xa3e6db8be70329) (w 0xe844548acf0f71 0x1a5448d89310db2 0xc1c1298c568557 0x2e6a129c2bf0606))) (q (q (w 0x6a467942bb9e3e 0xb7e26085168597 0xca4001c0030601 0xaec45442ed8386) (w 0x1ee444c83290556 0x277436c83a119ca 0xc240aa86951236 0xaee2988c748557)) (q (w 0x2f2190cf1b0db1 0x258c0ad432592da 0x17ec2f0415b8e22 0xcfe6fa80ae864f) (w 0x13da033c067051d 0xcb4125428f971e 0xd8e30f8dc28497 0x7820c6c18d1819)))) (q (q (q (w 0x3c43a741e18a4e 0xe5e6fa8558870f 0x3121d3c2331a1d 0x68c11740c58776) (w 0xf460d48972845f 0x55a117c277045d 0x10ce04282671246 0x10ee094805118e1)) (q (w 0x179222bcb9d0961 0xddc1a88ab5036a 0xdfc1bd89c288cb 0xe844d482de88ef) (w 0x193a241c7fb1006 0x76c1b7448788ee 0x38fa0edc2cf0446 0x2e432f42cf84c2))) (q (q (w 0x122e2f48ab486df 0x13361bb8a010999 0x93e11d8233049d 0x99613282d50d41) (w 0x1efa267c189158d 0x1464261854709de 0x7a407245598a36 0x377c3e040e5883a)) (q (w 0x2d6c407457b9a56 0x25843b345bd9006 0x17863be84e28bbb 0x24ca2f9cdd304b5) (w 0x21f20a6c15d029a 0x23b448a87cf14ea 0x17e61ba8ade8beb 0x2db230fc20703ad))))))))) (q (q (q (q (q (q (q (q (w 0xb341ae463783ce 0x2294186890c859b 0x6240a9464590ee 0x112c53f40e981d2) (w 0x19263cf8dfc82a7 0x1ce72c823b00e5 0x1aa334c35f1c19 0x6fc75984db0afe)) (q (w 0x7cc2e2406b84fe 0x19a444e44db8b96 0x1f641b688948cd3 0x180c53c466d9476) (w 0x1f3c061890e8ceb 0x65e0cb825e8cfb 0x253a350c2551c69 0xaec2c646a786be))) (q (q (w 0x45e245858b0a 0x12d426386fb0d46 0x288c4ee84e7026a 0x1a4c34a84f309ea) (w 0x609389271d76 0x13ce29c853f0cad 0x12d617c89d70969 0x13a42778a951155)) (q (w 0x1a8e529847c8caf 0x349a354cda91225 0x2a9a356c2810656 0x9a35ac49f122e) (w 0x1612022c045002e 0x1e5a35dc52115e2 0x165477146c584fe 0x17fc5bb806c8b2b)))) (q (q (q (w 0x12c44ef86e68dab 0xd36109834c8def 0x190c16a82250cb9 0x1bee1d183a103ba) (w 0x1cae3d6831d101d 0x3b0a3a7c9e70f95 0x11bc208475184fe 0x20242d3880a8ea7)) (q (w 0x11b6186846c8eb3 0x221408c8e0b0fb1 0x2e0c0aa476f9bda 0x2bd23bfc46f0efb) (w 0x132406147818bf6 0x378c34d8aa08f17 0x1a544d786930d9a 0x2a8454984c48d37))) (q (q (w 0xc123cbc7570d9a 0x226a072c1c501ca 0xa3e2c7bf0616 0x7dc2a847e5838a) (w 0x1fa23fac1c51812 0x203a0b0c80b02c2 0x1b9433c48179b36 0xb4402080e3037a)) (q (w 0x1a0c08781110912 0x5645cc8695018e 0x1a0c08840418992 0x5640208695003e) (w 0xc4c26480f310c2 0x31e2e78c1e8083 0x12c2168c32b1a11 0x12264f189cd0b62))))) (q (q (q (q (w 0x1e0435b82e50d31 0x200a2d8ce591416 0x36c234cc86f12a6 0x265443f46b789d2) (w 0x262c49382f700fe 0x188a40cc9630d92 0x1cc43b9851b0b6e 0x22a44338a7d1032)) (q (w 0x20c62d480bd0f72 0x20c4225861d1155 0x1dcc28d8ddd0c46 0x22a426888190e62) (w 0x219c079841f14fa 0x218230ec89b0f72 0x16dc452481980fe 0x17ac2aa88ab132e))) (q (q (w 0x13443b98a750c46 0xfc424248318896 0xbdc011808710b3 0x262c0aa8111021e) (w 0x20c44b186870d92 0x227c28d85170836 0x107c268881f112e 0x93417b441f81e6)) (q (w 0x1cc44b186c91316 0x3cc30e80bd083e 0x29f443388a90f72 0x18764be8bc2883f) (w 0x204a2d8c0730b61 0x3b846a2481386e2 0x17ec23288130ece 0x21ae2fd8a6c9063)))) (q (q (q (w 0x10e23780431d71 0x220e6478d3107a9 0x1122461ca37132d 0x33ac2c188a70522) (w 0x3d474f83e30aa6 0x97414287b91c46 0x226c05e81c90df2 0x5c79987fb113a)) (q (w 0x5c44c88210126 0xc0453689888523 0x5c71148c58006 0x139e09384e691c7) (w 0x1fea478c0171e65 0x1ee247ec017024e 0x5c4b189019746 0x1b4433589009207))) (q (q (w 0x21fc3ca82a10692 0x20840e486f903fa 0x13bc6bf4901802e 0x30d4453491f89d2) (w 0x145c23788a9096e 0x5fc48f8eb905be 0x2284738829f113a 0x375474f491f802e)) (q (w 0x240448f81ef04fe 0x21fc3ca89030e62 0x1be4103809904ba 0x1c6c00b88210392) (w 0x1e5444d87fb1206 0x23f444d4901802e 0x5c43f8901002e 0x240647880bc91fb)))))) (q (q (q (q (q (w 0x26478c48fd91fa 0x23f441089011207 0xa4600b88990522 0xc140fa82b1066d) (w 0x23f600b803b060e 0x20344658f550f95 0x17764ed85dc9203 0x5fa48fc4c1095d)) (q (w 0x2144054923802e 0x7dc6d047a38f46 0x24962978305060e 0x1c2c237877d1005) (w 0x1e6c60e88009267 0x203459288e8926f 0x24cc39d88c0928b 0x12ac2748937128a))) (q (q (w 0x2f5c173848d022a 0xcdc2ce8a6902ea 0xa4400b830903ee 0x14bc05e89230016) (w 0xf8c675847f09c2 0x25fc26b800d039e 0x216a173c44b1206 0x1c142b3890d1b4e)) (q (w 0xa841a58da11956 0x3ac2d482e70e0e 0x160c224844b124a 0x2f4491820b0afe) (w 0x1474270852f0aaa 0x33ac481897f043a 0x119a173c1cf07c6 0xffc212858b0b7e)))) (q (q (q (w 0xbf4400434b8872 0x3c4c3e542fd964a 0x1cec4b48911101a 0x237478987be87ff) (w 0x4541ff8801117e 0x8cc38383530542 0x172c14a85251592 0x202a1ffc0170ace)) (q (w 0x1f24464890b0bde 0xffc56285a90f46 0x200a1ffc97f017a 0x234447488c11e8e) (w 0x2b2449244258f3a 0xffa255c017060a 0xb9c1a584490afa 0x109425580eb005e))) (q (q (w 0x2c006829112fe 0x138448180bd1246 0x14740e783e319d6 0x11bc56242e7843a) (w 0x24041c382a10bb2 0x246c52c834f022a 0x9ac36c837d1b66 0xc244c3820b074a)) (q (w 0xbb400185631bce 0x874297851d05ce 0x73c1f184e119d6 0x2c0068291002e) (w 0x9ae48180bd1246 0x3612173c5230de9 0x38845778ae306fa 0xc8c007820b05ce))))) (q (q (q (q (w 0xd2e176800b0006 0x4bc4a8837d1c41 0x2c6dd82530646 0xe1e01a82ed001a) (w 0xd2c1c3832305cd 0x33e457f8c3885cf 0xb9c3838dbd0562 0x35441a583870a46)) (q (w 0xac467c8abe85cf 0xc31a8dbd0c62 0x2bfc48c434b8e0e 0xd2c191800f070f) (w 0x4ba1a5c2ed0a46 0x3c7108ce906fa 0xd2c6dd82bf0646 0x2c1768d5105ce))) (q (q (w 0x209c24142e7801a 0xe0402f82ab0ffe 0x17e184801706ae 0xaae2bf85c71c5d) (w 0x36dc08a805f025d 0x255c07582ab15c6 0x1d0c00583370386 0x2b2452d800d057e)) (q (w 0x17e6dd801705ce 0x2ae42e386a30891 0x33bc5eb857f0b06 0x2b243a18a5b00be) (w 0x4246dd82bf006e 0x240c13582e7002e 0x2c00682911246 0x202436187c680bf)))) (q (q (q (w 0x1e8446b88c7120a 0xf82155c97f0b56 0x15d4522845d0afa 0x7dc52d87430af2) (w 0x36ec15f805f1592 0x9ac17382ab0212 0x5c4918903017a 0x160c1f0405f801a)) (q (w 0x15e42ba8cef08ba 0x2b2135c1f7066e 0x4bc09d813f0d7e 0x15f45718db70b8a) (w 0x2c00b84490b06 0xdc6dd8093001a 0xdc2308e2e806f 0xafc564874304d6))) (q (q (w 0x24c00680171b76 0x2a3402f403780be 0x1f346d7880e84d7 0xaae466891111ba) (w 0xb9e2378b9b1375 0x381417389e30185 0x238c4bf8e031bfe 0x2c00682911c02)) (q (w 0x2f413589191c0e 0x79446c4037806e 0x1c1448587c91192 0x1fd418082a10b52) (w 0x1674471897f03ee 0x138405e844b08c2 0x23f4075821d0a3a 0xdc1f18093039e))))))) (q (q (q (q (q (q (w 0x24bc38840c380be 0x25a418e8dc10542 0x1f2446488d91016 0xc02135c90b121a) (w 0x1cd40078da119de 0x33ac2d4826b0e02 0x30c224858312fe 0x23f4297851d01d6)) (q (w 0x73c1f184e1043a 0x3414880bd006e 0xde02f80930016 0xdc048c1c90121) (w 0x33e4040403780be 0x3382049c52308ea 0x24c57f80810c0e 0xc5b18dbd0a46))) (q (q (w 0xdc176805f1b76 0xa2c2cb883e8103 0x204191800f1232 0x20602f803705da) (w 0x33a46c2837d0535 0x25a2049c00b060e 0x2324405870301ea 0x16a446c87c91216)) (q (w 0x379c04982a1057e 0x87400185630a3a 0xdc04081cf09c2 0x8747414081817a) (w 0x2040d6852d0356 0x24401b82ed017a 0x3544007403780be 0x17e04c81c91552)))) (q (q (q (w 0x29343368aeb011d 0x1d242d387028103 0x246022866d0102 0xd64215843100f5) (w 0xa841c981310122 0xc045b08d430312 0x9fc77e8b3f09c2 0x5c02f81f303de)) (q (w 0xdc554800d0522 0x98437c81fd0016 0x238c04c81c904ba 0xc8c650830080bf) (w 0x522048c1c900be 0x157a049c0a50146 0x11242c18efb043a 0x1be400b829f0126))) (q (q (w 0x1940d2809904ba 0xc8c18082e116c2 0x29b475640938392 0x2aa400b80930816) (w 0xc0417082e300ca 0xc8c04c81c90262 0x1eb2049c03700be 0x2f742618bdb02e6)) (q (w 0x19b4040808f0a8e 0x11414880910126 0x34471825d04c2 0xc04150830501d6) (w 0x72401b805f0646 0xb8c46280990016 0x17c1918301056a 0x1f2202fc1c9001a))))) (q (q (q (q (w 0x23e40580d51eaa 0x2234048c56309c1 0x24e2d485ab111e 0x28e1f181cf19d5) (w 0x2bea061c05f1c9d 0x1f24047846f01ea 0x1c0c48588d91016 0x2c00682910186)) (q (w 0x24401b80450146 0x20443c68b008123 0x305c04040a38f9e 0x8d41ea814f0bfa) (w 0x172c4ad818904c2 0x5c20685970e6a 0x2c00682911d6e 0xa8401b813111c6))) (q (q (w 0x3412061c24f0e0e 0x3c12780c30b42 0x30e3838eb7056a 0x34840a4cdb911ad) (w 0x25840498e810b56 0x30c4cf82c914da 0x3414880910386 0x17c05e80370016)) (q (w 0x3714224870711c6 0x43e3414f96c2 0x202446b8a39120a 0x3a042d588b511de) (w 0x2444cf88c50126 0x2f401b8045001a 0x3ac38388e300be 0x3a40404001860a)))) (q (q (q (w 0x10a413083930a1a 0x12dc0fd8d430bfa 0x15bc66484db0856 0x30c0d18a7b1da2) (w 0xc1401680011ae6 0x37141508449029e 0xdc00b870716c2 0x238c005800d0522)) (q (w 0xb60a488088003 0x24c040c5ab1d02 0x2c00682910122 0x238c02f80bd006e) (w 0x168431685c48187 0xca400780c3015e 0x475b80170646 0x1142618e008003))) (q (q (w 0x309c48440af9a52 0x24c2d587a1072e 0x1cc4371846108b2 0x35440578d290a36) (w 0xa4402f80bd11c6 0x24401b800b001a 0x2462000c0010896 0x6048800100be)) (q (w 0x22743ca8aed1149 0x35c069825280bf 0x24615f8b050e86 0x24e005809712cd) (w 0x2be32185b30a31 0x30e2a681f707f5 0x2d5a06bc28f1979 0x3092074c5b50b76)))))) (q (q (q (q (q (w 0x270c65941499352 0x320431a414f92a2 0x9bc47241738ade 0x876261871e83f7) (w 0x334c2f988130a45 0x8d61088a910506 0x172135c4d1127d 0x20e0ac81550106)) (q (w 0x35a137c3811b6d 0x3c5c43c40d78422 0x21840db81828517 0x242c30887cb02ba) (w 0xa8400b887901da 0x20343d28085056e 0x21843e541b790be 0x242c30883b50612))) (q (q (w 0x21400b88790b52 0xa6c0b688e88537 0xa8442f87a5036e 0x3c120dbc2b7101a) (w 0x2064683429b875a 0x7d42fc87cb1cf6 0xc24631828d065a 0xa6c743801710f2)) (q (w 0xa7e62988da8537 0x3cc17a86c70cd6 0x184c08e890485c3 0x217c2d485ab1216) (w 0xb8418483131222 0x1f2c14d81810fd6 0x21e400882b7036e 0x6de40682a1002e)))) (q (q (q (w 0x6e44828e311abd 0x217c34a89af05f2 0x1faa0dcc01710f2 0x19ac3d28181053e) (w 0xbd443086c7010a 0x57400b887901e6 0x1e941498d5e8537 0x2ef40dc8159010a)) (q (w 0x24441d7815d01e6 0x20341d8829b0626 0x2fe443c885f0542 0x5c0db82c705ba) (w 0x3fc0bb41b78f96 0x271c30d8ab481ff 0x5de27486a906ee 0x23a20dcc3750c81))) (q (q (w 0x244c488831304d6 0x16ac48285930ac6 0x155440681b91cf6 0x21e405d8293107e) (w 0xa6e46d87cb002e 0xa7e42f8f090306 0x3774163cb531195 0x1cb409e8d931226)) (q (w 0x2144c5891b0e4a 0x57414f880d11d2 0x236c3e5801710f2 0x6dc784829b0f4a) (w 0x454198429f90be 0x1cc43968963101a 0xcac48884d10a2e 0xdd41d983b10c22))))) (q (q (q (q (w 0x3c2414d87a50f96 0x23a414f885f036e 0x3cc1638a02836f 0x236c3e5801710f2) (w 0x6dc3f5880d11d2 0xdd430d8b8c836f 0x13a427781771226 0x2eb446d88e9036e)) (q (w 0x23a40388f09053e 0x1c6784885f0536 0x60456d856718c5 0xa4c05d89050e6a) (w 0x242c2d5844b0fd6 0x2d4c2d482fd1702 0x1f2c46584071e2a 0x23a400b887910be))) (q (q (w 0x1c4448880d024e 0x104776417791b6 0x2d4c3a681eb1702 0x5c43c87cb1196) (w 0x16a448585ab024e 0x5dc3d2816d010a 0x1c444888db11d2 0x2bb2038c85f101a)) (q (w 0x2d4071416d96a6 0xfd42f881110226 0x188433d8b1503c2 0xb54132831d04d6) (w 0x13458d89131222 0x23dc41e826104c6 0x14d42d788db10be 0x27d439886870dc6)))) (q (q (q (w 0x145c39489310e4e 0x5de03888a702fa 0x163c2f4863d1225 0x158c1a08e31132e) (w 0xe94184831d1222 0x1c9c37189f502ee 0x229c0be85170e62 0x2ee41b1417780e2)) (q (w 0x5dc27484ef1226 0x118470288db11f2 0xb1c42f8d5f10be 0x3d0414a41778f96) (w 0x29fc7188c43132e 0xc744888b1b0ac6 0x241403888a70612 0x310a0dbc85f0b56))) (q (q (w 0x296c14a8e311e82 0x2c6c2b18a7f132e 0x12445cb851e83c3 0x78448886210c46) (w 0x1b8449889a70a2e 0xb1c0db8a550dba 0x22e4225844f08a6 0x229c3e5817d11ee)) (q (w 0x242c0bb87a500e2 0x217c2d5890501da 0xc742688ef6836f 0x13bc46d426582fa) (w 0xa7e48985190537 0xc2471884a11885 0xa7c39886e314aa 0x7842468459072e)))))))) (q (q (q (q (q (w 0x24140db82651222 0x5f442f88f90b56 0x1e9403888a70f96 0x6de076890b02ee) (w 0x1d8c07187850bed 0x188437886ef0cfe 0x44c4888493016a 0xb1c0f085170222)) (q (w 0x22e4225844f08a6 0x24c401f819b11ee 0x1b844d386dd0d06 0x1e942d5890514aa) (w 0x242c0db831902fa 0x217c3e5817701da 0xa7a089c071114e 0x146c48884b7067e))) (q (q (w 0x1b844d3811304ca 0x242c0db831914aa 0x5f40bb87a501da 0x1f2c03888a710be) (w 0x13442dc407191d2 0x30bc0348d1681db 0x44e00b82111a1a 0x25920bbc3a3114d)) (q (w 0x2f0a01ac035005e 0xd437e8c93019e 0xc4c17b403580e2 0x33bc59186308337) (w 0x84403841b78422 0x398c4df8e7483c3 0x1b4433585d484cb 0x1c412d81fd068e)))) (q (q (q (w 0x22444898367022e 0x257214fc80d0fd6 0x1bf463183a10566 0x5c0e481bf114e) (w 0x2c9c075829f10f2 0x84c103866b0db2 0x7f41a386d10d96 0x574038825b04ba)) (q (w 0x1fac406811706ce 0x61a14fc8911226 0x169c4858283050a 0x2c9a0c3c071120a) (w 0x7f448d8a330516 0x1c41d189910db2 0xa2e130811706ce 0x2c9c34986a901b9))) (q (q (w 0xeac1d488791e2e 0xa2c453801719a6 0x1c447c829f030e 0x203408b891302ba) (w 0x1f2a06ec8910fd6 0x16d40c6809f007e 0x190c10f804f0b66 0x90447b86a90272)) (q (w 0x1fac489815d00e2 0x16443598746807f 0x87c027806f0402 0x13e35481390c86) (w 0x90404a87a5007e 0x1a5c33b89f50d16 0x45c34986cd068e 0xa8c0388e7506ce))))) (q (q (q (w 0x1fc132801710f2 0x20340ae89130fd6 0x1e94139804e807f 0xfc45383a3012a) (w 0x1b344fa86d9068e 0x39d4349891b0d16 0x203408b80dd00fe 0xd9c0ae80710482)) (q (w 0xfe48988910fd6 0x13e130828302ed 0x2c8a037c4c902a1 0x169c485409f8422) (w 0x18ea08bc90501bb 0x1f2c4748a7509a2 0x286c43c8ef31222 0xd5c1af88a7002e))) (w 0x1b344988725068e 0x23e434986951236 0x55c406415180e2 0x17780fe)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16711606407),(1,1121499123901980838),(4,14564114486),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,1581239),(19,1491030),(20,68915745429563624255717533),(22,69517846773262505013010464),(25,1040455770549117063),(26,1089973924295426162),(27,12550856839),(30,132504104640545),(31,9298248986524824862834),(32,164713615011425913620837435368292778909710),(33,299616249518986732075724759071),(34,1523798),(38,139104395854000),(39,792354774046857937877476016160),(41,123314123386405015691821122),(44,75264672261101301018329269),(45,544755279586764162646475440272),(46,117570471193471488694116358),(47,106394327428013047157358624),(48,1080966727188471920),(49,1032515439619671655611281924127),(50,103916131229862),(51,8965964399369407094918),(52,76472048338016765945921697),(53,1085492317048397993),(54,1121530463943147702),(55,12618117929805699014681),(56,16241770610),(57,1139547611231649965),(58,9298280512273448853643),(59,62871226962413673457500296),(64,9298194876801996939296),(65,7890565457472423925014783756255249),(69,1067480117562171565),(70,86744892187379471762055193),(71,10552618576334530732097),(72,133605830910135),(73,1035930730847658123),(79,134702725243055),(81,10552672619530864484384),(85,1089937637928345689),(87,940940819941210074808477777952),(91,708186330525489717430808944659),(93,132506721984657),(94,1425454),(95,1040432681274704047),(97,9150666051479267647654),(98,2028471242300489109506482273075206),(99,9298280541962477576307),(102,68915671633577930871070874),(106,1080966172666748955),(107,1135039062660833455),(108,116010826260627),(110,133057014022247),(111,1121502421430018193),(112,1139547611097038878),(114,9039999097833006637206),(116,37783101264017565484982304),(118,36574175444388092634726425),(120,704545),(125,869295894494945425),(127,9187505475537887125664),(131,1491095),(132,1094477526070321287),(134,9187573055923462529205),(137,76473487332676601998958767),(139,133057014972530),(141,1121528814205796553),(142,1121528813870055600),(148,1825580289944514897476308764278790),(150,8855279414832968810608),(152,12483518599),(154,12618090910408166268950),(160,16108011610),(161,62871116281940435107168392),(164,13023964301730452537376),(166,8117432186925086834721),(167,75264524642111064458494120),(168,390684371260606371123412858413573271191578),(169,1121528813869965393),(173,1544751716363321358),(175,12618009843414642122777),(176,1080949679992610849),(177,16108003431),(182,871582931875361007489876492305),(185,1121528812863619241),(186,139104395665589),(187,10552627559894419243034),(191,12886081569),(197,14352026281799475060742),(200,75264598474125008059154606),(201,91819019944070),(202,94018043199622),(203,806240551976616082),(204,1022419930287661190),(205,11437526291493953937430),(206,16106971226),(207,1135039057291722886),(208,157236202831886),(215,309520072249192106574746091552),(217,8929061902373466005673),(218,14832787611),(219,1121523863114916015),(220,1085473625619013777),(221,14351810109017361276934),(222,1468229558448218118),(227,12986944724889504055321),(232,819750800968704134),(233,1035927981531660455),(234,1035947225535348910),(235,8486322025807343861928),(237,2515266397298923009770605854867484),(240,133053457719410),(242,284755528844462396549617623062),(245,309514329630174494103362068497),(252,15637487750),(253,126450683027543),(255,3732416480631746550397719739105311),(258,4929100957977402469016370397888576),(260,15436914801),(262,1135012671898730652),(263,842273747243294867),(267,837765199746654346),(270,240188176272914189469111025689),(272,1414190210337841178),(279,6457139636504540332166),(282,76170813164922374863577230),(284,648571678628700176),(286,2535585955985303265378411156332566),(287,1085470326144606353),(289,86742825904327641916506138),(292,950361788171845811),(293,136905372475561),(295,16174784685),(297,1094477526070411414),(308,1121528813937164464),(309,309521583664748077784295014425),(310,18777373889419200718953653516160606242),(311,9335146978823103660189),(312,41875610968181315392596215903927091214),(327,124257364730029),(328,100615112966208),(331,1080969475833340078),(332,8855504605810728960144),(333,1089939836951601245),(334,26296202859679909463449614),(338,8929075414271926919334),(341,1540367428243882072),(342,11289920813158069854226),(343,11289920815357093109778),(349,130304208887976),(353,239478555724302879372056982676053456799775627191435274),(354,1121498024323154006),(355,16241279065),(356,1089973376486105234),(357,9335142475223409205418),(358,282270278373169389826809610246),(359,96218407903247),(360,1121502422638174368),(362,114859759342597481028821024),(364,517249969341432039186687935647780430217282),(367,12987052816778924843040),(374,1121499123834757255),(383,12618437700773613142038),(392,129755929501869),(394,11806208973589042167833),(400,1445703864736694294),(402,11806699895636045004832),(403,1139547611231699154),(410,465522895143708307142464802077541291606022),(413,98967590600794),(415,139104932995288),(416,1121528814205984976),(417,15435874337),(422,72542633514826559015665803),(430,282270278373146871828672757766),(432,13557440685),(439,2312442300355490579888528234397717),(451,1035952171659935917),(455,1139547611231264925),(458,9335151509361906786461),(459,1139547611097497804),(463,1085494517749383337),(467,76473745411448850015985837),(482,19109721485375914416294164928141738016),(483,14794739153262386675778),(488,75264561580636857687212205),(494,1117025212095135911),(498,26599578080260235488075790),(499,1135043453593067613),(501,19647258430245742634549270),(502,1139547611231740086),(505,117269494288329120636485649),(507,9335133469124001595504),(509,9150666051479267508390),(512,53198934889708114599313542),(515,1490967),(520,4464634531228745654297),(526,1040455771153162409),(527,74960485185549673909714975),(528,9187564032779745624237),(530,8928872702804228431904),(534,1139543212044165293),(537,19647258389713345988214801),(538,8412557569709195894923),(539,37782289539703984942719001),(541,26125345419253054536899987026500122338348511674374),(552,37783174879836731571675161),(555,42041297796418856933272514776873041942),(557,1139547609419407541),(559,125358554357905),(561,1085494515534741673),(562,9335151513209727836338),(566,596758433233301089616807780384),(569,121506840666256),(570,1121528812594897041),(571,1139535512979595432),(578,16617236399593237087901235419493253126),(579,9335151504415446753448),(580,1022573837773095336522956595222),(581,1139531664957333621),(582,132506453704913),(583,1085466478122246230),(602,26297162157928486757777430),(605,134702322532448),(610,111829918476942290041921591),(613,139104060121269),(614,9334921798841533825192),(615,544755279586624541161818292362),(617,34760011924705551143452694),(620,62476231120297846563851675032787419202),(627,12765556771658043711519),(633,4464575984432851640345),(635,129757540212911),(637,869298643206905946),(640,136904768463029),(641,9335115467920034455733),(642,1819515829424324652),(645,12654903332112488210463),(650,12987070831177367224400),(657,16242229475),(658,1139547061408456877),(661,206716307021912),(667,12654984380961251581974),(670,131953610571830),(673,284752808613717738307371589654),(675,138546787393625),(683,58035154658959353117409311),(684,12987642788329774776352),(685,1085463729074946190),(686,12618090910408166268998),(688,13282160193960348811304),(690,1089933786348986423),(696,15168037003),(697,9335174031210079256745),(699,1080992019110232232),(701,10469253151),(706,124258371403944),(708,76473745663680668939780273),(714,1121528812326723753),(721,76473745663674069051441309),(722,1135039063399170220),(726,213862528630830),(728,1139547611231650008),(732,36574175444400737622622240),(734,12987624771178794827801),(740,86447124840018257652211738),(747,13651694059681800183858),(749,309521584070535900715876286496),(750,1139531664017686696),(752,27808651527870649867649038),(753,73147133376670464706756624),(755,133605830910133),(758,13872496542212319518776),(759,284753715345052483775252078606),(762,13873086586887336853620),(768,1139543762068127858),(770,19647110815760756311769105),(775,710652844971044110869247524896),(778,1135041812513849524),(779,9298276039463032750258),(782,8965959889170763694214),(783,8486322025807343886504),(786,11806461196059701379097),(787,102816082632849),(788,96721149956649937485103136),(795,100617193595030),(799,12550758446),(802,9150666030035837517881),(803,26297162157928485549760526),(804,106114483200033),(810,14351864145614343323654),(811,73753367191880368671907904),(812,14499438098204019736582),(813,130304678666394),(814,14315123789751604543522),(815,2312442300355490579888528234397714),(816,14942159955973048975366),(817,15089733908562725388294),(818,15089887040847405711394),(819,1139516820946133137),(820,475406757559489587491872391193),(821,3514655),(823,12618662923086179336214),(824,123315045737123898500644930),(825,9298240001317547622554),(826,1139544311152943261),(830,8356976741353006003812947211067424),(833,3449113),(834,3514649),(835,3547417),(836,188022327369750),(837,3416349),(838,1139544311891157173),(839,3547421),(840,1044962120431968425),(844,55009666959171736945557530),(845,710635919714376543991970873366),(846,1139547610359013550),(847,33853944681719847509622818),(848,72846304049974937956704399),(850,222108865839150),(851,37782916774043986778521632),(853,14462706746241732370438),(854,9335174003719268589713),(855,29319808829438023770046493),(856,14564352146),(858,8892375604000712237256),(859,12987503185538090008593),(860,3186995),(861,9187573050424897913012),(862,16912449625),(864,106115422855195),(865,2332702436106670014641409597054993),(866,1121528812326477993),(868,3547447),(869,3383611),(870,3416379),(871,68915671624575129729958038),(873,1121529912375124149),(874,136905506963637),(875,80273610948675),(879,106115422871725),(881,3547457),(882,3187015),(883,10552375365456609140758),(884,14647165200672710262850),(885,1589821252104241226),(886,3318087),(887,14942313105852063088706),(888,15052993570294320398402),(889,80273610948638),(891,460560845968145248022874546198),(893,64475265903537215234865257122017591328),(895,2804242887868810346502),(896,132506654679185),(897,16107044953),(901,284755528881373903497283764246),(903,134702725243034),(905,11437373169657520209951),(906,1292583126337929242),(908,3514715),(911,29319845736440270149992480),(912,842270998598623371),(913,1080944184179867760),(917,136343804387358),(919,133606166577325),(921,9335137993064527020204),(923,12654876294568583880726),(924,3481959),(926,284753715345052498618726211606),(928,76169411027718040785748122),(929,133605830836370),(930,842259452384034902),(933,1080992019110232231),(934,3579060201952221806617),(935,6752314569880270422040),(936,1085468677548400809),(937,36574286205931623916429337),(938,1135043453391888414),(939,3416435),(940,16108011550),(944,12618009843415447429145),(946,869298093920878737),(947,1026919683100868776),(950,27506309415048039130251290),(951,102265050619931),(954,11806208973589243494429),(955,1085473625686147105),(957,1121530463808970968),(958,27808651527870649867649046),(959,284754017687187851874803073046),(960,1139547611231617193),(962,4612122915974116999197),(964,8929246551057766998185),(965,1020135437826175645975857856537),(966,1135009369000501275),(967,991321),(971,8458391268877788209022059355234330),(975,106114483200145),(980,1121529913448865973),(984,80273610948632),(994,105559156531255),(1001,792357796324581029851909455904),(1002,1139547609419415733),(1010,9187518983037966016681),(1017,15532703502249109282872),(1033,1094480824873951402),(1034,86441553801710807428620317),(1035,136345415245854),(1036,43221164334284717909336089),(1038,837768498281513018),(1040,864771402066083904),(1042,76473708761179824573751496),(1043,16912195614),(1044,98967590600790),(1046,80273610948698),(1048,42041886288400676874919353235249922218),(1049,105559626555456),(1051,133605831188693),(1053,133605831123122),(1055,132506990280849),(1057,16643727447),(1059,1135006073687965820),(1061,96768768655505),(1064,864776898751496253),(1065,15436464218),(1066,139104127139936),(1067,1139547609687883957),(1068,136128400686889749762659555718424179056646),(1070,69520318826139907474710550),(1072,16926990841650492131713038),(1073,100067437764751),(1077,1139547611231658168),(1089,1094501718346637516),(1121,9335137996365880688828),(1137,1499169),(1144,12281446447),(1163,125359158403281),(1164,16108011694),(1165,3383583),(1166,19647258394216945615552526),(1167,12618117935304398225478),(1168,124258371461259),(1171,10551947470165694996502),(1172,86447346525242053827764246),(1173,139104395952245),(1174,19647110820264355939139598),(1175,1072112597870639041122626953241),(1176,3449209),(1178,309521584107469935555471933472),(1180,16309420062),(1181,133606233923782),(1182,114362766901263),(1184,1121529911972389045),(1185,36574286124865180886564896),(1187,136904701657289),(1188,2892063),(1189,1139543209829400749),(1190,3088695),(1192,1026919682631073959),(1193,26296202859679909463449626),(1194,1080943081916342302),(1197,136905372827849),(1200,139102986346675),(1201,3547423),(1202,102816082608270),(1204,34760233285634986286137366),(1207,1080949679992873053),(1208,86441553801713007995387935),(1210,76473561196214090502406312),(1211,12987016787981636935697),(1213,12214067223),(1214,1094477525801844870),(1215,2031705),(1216,1139543212044017839),(1217,76473745663680668939780263),(1221,10551974489564368805902),(1223,139104596893867),(1224,37781330205425513064038426),(1225,14564352155),(1227,139104396050640),(1228,1044962122311065775),(1229,1139547611231568050),(1230,139104396001482),(1232,1139513522008596634),(1233,80273610948694),(1234,1292601819780579388),(1235,3514721),(1239,3449143),(1240,10588683330128273858582),(1243,56826413437437686706446470),(1244,3383643),(1246,1121528813870096557),(1248,37783211917454912755327005),(1249,124806650757288),(1250,594245071879327059109264850984),(1251,1139531664957218976),(1252,1040432131049119914),(1253,5111783787408652625982233968566452),(1254,3383607),(1256,240186664156269352916145717279),(1257,2398324453952576544793),(1260,16926990787607296603275286),(1262,3449175),(1264,26599578080260235488083990),(1265,3383639),(1266,3088727),(1268,1292563332980850710),(1269,869290946961080477),(1272,1040432131183337622),(1273,2892119),(1274,3416445),(1275,9187573042176412975271),(1279,14315123807345938333762),(1280,16980418748),(1281,3579078226246335963158),(1282,9335169527061367193785),(1283,9187573055923462799573),(1284,599232499111769452597506064552),(1285,1139547611231617208),(1288,16309330098),(1291,102816149790886),(1292,129755929600175),(1293,1085473625686343855),(1294,1121523314097250473),(1296,133606502359210),(1297,3416411),(1298,2842967),(1299,1040428282691272873),(1300,133606166642866),(1301,9298280537558256320614),(1303,1139547611231748312),(1304,1121524407836917846),(1305,1040432130981970062),(1306,103366643761299),(1307,9335137994165582364860),(1310,8929061886975671803965),(1313,15369650290),(1317,132505715417264),(1318,16912711773),(1319,13557538989),(1320,15167996047),(1324,3383667),(1327,37783211921949166198521888),(1328,136904835449001),(1330,6899789433930282745880),(1331,9187564043223428407462),(1332,102816753819802),(1334,136905574031544),(1335,614090802156015483349516943504),(1337,309519770017737215563647942678),(1338,13872496542762679066649),(1339,309520072655047512639608127520),(1341,136905372278929),(1342,136352328237113),(1343,1121528813870252205),(1344,6863008486290155315225),(1345,9335169526511208620205),(1347,309521584070553912365539541018),(1348,15167873163),(1349,96218878451854),(1351,139104396001450),(1352,102816149790862),(1354,139104597450972),(1357,139104060407989),(1358,103915594293390),(1359,96218677321870),(1360,11585073225236054728730),(1362,1085497268072218825),(1364,96218878623886),(1365,1121523315305357481),(1366,9187523502581048852648),(1368,1693481561116835896),(1370,1139544860908855483),(1371,5050916748228279694518374927654944),(1372,1099011913835569335),(1373,1396207697464320022),(1374,1121523862846480534),(1377,7084401006900703273116),(1378,16106864687),(1382,1135044011537080521),(1383,13872496542762007986201),(1384,113643639274792352479641625),(1385,1121515067424448672),(1387,16106512408),(1388,8486326530506415587462),(1389,106115020226720),(1390,1094496219781619895),(1391,9150454358654328406176),(1392,9298280542513307254996),(1393,1094477526070542490),(1394,869297544030929050),(1395,139104060383445),(1396,136351656190009),(1397,29319845722916825407553568),(1398,12987016787981636993041),(1399,1094477526070509718),(1400,1121523315976634537),(1401,134156727894228),(1402,136905573990569),(1403,6715398548333900587023),(1407,132506319282349),(1408,10551929440923711389721),(1411,27808651491856696322809878),(1413,1292566082363932698),(1414,1121528813869965457),(1415,139104597278893),(1416,11806208971939372072975),(1417,1040455770481967273),(1418,11806479192865420607517),(1419,596758433233301074223644999712),(1421,1121528813870252208),(1422,29319698144468883111936022),(1424,7626978365443625745080110658355225),(1426,29319698112917294823981078),(1428,1032515441575152628765896966170),(1429,12765709902292852490266),(1430,29319845736440270149648410),(1431,116009685147786),(1435,103366643802266),(1436,26599578080272879938953242),(1437,309514329630174497402702397472),(1438,1544765462205054998),(1439,824254950418817166),(1440,16926990841650492131721238),(1442,3514711),(1445,1562802403186180128),(1446,1059731987518848873676346228762),(1447,1544752266454679566),(1448,26599578134303431016497166),(1449,133048558100567),(1450,18943527341844850648433164718503567378),(1452,1085494518957400233),(1459,10551929453568162258970),(1460,1139540462862344379),(1461,2515308503280075497729613917339700),(1463,1950094376806318112),(1465,1026919682631098536),(1466,139104126099486),(1467,1121529913046130869),(1468,4612122915974116933661),(1470,1116992769119412278),(1471,299616249518986732073845473305),(1472,29319808829440772280672285),(1476,8412557569709464420508),(1477,1062974871553343688),(1478,1139544860908806301),(1480,16107552798),(1482,914331891708084358),(1485,12618117929806504124441),(1487,33853944717761840547381292),(1488,13651113095330674655303),(1490,710650428004830577800832614425),(1491,4021727996733640753158),(1495,139100771688604),(1496,131948912320601),(1498,136903694680181),(1499,12765709898993713274909),(1500,139104395952309),(1503,1139514622124294240),(1504,1139536064882999453),(1505,102816284008602),(1507,1558357077675171922),(1508,571996609764109550677930729494),(1510,11806353092076122865689),(1511,1589900968979234908),(1512,1103484725190959258),(1513,1085473625686147217),(1514,1135043453861503065),(1515,134702725259445),(1516,1139547061072363632),(1517,102261091672122),(1518,85768417255452),(1519,931043344219167655751412547668),(1520,1139541007517220880),(1521,1121524415823814868),(1523,103366643605651),(1524,37783211944481459865616416),(1525,37783211944482009621430304),(1526,4464548965583463874585),(1528,9298240001318688735419),(1529,9298280542513239957673),(1531,1121523865061089449),(1533,8929066404873044705419),(1534,6641625096034969722911),(1535,139104395927753),(1536,103366643654795),(1537,139100771688602),(1538,9335174016363987919017),(1540,1094477526137757862),(1541,626470505333424719107692363808),(1544,8560329705972183711912),(1545,1139544862318362829),(1546,8929061901822569136274),(1548,16175087821),(1549,15839223947),(1550,2398328957001978265617),(1552,9335174024610325127337),(1553,123615100291544634567647238),(1554,11806479192865622130720),(1556,1139547610493149365),(1558,1139547609687875765),(1559,8929070911221921120426),(1560,3579060207452397232153),(1561,842273746773524627),(1562,1121529912375042229),(1563,1121515068766740661),(1565,1139543211641249949),(1566,139102986281117),(1567,11806479223652350337056),(1569,1121528813870317752),(1570,7084346957107501006992),(1571,117269494144196338226946082),(1573,122407096840658888262115334),(1574,139104597450940),(1575,98967590600728),(1578,1777869),(1580,1121529911972421813),(1581,1139544862318100653),(1583,73450729886136926427529384),(1584,134156727935186),(1585,1089970077414260850),(1586,138544975421470),(1587,6899906538516784431238),(1589,126457394577523),(1590,869295894964699280),(1591,14832705692),(1592,10551929453568162258958),(1596,1139543212178481356),(1597,122105197422654854925770786),(1598,102816485294234),(1599,837748702038147105),(1601,8892357570358467223712),(1602,1062974868466008232),(1604,133605831155925),(1606,8892272006913349509262),(1610,1040432681274695830),(1611,8412526041763293757582),(1612,8929061902373466046630),(1613,105559626563617),(1614,127008157278374),(1615,1139544860371943580),(1618,102816753819675),(1620,828762946549137542),(1622,1085473625619234989),(1623,8412544060560386654376),(1624,9002812801486598889555),(1628,1139547611231699156),(1629,1139547611231699126),(1631,12617969311018801094687),(1633,8892357563210836279438),(1636,1121530463808782505),(1639,8929021365024385925136),(1643,8412526042313250930856),(1645,846779546095444141),(1646,9298239962829606625341),(1647,98967590600734),(1649,9335169527061367193780),(1650,864790096045736000),(1651,36574286124867380446691360),(1652,102816283992218),(1653,133606166544550),(1654,133606233923750),(1655,102816753819818),(1656,101716571013289),(1658,14832787602),(1659,9150454358654328373421),(1660,139103389049005),(1661,139103388950701),(1662,842269349196808334),(1663,139104396050608),(1665,16106913839),(1666,1139547611231781052),(1669,102816753819823),(1670,124258371461295),(1672,102816753770665),(1673,1121502421832769696),(1675,869297544567840928),(1677,1080949679992332315),(1678,9298280542513306992820),(1681,132506319184045),(1682,1121530463137489065),(1685,10469777441),(1687,130303873360038),(1689,1139516821147680944),(1691,1121528814205984944),(1692,1139547611097522384),(1693,1139547610761617589),(1695,1121528812326559913),(1696,6510092321),(1697,1139547611231748280),(1698,9335174003719671251113),(1699,1121502422503882782),(1700,15503081502),(1701,7651246110),(1702,16106971232),(1703,15570763865),(1705,846779546028138630),(1716,134156727894237),(1718,9664413729),(1719,22951780374),(1720,7121271967153038532638),(1723,1540294300922478614),(1724,1540364119910842390),(1725,1134973634403524694),(1728,96218073235599),(1729,103366643810479),(1730,85772310077578),(1735,842273747645841542),(1737,1139543211641413819),(1738,76171477315281164759933111),(1739,16108011616),(1743,13355901074),(1745,102262702284858),(1750,1121502422705234089),(1752,12987016787981905428497),(1755,1094478076094898346),(1756,37782289463144991374442527),(1757,1094477526137757831),(1758,68915671629080378624761991),(1759,12013723782),(1763,9187564045974153863337),(1765,75263602106724806187786394),(1766,824254950485975175),(1767,75263602093209058765250726),(1770,1040432681274720431),(1771,69823878640316744065187990),(1774,12987070831177367224352),(1777,11437499272096421175318),(1778,8375664084311025746090),(1779,1121521114201645228),(1780,1139513522210095258),(1781,828762948898177171),(1783,75264524642109965081100456),(1784,9187577545776241746090),(1786,139104932995265),(1787,1139544861982597307),(1790,1179681),(1792,15435423768),(1796,98967590600800),(1799,12482723863),(1800,1035926881885814886),(1802,1089937637928017975),(1803,132506721845393),(1804,131956831895610),(1805,11437373169657520111647),(1807,1139544311555645621),(1808,1094478076094898349),(1809,1572897),(1810,11806208974138932191257),(1811,1094478076094685318),(1812,1103507265045233832),(1815,133606770761902),(1816,1121530463808970936),(1817,1121529913381609641),(1819,132506721820817),(1821,138554573111420),(1822,869295894897729693),(1825,139104395632733),(1828,309514329630138465305336471574),(1829,842259452384034912),(1830,1139543212379472041),(1831,1425521),(1832,1040455770549117094),(1833,127008761127081),(1834,1139544862452318379),(1835,390684202673022125654865013973965024206870),(1836,1139547611231649980),(1837,139104395796656),(1838,9298194897145512566875),(1839,15200959386078618779680),(1840,1094500065857601704),(1843,9003105606937009897652),(1848,1026919682966642856),(1849,68915893003518413156712602),(1851,1139535513248047272),(1856,138553901154351),(1858,1080990366487117992),(1860,10469466139),(1861,12987016787981636984849),(1864,1139547611298496696),(1865,1139547607540367541),(1868,10588976090494949449784),(1869,1080980472493310064),(1870,106115489980449),(1871,131956831944768),(1872,1139543212379611305),(1873,37783396411922195417628697),(1874,284755528844466903997535723542),(1875,6936818045460759527558),(1877,328052308252839988871399135960322678136854),(1879,309520072249192119219465445408),(1882,1425511),(1884,12765561280206010277919),(1885,27808651527885493341773846),(1886,37783396411922745173434393),(1887,1121502422235349149),(1888,138546787393569),(1890,16913244361),(1891,9187573055923462799541),(1892,9187564030578843320350),(1893,7121235940555579719776),(1895,75262753488934623635546208),(1896,1121528812863414441),(1897,138554572243047),(1899,11807033199941621514272),(1900,1080963973643771961),(1901,8965964399369407144070),(1902,1121530462466449589),(1903,11806758476516061282336),(1904,76473745663680668939722921),(1906,1139544308938367149),(1907,68915671624570731549229206),(1909,1089933787825168407),(1912,1292580927314640918),(1913,75264044855604722401665196),(1916,1012665177679264893948108488729),(1917,1121515066753458342),(1919,1237131),(1920,12765709902292852555850),(1921,1121528813869990061),(1923,1089933788496273439),(1926,102816082632846),(1927,102815679758382),(1935,1094477526070108243),(1936,842273747041968275),(1937,864738961506164759),(1938,842274297670353043),(1940,309521584070549423609117614102),(1941,1544785255830536266),(1942,1589819052812451862),(1943,1121496924475957398),(1944,1040455772025577647),(1945,105565397712943),(1946,1121496924341788841),(1947,12765664862997775466522),(1948,1139547609688113333),(1949,1139543208419590174),(1951,1134975280180633631),(1953,8929070911222122463402),(1956,1044962122311065646),(1957,27506087995559712257204238),(1958,846849518089044367295929557064),(1959,54102640413455298880331802),(1960,1032515441575152628214060523546),(1962,10551929459065653248025),(1963,133604757184693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2048908 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x258c0c3c5c91019 0xa6c0c6c5190e62 0x242c22a801710f2 0x23a40388283199e) (w 0x1de40574201873a 0xd1c36886cb134e 0x1c422a85e2815f 0xd5c1b387eb031a)) (q (w 0x5c43c88e9015e 0xcca057c8e90536 0x6a40d18e3d1e06 0x5c038817702a2) (w 0x636057890b0402 0x38f41188d370665 0x61a10fc0170352 0x70410f815182a2))) (q (q (w 0x1c40c6825d04b6 0x242c100801710f2 0x19ac0bb40af815e 0xd1c1cc86d1153a) (w 0xfc1b383b315b6 0x18e419c80af0fd6 0x187a01fc20100e2 0x5c03880af8346)) (q (w 0x80400b887902a2 0xfc48280dd007e 0x242c14d80e8807f 0x546103807081bb) (w 0x190c20982250d3d 0x2cac27782d50a32 0x16bc46d83a103ba 0x269c36c877901ba)))) (q (q (q (w 0xd1c36886cb0e32 0xfc453899106be 0x146201fc83d11d2 0x7b42258c631c86) (w 0x96c0a88cff009a 0x19ac038817704ba 0x13c03840dd934e 0x13c06e88e8809f)) (q (w 0xd1c36886cb0db2 0x28da027c03f1226 0x28da06ec8f908ba 0x37402641519cb6) (w 0x5460a8804c81bb 0x194a06ec35701b9 0x11742468bc10c1a 0x9e463188f90b86))) (q (q (w 0x21e20c6c07104fe 0x17a4171830108da 0x24441288c4d0996 0x2f04552895b0c02) (w 0xa0c45388f91772 0x1c413f827918c6 0x229c51e818d0b26 0x13c1ab80dd0506)) (q (w 0xfc489833900e2 0x15946ea8878809f 0xd241d282a10612 0x1a4c48d86cd0db2) (w 0x169c4828eeb02aa 0x242c038880d1196 0x98406ec8a7009e 0x2ac70a8942831b))))) (q (q (q (q (w 0x193c2f486091222 0x318c1c2801710f2 0xfc489827b04ea 0x333c027890b08aa) (w 0x2ae038818d073a 0x258c00b818710f1 0x2ac2748db10e62 0x333c027890b11d2)) (q (w 0x2ae038818d073a 0x9740e5804f022d 0x55c5b3807f10f2 0x2242055c0ab00e2) (w 0x46409387eb0052 0x236a014c07111f2 0x8cc1a98891024e 0x224208bc1150456))) (q (q (w 0x236c093802919b6 0x45e03881a3022e 0x34320c3cd8300e1 0x96c51384450a46) (w 0x1c40c3802903c2 0xa646d81271122 0x1fac4488379166d 0x1c40c3c119024e)) (q (w 0x111c2a8418d822a 0x318c78681e703e6 0x236c093818d1122 0x636014811700e2) (w 0x9fc631818711b5 0x63448285a71216 0x1c408a81170052 0x244418689d08053)))) (q (q (q (w 0x25940db88790362 0xd422285c11dce 0x23e41088d0d09ee 0x98446588e90ae2) (w 0x9fc6318283114e 0x24142d3890b1a46 0x1a9a01ac52300e2 0x18042c7891309de)) (q (w 0x224402781fd0b0e 0x98414188a7006a 0x242c291802900e2 0x23a478388db0b4e) (w 0x294412d4035920a 0x8440278890822f 0x3c1c01a811703fa 0x148c2d3890b11d2))) (q (q (w 0xd60148071120a 0xc242dd83af01b9 0x21e45a989d9164a 0xd477581b10396) (w 0xd1c1ab804f1216 0x232c05586930d9a 0x84444888e91e0e 0x3760fe802900e2)) (q (w 0x15fc3d286b70ca1 0x37412e8e51012a 0x1b34392834706ae 0x242c349891b1226) (w 0x224402780ab007e 0xa403881fd0422 0x23a478388cb006a 0xc2431a8910807f)))))) (q (q (q (q (q (w 0x40c4ec84b70982 0x21e4485872515da 0x1514350891b0f4a 0x10fc04a81b10396) (w 0x96c12c811702ee 0xd40148071007e 0xfe4748f071196 0xfa41f989dd1e99)) (q (w 0x5544f08b250d2a 0x236c4658eeb16a6 0x23a435285ad0dda 0xa412088f71172) (w 0x5ac2d780350a6a 0xa143d28283114e 0x5b201ac03f00e2 0x3bac0aa891b0e4a))) (q (q (w 0x23a478388cb009f 0x2ae01480351216 0x136427488571221 0x16dc226846b1226) (w 0x12c46ee851707d2 0xd5c16389e1164a 0x1c940558ccf0746 0x246c49889dd0db2)) (q (w 0x22e477581550d2a 0xfc130802900e2 0x23a478388cb11b6 0x318a055c0351216) (w 0x1c6038827704fa 0x2ac038804f0f49 0x242c47488cb1e0e 0xa6014803f006a)))) (q (q (q (w 0x203201ac2dd13e1 0x72c61940298052 0x13e1bb8d82807f 0x3792038c1f30d21) (w 0x9646ea834f0466 0xaf40cb40ab8396 0x208206ec2110396 0x2ac0678dcd1512)) (q (w 0x84406e89f11786 0x25c41040ab802e 0x3d2a06ec0171466 0x594014889b08de) (w 0x8dc20487951442 0x1fec03f836104ee 0x19bc093815a82cb 0x1794264815b9136))) (q (q (w 0x339419182e91152 0x1fec44c87b902ca 0x33c403f80dd01a6 0x21fc0e58a3304b2) (w 0x3ac6ea80170156 0x130c44e40dd93e2 0x5ae00b889902cb 0x21fc0b58a2902b5)) (q (w 0x1fec06980eb0156 0x37410988210f72 0x5ae03f801713e2 0x258c274814d124d) (w 0x19bc093871116fe 0x1ee426487fb1136 0x22a463080291132 0x2dcc19182e900ca))))) (q (q (q (q (w 0x3240b5825d03de 0x84c41080d3019e 0x72c45080dd040e 0x3ac00b80ab10fe) (w 0xa4206ecdd513e2 0x2e06e800b001a 0x107428e89691135 0x5c1598c99066e)) (q (w 0x2c15080ab0396 0xa4206ec0f50052 0x72c06e8c151dfe 0x186400b88990156) (w 0x56a06ec0170ff6 0x2aa403f87fb01ea 0xacc64c832919ca 0x2264005887f0396))) (q (q (w 0x5c06e88a90156 0x299c1a68290829b 0x53416481a50352 0x2c0e580dd1152) (w 0x22640b280170156 0x5c42687b9002e 0xcc0fb82048157 0x72c00b80bf04b2)) (q (w 0x339411b8a208067 0xad401981f31ce2 0x5c4508ced0a42 0x2134055800b0396) (w 0x10ec0aa400b802e 0x2ae2d387c88067 0x37625284990bc9 0x210a0a6c37917cd)))) (q (q (q (w 0xa20adc4b7155a 0x13b44ff416599d6 0x35043e0416b89d6 0x5de56b87b282db) (w 0x313a0c3cbd30eca 0x63606f879f1d7e 0x2ad2031c0630051 0x204a0f0c1b50bbe)) (q (w 0x9ec13a84cd0422 0xddc089404f809e 0x112463784668227 0x8440cb82550a92) (w 0x28d4089857d0a46 0x2cdc108813d069e 0xddc6fb8ab50b32 0x133468b8281009e))) (q (q (w 0x133404f828304f6 0x8447a1411384f6 0x13c08983af002e 0x80c165411386ee) (w 0x13e00b804f0226 0x44e00b820b0595 0x263c11585fb19ed 0x2b7a100c377002e)) (q (w 0x5c1d883b3074e 0x33da102c1a906ee 0x5c5b48e590532 0xa1c23981a306ee) (w 0x8140278d331296 0x816089820115ca 0x784193804f1c5d 0x68c0d483331bea))))))) (q (q (q (q (q (q (w 0x8041a7820515ca 0x44e00b83770226 0xfb465d857f1061 0xddc50080171a0a) (w 0x24620f0cdf50226 0x18d426a83f900e2 0x7bc252804f1bea 0x44c2668d4503e6)) (q (w 0x7cc31842018c12 0x8042668d4503de 0xb7453642058226 0x39a102c201040a) (w 0xbba065c4a70196 0xa340c140e78656 0x32c07384cd1a8a 0xd441a780ff027a))) (q (q (w 0xddc5008201040a 0x153434e40cb8226 0x30bc5b4804f0afe 0x7cc1bb81e1002e) (w 0x30b42668d4503ce 0x29ba065c1130196 0x13c48c40e7802e 0x4f62d5887481ff)) (q (w 0xec456f81751231 0x32c0278377002e 0x180c15c84648403 0x87e70080bc840b) (w 0x1332118c04f1d69 0x2ec1d781f702ea 0x1e8212ac3770526 0x3fc08982550462)))) (q (q (q (w 0x21402083e481ff 0x16ac40489070083 0x3fc04d81830266 0x25fc10080bd02ba) (w 0x13c00b80270196 0x3fe274848a8137 0x13c05e809b1c01 0x5c02780bd027a)) (q (w 0x21dc2748d928137 0x246c3928aed0a2e 0x5ec3fb8af702b2 0x9c5be804f0f22) (w 0x4f606580170f6a 0x44c09e82550a79 0x5c4378017009e 0x2dd209ec017080e))) (q (q (w 0xa841a8811516ce 0x1c444b186c905ea 0x15fc2a783d70966 0x7dc6768f43140a) (w 0xa341d7830903d2 0x5ee00b80bd06ee 0x1b1c3d689a70b79 0x30a100c2f713b2)) (q (w 0x15fc27482010362 0x33bc2658115156a 0x5741848a6905d2 0x160403440c3899a) (w 0x27841eb844880d3 0x8042d48d1a8403 0x2f44bf8017004e 0x143a100c04f0196))))) (q (q (q (q (w 0x1a45b48503084e 0x294050820080d3 0x133403480c31a66 0x5744bf840702f6) (w 0x13c065809b027a 0x6040898017004e 0x1f44752880080d3 0xa40c080691006)) (q (w 0x101c0bd84cd040a 0x26c09e815d12fe 0x5c013804f0196 0x5d41d740698226) (w 0x5ec26680690526 0xddc013897f080e 0x5c0658113009e 0x1a60ae813d0136))) (q (q (w 0x20043a980ff0e15 0x2863d68f3b1006 0x17a40428be11bed 0x1e6a052c7530bde) (w 0x2372020c0a50082 0x10602087a70d86 0x1e1c09a8085169d 0x28402080a58f7e)) (q (w 0x9c0c180bd0266 0x14d400b8113009e 0x1a40ae813d0136 0xa4065897f0b5e) (w 0x3a8426640a1840a 0x101c04d81130142 0x3e46bc40a1802e 0x13c5c840c38f82)))) (q (q (q (w 0x7cc67640a18142 0x14847298d3303ce 0x3fe0898205099a 0xa405285a90081) (w 0x26c29a802701fe 0x25ec065897f02ba 0x13c09e80bd002e 0x1a405081830266)) (q (w 0x61c0b488548083 0x1a61d8830913b2 0x2dd403481b107f5 0x2f409e809b080e) (w 0x4540ba80e703de 0x29a41d9804f0afe 0x5c56f84cb19de 0xddc02083b10196))) (q (q (w 0x13e4e686808083 0x552034c5331c51 0x13a43cb409b8d36 0x2964cd80288143) (w 0x2862065c3ed0b11 0x3b1c0a740e7888a 0x3c8c50140ff94fe 0x22643ed889b1066)) (q (w 0x3982089c7fb113a 0x14842f38aff0ace 0x121c197886a827b 0x1b1405e417583c2) (w 0x7860b687b882f7 0x6340b48d471ae1 0x34ac6fe864901be 0x806711818d82ba)))))) (q (q (q (q (q (w 0x1dcc5cd8f1f159d 0xa415f892f0e22 0x49c1af8344840b 0x95651080288463) (w 0xa2132c5210da9 0xae40144273856a 0x9f62ff802884ef 0xa2143c6030051)) (q (w 0x1484014428b8bca 0xa6e2e786148533 0xa214fc97d0051 0x11e401442a38bf6) (w 0xae62e7847a856b 0xa2163c5cf08fd 0x17f401442bf857e 0xb0616080288593))) (q (q (w 0x148a170c9f70051 0x173c57042e38b9e 0xbf6577802885cf 0xa2183c9410051) (w 0x24ec014430d940e 0xcc641b8028864f 0x2b3219bc83b0051 0x2bcc01443478b9e)) (q (w 0xd3661a80288697 0xa21accc5f0051 0x173c60a43639912 0x1b6036802886cf) (w 0x14921c9c5cf17f5 0x365401443998b9e 0xea630b8028874f 0xa21d5cdbb0051)))) (q (q (q (w 0x302401443ad9b6e 0xf962e78ce287c3 0xa21fcc5cf17e5 0x350c01443ff9572) (w 0x107662c80288817 0xa2213ce210051 0x3964014442b9c3e 0x10ee50580288863)) (q (w 0xa2226c5a30051 0x2ddc014444f8d1a 0x11963a1802888a7 0xa2233cb290051) (w 0x64401443ed87da 0x11b671980288323 0xa2239c9390051 0x173c61744799c5e))) (q (q (w 0x11fe733802888f7 0xa2241ce550051 0x173c4e5448b8e5e 0x124e2e78a088923) (w 0xa92253cc610051 0x15cc01442a58b9e 0x13264c180288957 0x6ca265c5cf0f11)) (q (w 0x25d401441b38b9e 0x135e76d8028899b 0xa21c7c38f0051 0x2b7401444db9dca) (w 0x140e770802889c3 0xa21e8c5cf07a1 0x3984014450d95c6 0x14862e78f428a3f))))) (q (q (q (q (w 0xa2291ce270051 0x28bc01445259972 0x14f636980288a67 0xa22a4c5e70051) (w 0x1ea4014454f99da 0x15967ab80288abf 0xa2086c10d0051 0x173c68e45679ad2)) (q (w 0x15d67a880288ae7 0xa2129c2530051 0x9c4014406780ce 0x426084802884e3) (w 0xb2a2bcca110051 0x1cc01442cb8b9e 0x160635d802880e7 0xa22c1c6750051))) (q (q (w 0x1e0401440e581ca 0x9be13780288b13 0xa22c8c86b0051 0x220c01445999026) (w 0x10962e784248b3b 0xa2155c5cf0555 0x187401445a18b62 0x24604880288b47)) (q (w 0x30a06ec0dd0051 0x32c01440c38b9e 0x3fe07f80288197 0xa209ec13d0051) (w 0x994014417582ea 0x86e10d83a28053 0x1d9c4e1852f0a99 0x3a6c10483d484cb)))) (q (q (q (w 0x472104c585081a 0x2f5447643a38506 0xb7c4f9855c8b5b 0x2c022d8c4f10982) (w 0x10443e408d811a 0x1fdc0b4886e8b7b 0x2cdc05e45bf8f6a 0x35c14c88748b87)) (q (w 0x21dc2d485a71092 0x173e14c80d68b93 0xf960d4837f07c9 0x1fe22eac2790179) (w 0x22144438da31702 0x177e17880270fb2 0x10b60d5842d072d 0x11662cf84590b95))) (q (q (w 0x200a2f1c38d10ad 0x179e2bd85e59a56 0x5742f3838b0eed 0x3a7472745f19c46) (w 0x17c471188e70716 0x17c456b857b02d2 0x388c1c58e9d017a 0x25dc3cd45f38af6)) (q (w 0x2d144d38d77026a 0x17e663f88868bef 0x130c4bf832b1c11 0x17e46f186c70bee) (w 0xecc1d881ef0612 0x16a405e89eb0eca 0x1041c5815d1016 0x3c400b85bf01f2)))))))) (q (q (q (q (q (q (q (w 0x388c2f987ad0be2 0x3b121d9c5f30bca 0x179648b86b5132e 0x3a4215cc4970571) (w 0x10421c2c609070a 0x3e46f144118bd6 0xf122f8c86f110e 0x2ed426245f38982)) (q (w 0x2e799800a8bf3 0x115a11cc2390f39 0x17c22fdc70b09d2 0x145c06145f18d92) (w 0x2ab22fecb45134e 0x22722ffc569193a 0x1f14185846f0ec2 0x180e1f388ea8c03))) (q (q (w 0x12dc26184bb0c65 0x15e41248a428977 0x10e42c24249835a 0x17140d3852d035a) (w 0x3d222bcc5310a5e 0x14b40d682090b52 0x14bc1e981a7079a 0x826124857911ea)) (q (w 0x69c708857902c5 0x23d20b1c1ad0356 0x201a124c5791c9e 0x20a423784b50206) (w 0x266443982a711aa 0x152c0d883d70492 0x222c297852d0a9a 0x58c0d681ab034e)))) (q (q (q (w 0x14b427b41638412 0x23d472781630a62 0x440b41638af2 0x209c75e41a78de6) (w 0x1fe422b81ab9022 0x401b880f0e56 0x4143d68d41034e 0x1fec23480eb1dfe)) (q (w 0x33d440187ff002e 0x279431141a781a6 0x1cac07641ad8962 0x1bac28c40ed901e) (w 0x249c09387148413 0xb454a8e808493 0x2f42d58919111a 0x25fc0a586f6879b))) (q (q (w 0x1ee03d80450312 0xc241d2897f0641 0x2cfc00782730602 0x974554826100f6) (w 0xbc0988045079a 0x3ac0828001006e 0x2cbc0d3801708d2 0x12741e78cf50522)) (q (w 0x34c163847d0936 0xb1c0b2402f82c6 0x388c59780d3005e 0x34c6cf8eff002e) (w 0x1ee49488a8805f 0x41a069c50b0961 0x1f14302402f805e 0x4c6436879b1136))))) (q (q (q (q (w 0x52e436824910c9 0x520c4c16307a9 0x58c009401582c6 0x3e0b1800e8027) (w 0x2f020d3c16318f1 0x58c246429182c6 0xc860b18cd6858f 0x375a1e6c1631b79)) (q (w 0x58c22643d382c6 0x6460b1819087ab 0x2e2a226c1630d9d 0x58c642445782c6) (w 0x12360b18b8888fb 0x39ca24dc163195d 0x58c412449d82c6 0x10d60b18434896b))) (q (q (w 0x325a285c1631985 0x58c28f452d82c6 0x14be0b18a368a3f 0x320a298c1631de5) (w 0x58c738454d82c6 0x117e0b1845e8af3 0x25421cbc163072d 0x58c066460582c6)) (q (w 0x16760b1859c819b 0x53a306c1631185 0x58c11a414f82c6 0x4f60b1813c846b) (w 0x3fa0a8c16302a1 0x58c2f240ff82c6 0x66e07c819a82c7 0x4422f2c5e90515)))) (q (q (q (w 0x184620d810f10b2 0x184e05e85ab1a95 0x1eb43ff840703c9 0x13a461688268c2b) (w 0x22b40818d6e8c2f 0x187626187ba8c37 0x38947aa833d0e25 0xde4302433d8616)) (q (w 0x2cdc4b28f0d19fa 0x2f41858b108c3f 0x13a46c988968c5b 0x377428b862d117a) (w 0x45430f87bb0986 0x2d9c03f88810fba 0xedc3238971102a 0x258c37188af0776))) (q (q (w 0x1a244f187250e22 0x1eea30fc8ad0206 0x187e458861f02d2 0x18ee14c8c190b39) (w 0x139e1dd83b909cd 0x3c0230fc61f0ff9 0x1ff2320c3bb0772 0x16ac427464789ce)) (q (w 0x194e16486328c9f 0x247a336c2c90311 0x213a337c3bb076e 0x19d630f88b70b52) (w 0x187c45b85a71169 0x2c4c30283fa8cef 0x8441f6842b19f2 0x191a1fdc2990b9e)))))) (q (q (q (q (q (w 0x186c45787091446 0x289479b442b8ffa 0x1ff445788ad0c36 0xa845e181150772) (w 0xbc433b83fb0bb2 0x187c1dd83bd0eb6 0xfee33a842b1102 0xfec5a2861b0ff9)) (q (w 0x10ae07a87ba87f7 0xc42257c61d095d 0x13bc5a5461b8b2e 0x112c458817f0c82) (w 0x22f40a780ff08ea 0x43418685331da2 0xfec43480170ac6 0xee410440ff915e))) (q (q (w 0x4c36b410d8776 0x160c61d8015001e 0x13bc27888bd0fba 0x432009c8af09d2) (w 0x5c44b80131a82 0x22c445783fb10d2 0xa645ac410d8896 0x4361fd8869021a)) (q (w 0x5fe3208a250cdd 0x113c54785790099 0x22c2026c29916b2 0x13445e817f82fe) (w 0x3fc45d810d115a 0x18ec45783fb10d2 0x3fe6f283a6809b 0x188c3af831b0375)))) (q (q (q (w 0x1ce43b4854117be 0x1304337870d13c6 0xf0c00283bd076e 0xfec4348017112e) (w 0xeec1dc8f2a821b 0x18742b78013066a 0xedc2aa810d1176 0x1441188b30782)) (q (w 0x22d445783bf000e 0x14ca009c639009a 0x374287410d834e 0x192c3268273071a) (w 0x164c13f847d050e 0x4c0868a8319fe 0x22c412088ad009a 0x1aba009c3fb10d2))) (q (q (w 0x1f74440861d02f2 0x1934148806b08ee 0x225c1dd8c130696 0x22c445688af002e) (w 0xf3c1e483fb10d2 0x12d2035c0130b3e 0x4c1e4806b0546 0x187419a4013809a)) (q (w 0x22c4320871713ba 0xf041db8013117a 0x1c00288231166 0x193c45688af077e) (w 0x121a002c04d116a 0xbc38f8f2f09d2 0xee415180a50c3a 0x22b415f88af0776))))) (q (q (q (q (w 0x225c3fe816f0122 0x22c41fd8869002e 0x13bc10e87ba800f 0x1ff40b78007117a) (w 0xeec1dc88ad1162 0x21a44578017112e 0x5fc45d400787f6 0x22f445688af000e)) (q (w 0x280c1c087dc8027 0x22b401b84c100ce 0xfec43488b10ffa 0x4c00388bb115e) (w 0x13043b6401381d6 0x94c08a88b1115a 0xedc00388bb0026 0xfec43483bb0772))) (q (q (w 0x49c3fe4007915e 0xee41db84c10eda 0x22bc00388810776 0x110c55440079162) (w 0x3cc422985850a3e 0x213c14c846d0396 0x21a42d385a9116a 0x22ec00288b707f6)) (q (w 0x22b2002c8ad000e 0x1e1dd83b7095e 0x1ff4456842b1add 0x191c76f88808027) (w 0x5bc18188af0612 0x22c400b88970ffa 0x176415083fb10d2 0x1c243718a230eae)))) (q (q (q (w 0xeec1de80130e22 0x22d42d5884f000a 0x22044c088bc8027 0x22b412484d309de) (w 0x213c00980eb115e 0xedc2d385ab116e 0x1ff40b783bb0772 0xfec4348017112e)) (q (w 0x1417188b51162 0x1c5c4ee80068027 0x22c43fe84e7009b 0x22da035c881115e) (w 0x30c42d4844b1a72 0x1ff445883b70f76 0x300475340dd8026 0x1db41c0811502f3))) (q (q (w 0x22ec2d884c10fba 0xeec1dc83b701ba 0x5c44b87fd02de 0x21a401b88af1162) (w 0x1403588ad07f6 0x22f4026864080d7 0x13645888af00d6 0x17643ad8b45000d)) (q (w 0x141dd83bd0542 0xb3c0ac40059162 0x1ae3718963074a 0xc240358711000d) (w 0x144f88dd501d6 0x5c44b87fd02de 0xfec43481cb1162 0x16009804d109e))))))) (q (q (q (q (q (q (w 0x1e47680411139 0x4e19b82c10325 0x29f42d581911145 0x49c2d489d9114a) (w 0x1ee407a887f1136 0x3ccc4338e231132 0x265c455404d817a 0x1c2c0f284ef0896)) (q (w 0x37626185630322 0xc9c60881e707b9 0x37420f813d0532 0x16a42d588a51146) (w 0x3cc711889d1132 0x1ee405e8f3310ce 0x27a449340dd9136 0x37443f804d054e))) (q (q (w 0x3ccc43380f31136 0x388c3dc81b1017a 0x136415188a8809b 0x11ac27686571156) (w 0x145c6ee83e90a72 0x278417f8b250962 0x277439288990986 0x3a7c34a891b1262)) (q (w 0x228c44d8127124e 0xca42b940dd800a 0xbb4007413d8ad6 0x3ac2d5885c82ff) (w 0x2f414c82fd014e 0xe9c0e181ef03ea 0xeac0bf800f01fe 0xeb41ab80170212)))) (q (q (q (w 0x4ac0cc8464801f 0xde41be800f057e 0xeb4137813b027e 0x29e030888e801f) (w 0x34dc1f2837b08f9 0x4262c98e4d02a2 0x85410583cd0329 0x33f463e852c8277)) (q (w 0x206209fc2111e1a 0x38f412d87bf0612 0xe2c1fc4151840e 0x54429883af09f6) (w 0x49c74485a711ae 0xce4153809b01aa 0x45c10383208137 0x54623682990052))) (q (q (w 0x6220bfcb0b02a9 0x18cc2b686b1056a 0x9f417285010aca 0x235c23680bc8327) (w 0x16bc46c85a7158a 0x386c02882cc8377 0x1b245b38c7105f2 0xe7a0e1c00512c6)) (q (w 0x153c19381e7087a 0x6ec46c88530ade 0xda41b5836e83eb 0x43c17a88df06be) (w 0x1a1c364810d179a 0x3e428d87310dc6 0x23443df87c50986 0x171c436844b085e))))) (q (q (q (q (w 0x7d413f8f350d8a 0x2364125856f1136 0x234c41581d90376 0x326c468410d917e) (w 0xed41468d6c8377 0x4340ae81bb065a 0xed41468dfc821b 0x388c0ae81bb865a)) (q (w 0x386459d8e3a83eb 0x101a104cd971d3e 0x246210ec0eb060a 0x92c1208c550b3a) (w 0x9bc555891884df 0x962137c2410496 0x29b405e864b0afe 0x12ac1f684c90196))) (q (q (w 0x92c19680170546 0x9ce093817e8197 0xa1e12c81fd1c32 0x7f454f84450b15) (w 0x31542d28e1904e6 0x1d64203828705c2 0xcb40fa810d0346 0x36b41ab827b0496)) (q (w 0x9bc06580bd08da 0xdd46c040cb802e 0x344c6d680cb1e1a 0x1492065c26f017a) (w 0x33c423c426f86c6 0x2b9c2bf8c55034e 0x11e2143c58904de 0x15fc14384c904b2)))) (q (q (q (w 0x1674281826f15ce 0xa1e2c48c55034e 0x17a146c24108f1 0x17e36c87250742) (w 0x3864203892708e5 0x514058805f1236 0x192c1ab8391028e 0x33c4688857f0c9a)) (q (w 0xc24194828d017a 0xff420184050816 0x1674281828709aa 0x12dc62a826f034e) (w 0x68c0d285890546 0x17e06581f5021a 0x3864004897108e5 0x11e2058c91b004e))) (q (q (w 0x7d408680b11a22 0x3154315859d00da 0x16ac3898808828b 0xa2c05e82a10012) (w 0x13542bf849704b2 0x16740a28a4b0b8e 0xc240138c5500da 0x18ac0f781e903ee)) (q (w 0x9b44874145939a 0x43c66483f105ae 0x13b4275844b0222 0x146c07c8bcd074a) (w 0x23b43e788ab0a2e 0x51e002884511fe 0x30944438d111d69 0x51c6ee889d11ca)))))) (q (q (q (q (q (w 0x17c01381f5021a 0x21f20a3c3090196 0x16740a3886f1bba 0x51436c86810e4a) (w 0x17c0fa810d0c56 0x3c320a2cc55096e 0x1674058891901ce 0x13542c783fd0236)) (q (w 0x31542f482c90c7a 0x298450b80b081cf 0x15ac2b781f303da 0x1c9c4fa80e70c62) (w 0x12dc2778ddd0e4a 0x2c608681f5028a 0x39e2b7827f04d1 0x16ac2d380bd11ce))) (q (q (w 0x3154058859d11ca 0x31542ce40b1828a 0x2f4073890e8237 0x39e48485ab0b4e) (w 0x17c0a280b10236 0x46df83008163 0xca469281c501ca 0x18c416481d481cb)) (q (w 0x18dc18281ed037e 0x39419482c1020a 0x246208dc0b10002 0x7b40f381bf04d2) (w 0x394194811b0602 0x3cd453040b18162 0x2c4194863503e6 0x169c236890881cb)))) (q (q (q (w 0x46e48785a9017a 0x2cec1d28a810f6d 0x5166ee87310dc6 0x16d40a2846d1145) (w 0x16a44fa80bd0c7a 0x13bc6ee87270b4e 0x169c23688e4828f 0x51c68181a7817a)) (q (w 0x3a40d741478236 0x2f6c26187b906be 0x69a0d7c02709de 0x46c0a381af0b52) (w 0x2294757888e828f 0x46c0a3870311ce 0x51e2778a768237 0x46c0d3c2c702e5))) (q (q (w 0x46e57a82c90bd2 0x6be57a82c9034d 0x2f42c08d1101cd 0x243c2d285a90852) (w 0x39e0d181a5035e 0x2f42d385cf1211 0x5ca0d7c90f0b52 0xb2407381af1b8e)) (q (w 0xa6457840e795ea 0x394073811a835f 0x7d4065805f0162 0x63c32f40e7821a) (w 0xc2c3b082f508e2 0x3a7a0c7c36901f2 0x278c2e4818f035e 0x89c39887250d92))))) (q (q (q (q (w 0x51c6ee8be90a52 0x2bd42f481d90986 0x2f20a3c339004e 0x169c2d487c70b9e) (w 0x51e0a3818f8f92 0x112c6e38bcf0ab1 0x17a4277814702e6 0x46c0138af50592)) (q (w 0x32c02f80b101ca 0x39e08680e703ea 0x344410882e11b9d 0x239c2d480bd0346) (w 0x39408d80e7034e 0x17c0588af50592 0x17e08681f50196 0x1427684eb16d5))) (q (q (w 0x32e14c83a88163 0xa3c28f84451e19 0x2c2072c5491a1a 0x188c08783ef05b6) (w 0x16b42fa85170a36 0x39e30c88ff11da 0x2422086c1710ee9 0x46e12085ab0322)) (q (w 0x1b644e68e1b004d 0x51e1268247074a 0x51c49689b118e1 0x4b40bc41718206) (w 0x69e1ab8877006e 0x23620d7c59100e5 0x235c2d380af04f2 0x81c11b825483ab)))) (q (q (q (w 0xdf428f415182a2 0xffa0ecc4d706f2 0x172a0f4c5e9005e 0x2f45d8859704f2) (w 0x231a0f9c5ab0b4e 0x10e430d41f583f6 0x169c0f980bd1762 0x17c28f81f50b56)) (q (w 0x7ce25b897f069a 0x7ee30d84450a15 0x89e0d181a91d3e 0x81c30d84450ab5) (w 0x2fdc0f6800284db 0x45409f426f8652 0x9fe6388b6700fe 0xe9476f8c7b0179))) (q (q (w 0xdf4105847a850f 0x33744d28156851b 0x586487880b02c2 0xb54148c4230d3d) (w 0x20e40b082b58272 0x1a4c4fa868b19ba 0x1fa44878b1503ba 0x55c48d86d90fa6)) (q (w 0x584112839d1016 0x55c48d86d90fa6 0x14120abc80b073a 0x105c02a82290cc2) (w 0x4e432180c10042 0x27d40aa8bb709ca 0x1b6c48d89b90d16 0x8600284f90db2))))))))) (q (q (q (q (q (q (q (q (w 0x2edc27280c1174d 0x1de415a405589f2 0x15438d89b90d1e 0x106437f405589f2) (w 0x4e409b84e5016a 0x1e0c3bc868f1372 0x15627c80550c86 0x4e416a82910c85)) (q (w 0x554349868b13ea 0x98c044808700aa 0x7741308a91017a 0x1fc0108b150fa6) (w 0x243c66e84f902ae 0x1fa4405839d1072 0x20c1f9402191b2 0x25343104055800a))) (q (q (w 0xdf406683548107 0x340bc8c330606 0x397a043c2bd0256 0x3b7c45240899236) (w 0x346c01040b58082 0x5bc6dc40219016 0x377416980b08183 0x24c439286210a2e)) (q (w 0x254c34a891b07d2 0x40c5b38b39164a 0x23cc452864502de 0x2c2066c90d10ee) (w 0x145c6ee82d307de 0x24c439286210c46 0x2c945a086951236 0x14331412b82aa)))) (q (q (q (w 0x4e600286e8826f 0x1bba0abc005078d 0x144ff4161800a 0x77600286f082df) (w 0x1962112c0050ca9 0x1416c4229800a 0xa460028c4a84c7 0x308a15ac0050789)) (q (w 0x1426c42cd800a 0xb560028b9e859f 0x17216cc0050ce1 0x14094405d800a) (w 0xb86002835c8253 0xb0a176c0050909 0x1402942c3800a 0xce002803280a7))) (q (q (w 0x17ca0b5c00502d5 0x1430842fd800a 0x7b41f08ed8800b 0x1b8c1d083090c62) (w 0x25bc45285170e62 0xd5c1c083f706ee 0x10740ba41ed8546 0x126419884e10b12)) (q (w 0x10c41518c9f093e 0x11e4292430183da 0x14241ea8309016a 0x145c39886e30602) (w 0x243c0f6843109d2 0x11a45e38bf0816b 0x7b61a584a7079e 0xb2431e858f08ad))))) (q (q (q (q (w 0x11e44a381ed0bd2 0x26e427786391232 0x377439389f50e4a 0x9fc40541ed816a) (w 0x377439889631192 0x7b40308877016a 0x3e007850c80c3 0x112201dc1d30075)) (q (w 0x112018c0390062 0x5c00540398e8a 0x2d630282648017 0x155a0e9c1a90519) (w 0x30c46041ed8af6 0x239c4b782b48187 0x14d446488d91072 0xc242ed890c84cb))) (q (q (w 0x243c33983d31bce 0x1c8c1c0837d042a 0x4b40d3808702f2 0x5c45282f104ca) (w 0x3bc45b34087806e 0x3b04476412d8206 0x8561898004834f 0x17b4154822502dd)) (q (w 0x364358426585ea 0x3661a683070646 0xa36136805f108e 0x1a544ee86bd0269) (w 0x33c0b38c670146 0xc0c3e7881101d6 0x22ac00680110566 0x233c24d88df002e)))) (q (q (q (w 0x25c51982e2801b 0xa34008c2130ae2 0x25c0008ca8812f 0x1d44136828d001a) (w 0x84e1948846812f 0x25e13680970646 0xa3600b8f3f1155 0x22541d382991d01)) (q (w 0x2a7403f82708553 0x3c07f8357022a 0x2f4108834f1786 0x225415f80170552) (w 0x456c40ff8612 0xc2407f83eb01d6 0x22ac15f833906b2 0x1d0408a8255002e))) (q (q (w 0x68c1be822d0476 0xd5c00b82bf0352 0xbac017828a845b 0xf8418181c5108e) (w 0xb9410941c5857e 0x714740421381fe 0xce405e822d0426 0xeac0338302838b)) (q (w 0x109c4234067857e 0x19c07f83230652 0x1fba0e2c339038a 0x151c0ec80f51406) (w 0xce407f83290f9e 0x23b401b88cf11be 0x1594527839a81ff 0xbc7908b9503b2)))))) (q (q (q (q (q (w 0xc0c03381bf0422 0x71407f83e10756 0xbe40882bf002e 0xbe017828d1021) (w 0x237c52681190efd 0x5f41d240ff8fde 0x211c371832b1156 0x15741848d3f0e22)) (q (w 0x12843e788df1c62 0x23b453f84b70b3a 0x6241eb8b1b04c2 0x182c423417d87be) (w 0x6240be877b02e6 0x2d420beca7f07be 0x20440d3854701d6 0x112403f8863157a))) (q (q (w 0x237c4e1857d08de 0x152c2a8832700e2 0x29fc58d88ed02fa 0x14d44878a2b0682) (w 0xd94110864282fb 0x12cc00f8032834f 0x19ac5a28111016e 0x3cc38986c70d0a)) (q (w 0x2dc00d8128803f 0xbb2019c0510222 0x146c1f8801b09da 0x269c088810f0a2e) (w 0x2d0402886c70d0a 0x3cc0b4886105ea 0x6c0928004816f 0x5544c585170a36)))) (q (q (q (w 0x1a1433589a70222 0x2cb2094c0f302d2 0xabc09284ed0ba2 0x19ec35c822502ae) (w 0x2e424a80e30cf2 0x44408783f5003a 0xb8205cc2d302d2 0x8c27683ef04ca)) (q (w 0x262c28b851b024a 0x1a1c48d873102aa 0xbdc16980b90d02 0x1dc43638a750c46) (w 0x5a407980b70252 0x91c05e40b989a2 0x249c0ac83a5014e 0x1a04342891b0dc2))) (q (q (w 0x3ce00b88a502d2 0x7942f7801b0009 0x20e447988c90e16 0x13440b480f30222) (w 0x24200dc80b024a 0x354053801b08f2 0x271200dc80b024e 0x88c0ef84ed09d6)) (q (w 0x1b6439283a50a2e 0xfac1f8891b05ae 0x43c00d8b2502aa 0x202c0b480f30222) (w 0x6e00b88a509a2 0xcca053cadb0641 0xed456d85cd03ee 0xa0442540f38506))))) (q (q (q (q (w 0x70411780a6838b 0x29e1408095039a 0x118456d8ec901e5 0x29c1a185a71016) (w 0x37f400b8281038a 0x29e0b4815d1c46 0x1c042cb803d19bd 0x202c1a18293107e)) (q (w 0x16ac2d48e231bfa 0xf60b480a7017a 0x29e2748651104d 0xa920b4c233046e) (w 0xe0466f81ef03ce 0x209c27480a71536 0x200c40084f10fa2 0x8cc1a941c182d2))) (q (q (w 0xd464a41c58456 0xc240d882f2806b 0xd5c0fe83af04b2 0x1b1c3688aa10692) (w 0x2ee444a41cd854e 0x2b0a0efc4e909de 0xe5432689c906fe 0x72c6978017131e)) (q (w 0x308419487e483cf 0x9bc602413d827a 0xba416e828a8427 0xa9c2778a868443) (w 0xe2c3db87cf024e 0x360a111c35706ea 0x1e7c765422d86ea 0x8de12680bc845f)))) (q (q (q (w 0x15e211dc0951515 0x7be12e825f03de 0x2a405681f1008d 0x69414b8400808f) (w 0xfa401280c48153 0x40c2a18cbf0a36 0x2d144a9829d00a2 0xa9c38986c7134e)) (q (w 0x12cc1f4851a815b 0x14e27e82d900a6 0x2734638802305f1 0x62a011c1031236) (w 0x740f1816b0a76 0x66c16f862307e2 0x1b2439287690222 0x2c7438889e30d0e))) (q (q (w 0x31618980f900de 0x40e317860b05cd 0x226c46f8b7911a1 0x3d407f418b8fc2) (w 0x3fe40887cf119e 0x385c24784c3189d 0x66e4bf8a7b1c6e 0x1141918bd70c65)) (q (w 0xba43bd41e3804e 0x12dc2d487031886 0x16ac0fa41f192fe 0x7820f8c0bd03e2) (w 0x2f212ac15d0762 0x11543c385a90476 0x14742c2423b8f82 0x11bc26f85d30812))))))) (q (q (q (q (q (q (w 0x29644dc87bd0f7e 0x9663e085190e4a 0x68c30484e90766 0x17a44bf82a30476) (w 0x5744e381e084bb 0x13c461e87aa84bf 0x18243e087bf04b2 0x25fc151823b0346)) (q (w 0x151c12e825f0bd2 0xcfc4bf425d8f82 0x151c12e8703096e 0x25c43d6425d8f82) (w 0x1ef4262875d12c6 0x1c0c2d485c284bf 0x101c3be833f022a 0x11bc12f8bdb0f5a))) (q (q (w 0x1ef44bf84b70f7e 0x782132c7b50f82 0x25fc12f815d0376 0x4645ee41bb8f7e) (w 0x1eb420383810efa 0x2f6c02081e104ca 0x84c3da87c10376 0x1efc23784b712fe)) (q (w 0x25c430a41bb8f7a 0x97e262875d12c6 0xcfc38185a90c7d 0x97c5ed838108f6) (w 0x13c428985110f56 0x1ef43e087bf0376 0x12dc4bf82130f6a 0xa8c304825d189e)))) (q (q (q (w 0x1f042a3897f0bd2 0xe942dd85188377 0xcfc37187250e06 0x1eb475c871b1372) (w 0x18cc18487c10a8e 0x1efc25b897f0376 0x1df2109c7b903c2 0x49c00b818d080e)) (q (w 0x1efc3e0897f0426 0x79c627425d8f5a 0x8442b48cef065e 0x16a42d380bd03ea) (w 0xcfc5ed87030082 0x18bc3e0854704ba 0x25fc0dd8af50c66 0x1ef43df846f096e))) (q (q (w 0x3ce45878c4e83cf 0x13a40f3425f95ea 0x1f042a381bb04be 0x13320f3c4b712fe) (w 0x2bd40f0853d1cee 0xeb2132c25f0ace 0x1072138c3230576 0x9c40ba8a69036a)) (q (w 0x5d62b384770c9a 0x11e417d8d2f0c99 0xfac19f80a506ae 0x84c0938469095a) (w 0x13a418487bd0f5a 0x99457a81750f6e 0x79c2b38de70f7e 0x18cc3e0854704be))))) (q (q (q (q (w 0x1ee425b897f0376 0xa8405241b5802e 0x97409384691682 0x13a418487ad080e) (w 0x2bd412f81750f6e 0x6ec0f382650c66 0x12dc4bf87c10a8e 0x2960da87b50f7e)) (q (w 0x3aec38c80eb1699 0x6d60938eb906be 0x1e1a03ac0751b1d 0x98404e844b00ee) (w 0x1b8c39283a50ab2 0x138c03f871b1372 0x313c67481150bc2 0x2bd40fc83090646))) (q (q (w 0x1f043de862f0c66 0x1ee40f087ad0f7e 0x1de0008075002e 0x313c21a8a6519d1) (w 0xca43a58002813b 0x27409e8ed117ee 0x1eac5eb829b0796 0x1d403b85e91382)) (q (w 0x7843dc81b517b6 0x25fc25b80170002 0x2943e084ef0c72 0x1eb43df87bd08de) (w 0x29a40e98c4e80ef 0x25fc25b863315ea 0x196c2e58702813b 0x313c225823b038a)))) (q (q (q (w 0x2745e885e904b2 0x1eac75d8bdb022a 0x1ef4237877d0232 0x101c05287c109de) (w 0x6d63d687bf00ee 0x353c1ab830914bd 0x25fc53d856f00b6 0x189c26741bb8346)) (q (w 0x16942d48c1b017a 0x17a43dc81bb0e06 0xa6c25284a9079e 0x4643d5809d17a2) (w 0x2f6c31c877d022a 0x29427784071d76 0x1eb43df87bd08de 0x6d40d180770f82))) (q (q (w 0x92c6d68918813b 0x6d404e83f906ea 0x1df45ed81190f56 0x13bc31c897f1d76) (w 0x1ef423780a50f82 0x1dc20387ad0f7e 0x2760c681e080ef 0x1de3e0897f00ee)) (q (w 0x2f20daca691b95 0x1c0c0ddc5a902a2 0x7cc3dc851f156e 0x13bc25b8017069a) (w 0x17c05287c10f7e 0xb520e9c97f00ee 0x27d413181a70b66 0x392434984130d9a)))))) (q (q (q (q (q (w 0x101c0938971160e 0x12fc25c87c30f5a 0x74c3da84ef0f7a 0x2943df87c10f1e) (w 0xa640f941a780ee 0x32943be41d38122 0x107413e84690c66 0x10842d585d483cf)) (q (w 0x25fc2b182c703ea 0x18cc164818f03e7 0x147c3de815b065e 0x1eb40e9840703ce) (w 0x1f0427781a717b6 0x12dc3df80a50c72 0x63e03b897f00be 0x16ac381819103e9))) (q (q (w 0x1b7c0c8c0bd0b52 0x101c0f3851f031e 0x17c27784b70f5a 0x69c5ed81d312fe) (w 0x1f0405287bf00ee 0x1de3e0897f0402 0x2eba04ec09d0f81 0x2960228c030072)) (q (w 0x3824140832b0975 0x37f43248ad3045e 0xa8c0ba418f8bce 0x20a403981758876) (w 0x9c022826f069a 0xe840858154834f 0xdb42ba86db0d26 0x1ffc00081d917ba)))) (q (q (q (w 0x45400b889901e2 0x9bc1a6882919d2 0x151c0228027057e 0x22fc25b897f034e) (w 0x1682085c0770986 0x1924704417582ea 0x405241a795a6 0xb8c2c240a5804e)) (q (w 0x361454e803f088a 0x80c390834f025e 0x1144148ce9004e 0x28c40cd8798807f) (w 0x16a42d584330e06 0x2f741b6803f017a 0x1d467481150072 0x43ff80a50a8e))) (q (q (w 0x5c13788291132 0xf4013804503c6 0x1dc4bf84b70986 0x31c60c8188807f) (w 0x7d417185a70e06 0x30dc77d84bb0396 0x25fc25b832308b6 0x141a063c8c100ee)) (q (w 0x1c7418c8c25021a 0x77409c83150cca 0x3aec48d84150db2 0x43607a8249124e) (w 0xd6c36c821b04e5 0x388c493810d1236 0x3d4470882f113a 0x1d5c2fc410d9006))))) (q (q (q (q (w 0x249c34c86930612 0xa9c40181271182 0x5740c7412f90de 0x12dc0868017025e) (w 0x11bc25e84c712fe 0x1dc40180f511a2 0x3252097c03f1182 0x2f40fa89b71aa6)) (q (w 0xcfc47385a90b4e 0x12dc4bf826f177e 0x392c526877c8273 0x4e403a8ce9022a) (w 0x31c0008e231c12 0x25fc25b801704de 0x200c07a88d108de 0x4bc44388c100ee))) (q (q (w 0x342c42a40c7807e 0x13da09ccd3b0faa 0x2f43818d830b82 0x14d42d585a705c6) (w 0x5bc3728103037a 0x1df4096801909ea 0x6d41bc81151c96 0x4e447684370fc6)) (q (w 0x131c470897f096e 0x3d4468846f097a 0x221c46080771006 0xfc063886f025e) (w 0xdf41b981ec8033 0x200c105847b06ae 0x2f4044827e825b 0x230447385a90113)))) (q (q (q (w 0x10fc60e8f0e8273 0x4e453d81730472 0x3d44bf84b70616 0x21bc46080771006) (w 0x221c063812d1c12 0x4e600c803f025e 0x92c17180d71231 0x4e444e804107f2)) (q (w 0x25fc00c812d1c12 0x31c01f812f110e 0x179c16881a68033 0x221c00c815d1c46) (w 0x25fc25b803f025e 0x18cc16e8cb08033 0x230429e827d021a 0xe3c1848628807f))) (q (q (w 0x2d5411840c78876 0x11c406388ed184a 0x5c44e810d062a 0x147c10c88e105e2) (w 0x1a4c366805f007e 0x3d4493891b0db2 0x200c44388d11182 0x31c33488ec821b)) (q (w 0x249c48d86d9024e 0x221c46888c101ea 0x9d40a880ae818f 0x43443780c70322) (w 0x221c01f851f1006 0x234446084c7097a 0x17c25b80770216 0x179a063c01912fe)))))))) (q (q (q (q (q (q (w 0x147c0638e230c92 0x17c25b8887007e 0x12f426388d112fe 0x1dc00c810b1182) (w 0x18cc68581f0807f 0x12dc4bf803f04fa 0x119c34940c78032 0x45452688511602)) (q (w 0x5c15f850d001e 0x43647688d11182 0x169c05e815103e9 0x4be00c897f0b52) (w 0x56c197865303e5 0x5d4105810d1182 0x42c401803f096e 0x147c097870300ee))) (q (q (w 0x644bf805f018e 0x4541848f4e8273 0xdcc5728cad069e 0x21bc09787030272) (w 0x31c28f820b021a 0x42c40188c100ee 0x6402f803f02ea 0x147a01fc4b712fe)) (q (w 0x388c2f3853d0c92 0x25fc00c805f007e 0x1c3c3194019896e 0x27c6f8403f94d2) (w 0xe040bc40778422 0x24d204fc0450072 0x3132063c8cf1af6 0x2fb467383570bd2)))) (q (q (q (w 0xdc04f87df09e2 0x232402288bf018e 0x5c44c831d0b72 0x175a04fc8cd1182) (w 0x1fb44d08b8d0542 0x1ec08a84e90c06 0x2c043ab870b1d4a 0x1c4438480f512c6)) (q (w 0x23ac46e82ab101e 0x31e00c809f002e 0xb0a085c46f0bf5 0x43637189630d0e) (w 0x71c59287310246 0x4bc2258c0a825f 0x234c400888511b2 0xc742dc810b1056))) (q (q (w 0x21fa0adc00b0273 0x5be3fd80dd81ba 0x4e600b815b0272 0x3ca44f1844b0cf9) (w 0xc7400c813503ca 0x5ce1af85da82b7 0x16e40ad888511be 0x3720bac019063a)) (q (w 0x4e40ba87fb0016 0x337a06ec0170032 0x164c5dc81c11c9a 0xbf42748c3b09d2) (w 0x1abc3e887f10a6a 0x2c5a09cc80108de 0xb8c4ce85930872 0x4e600b87fb0272))))) (q (q (q (q (w 0x202c09c81731021 0x383c3fd80ed063a 0x31c06e80f5002e 0x162a06ec019013e) (w 0x11840388c8d188a 0x2c5c21e843f0872 0x64038c1090b26 0x260475a4109802e)) (q (w 0x236408482e311ae 0x6418e85b90216 0xb8c4c08e9e8213 0x424478800b017a) (w 0x31c00c809f002e 0xcc580410981ba 0x1dcc4b186870342 0x200446f8ad10f0a))) (q (q (w 0xc742dc815b1056 0x29cc45541398032 0x5c08481391136 0xce40638019013e) (w 0x10e44ce410981ba 0x164c0388b1705c6 0x1d544138ce680e3 0x3b4405831d00e2)) (q (w 0x5c08480f50ff6 0x3740638019013e 0x494086871081bb 0x3d4046831d0962) (w 0x2344401889d08de 0x31c06e882f11c2 0x27e00c809f002e 0x1041508a7d016d)))) (q (q (q (w 0x249c08a88931342 0x258c3f6860316ce 0x3e43888b810e16 0x210443d82ab101e) (w 0x9c00c88dd11f6 0x112c3c540b7813e 0x31e6f1812f139a 0x236406380711109)) (q (w 0x20ac469880110da 0x16e41ce80270216 0x5d419c8138818f 0x9c00c8ae9018e) (w 0x16f443240c7880e 0x234385812709de 0xc4c53e87f710da 0x2e206ec407004e))) (q (q (w 0x49c293814b1036 0x3a9404681ad09ba 0x2b2076c46f0e16 0x269c2fe81c70836) (w 0x21b44428de30d8e 0x2b6076882b11a6 0x20043fc85370269 0x2e2056c0ad0fee)) (q (w 0x207c433889f1d4a 0x2e2076c7fb1136 0x3ca443e884511fe 0xcc63841099d4a) (w 0x258c34384ff16ce 0x2b442f5877319ce 0x424415886d11be 0x20043aa87528067)))))) (q (q (w 0x3b402080330fee 0x31c06e80ad0672 0x27c0138019080e 0xb0c0034033816e) (w 0x221c36c868112c6 0x49c09284890e22 0x101c18980c30822 0x21bc237808d0ea6)) (w 0x2384468880311d6 0x9c00c8033105e 0x33813e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16711606407),(1,1121499123901980838),(2,25577393817150391245278141298661327990851740188678),(3,102812659482688),(4,14564114486),(5,15503646784),(6,5111622837369491349282458038141043),(7,842273747042017394),(8,100617059131507),(9,68312167945452498931728498),(10,98967590600851),(11,1581239),(12,89),(13,4868231427504917901842192254836758),(15,1003653327783565184292127319654322263709417497),(16,76171181915135918333239328),(17,124824800856404757194203143),(19,1491030),(20,136904701288562),(22,69517846773262505013010464),(23,1135009922716500082),(24,114362766647431),(25,136347159625753),(26,1040432131384664214),(27,12550856839),(28,86322065752150),(29,4665444488107986224187216522969223),(30,6509830169),(31,1121515067021893786),(32,16980123835),(33,299616249518986732075724759071),(34,1523798),(35,62871522038245865408266374),(38,864786797174456351),(39,2547993),(41,67797768039999964398932169738355474454),(42,389299645075102643614248539636182877913105),(44,75264672261101301018329269),(45,544755279586764162646475440272),(46,14351832620417824284678),(47,16711491698),(48,5050914259049611347184027532197920),(49,1032479775902164654429017956383),(50,103916131229862),(51,846779546632380530),(52,134702188298408),(53,1072108970650359255324858507286),(54,1121530462801936498),(55,12618117929805699014681),(56,42041723902837941365438107221840298016),(57,1139547609687761010),(58,9298280512273448853638),(59,1121515067021893807),(61,86447346552299937019469846),(64,9298194876801996939296),(65,1400686012351053880),(67,4868350289698584998352408858525728),(68,463015871227637802397853810719),(69,1067480117562171565),(71,10552618576334530732097),(72,124257364795506),(73,1035930730847658123),(75,9298280541960262770812),(77,338961118208069118379056693912029861502998),(78,16710377496),(80,8458391237142673787398800298926106),(81,10552672619530864484384),(82,139104932438102),(83,129754989305886),(84,4868253728561800012928187154661510),(85,16106971160),(87,1035927981665935533),(88,2515308503280075556285756197109812),(90,1040430481982980264),(92,164713282907300581937537245383196120678425),(93,132506721984657),(94,1425454),(95,1040432681274704047),(96,37782510941170765541007391),(98,164713282907300591005624658191025212489753),(101,9298276032862875959410),(102,2765619107595204950145381918234197714673066010),(105,240186967199498103152007438358),(106,1080966172666748955),(107,1135039062660833455),(108,136901480063090),(111,1121502421430018193),(112,1139547611097038878),(114,124257364729970),(115,34349213789589285292483401352783769635786288472086),(116,37783101264017565484982304),(120,704545),(121,74962293083605374416052384),(125,869295894494945425),(127,1134992876326772768),(129,9298280537014675087475),(131,1491095),(133,344385862230143264171385650368692571340822),(137,12886179904),(139,124256626532522),(141,76171514199737919440044079),(142,1121528813870055600),(148,71281879755114352782148243267682295833),(149,1349350269887736214376938461898709597021224982),(150,6899902037667211010144),(151,9135466939254122107373613117001444179679960571926),(152,475423986523446134224198033430),(154,12618090910408166268950),(155,1841990940500246534),(157,6899911046515599401106),(158,9187518980838674210931),(159,102816082509966),(160,16108011610),(161,62871116281940435107168392),(162,3772978834236021518457662347804704),(163,450629821410730217863016341519),(164,13023964301730452537376),(166,842272646657925267),(167,9187564043223227007144),(168,1121523312553730162),(169,1121528813869965393),(171,1805998431794724936),(175,12618009843414642122777),(176,1824012830304206920),(177,132506722214105),(178,127006881923186),(180,97318389653534),(181,14315123814493904920648),(182,4362346520),(183,569510453373242108424310956054),(184,450636470834783999648929677343),(187,16107552792),(188,6936818045460960985222),(189,1121528812326428718),(190,623997043955435292150098427991),(191,18136064199188913963876374),(195,869298092914122776),(196,14228750536),(197,9298023790046016634928),(198,136902150463521),(201,9187564028380424085618),(202,94018043199622),(203,806240551976616082),(204,1022419930287661190),(206,16106971226),(207,1135039057291722886),(208,157236202831886),(213,76166791184672377660489753),(215,1139547607271841906),(217,6863017558368448749683),(219,1121523863114916015),(220,1085473625619013777),(221,1121523312419029105),(225,71946777681972486200700469567958466566),(226,102816216883354),(227,12986944724889504055321),(230,1059735010793124028277760385050),(232,819750800968704134),(234,1035927981598810202),(235,8486322025807343861928),(236,6899906534668695027826),(237,2515266397298923009770605854867484),(238,1837523629186318408),(239,72844643635781692839125050),(240,12885172248),(242,284755528844462396549617623062),(244,842273745766621298),(245,309514329630174494103362068497),(247,833264898855452814),(252,15637487750),(253,1085466477988257960),(255,3732416480631746550397719739105311),(258,3793263718511453111298992850067481),(260,5111761500859396944651705293078560),(262,1135012671898730652),(263,842273747243294867),(266,209531928449054416897175884165599798392596960473333766),(267,837765199746654346),(270,12349390871),(271,15436464152),(272,115461137539186),(273,32071459162475932184355256359138353176),(274,1751918947952836614),(275,1035933479156949056),(276,1769933346462318598),(278,869297544232296605),(282,9298194947179332100238),(283,11677261839),(286,2535585955985303265378411156332566),(287,1085470326144606353),(289,86742825904327641916506138),(293,136905372475561),(295,16174784685),(297,842273745968218226),(298,103366441312280),(308,1121528813937164464),(309,309521583664748077784295014425),(310,16174669997),(315,102816485367922),(318,136905640812658),(319,86445095972907320600690719),(323,8194885818021389203214046381490208),(325,134154512908402),(327,124257364730029),(328,14942272545964605792262),(332,15504007282),(335,842271545871089778),(337,139104933027954),(342,11289920813158069854226),(346,2332729673507802052770283804442656),(348,14564352115),(351,102816619585650),(352,100617327632498),(353,29233222134314316329594321042099601097795785900042),(354,1121498024323154006),(355,16174973137),(356,136905641074802),(357,9334894774494520754291),(358,15089702383366206349318),(359,7626493056676983223126425174900808),(364,15053106169082507141192),(369,15436898419),(383,12618437700773613142038),(390,9187564043225643262066),(392,129755929501869),(394,11806208973589042167833),(400,810744701695393960),(402,11806699895636045004832),(403,127558852591730),(411,124259109585010),(413,98967590600794),(414,6491138682434297600114784385359897),(416,1121528814205984976),(419,1135044009322422387),(432,13557440685),(435,6863013045421294633075),(450,1139547607875911861),(451,1035952171659935917),(457,6899902034917157068915),(459,139104932995276),(460,1139547057717354611),(465,9187564043224099520687),(468,9298276030114096889970),(488,75264524642086874934255731),(489,8523238036351483216022),(499,1135043453593067613),(501,19647258430245742634549270),(502,1139547610426032242),(508,9298280536463375671411),(511,1098993770350174322),(515,1490967),(526,1121511768487010418),(530,5313180259967962570784),(531,846779546565189746),(534,1139547611097481389),(537,19647258389713345988214801),(550,6899906541266771706006),(552,37783174879836731571675161),(556,139104395829424),(559,14228791441),(561,1085494515534741673),(569,16107061278),(573,6936818044912748806259),(575,9003029023752843591794),(577,1139544858761191538),(581,127007150415986),(582,842272097908883612),(584,5111783786803820583133962007117939),(585,569508639911113083534869594227),(589,828762948831117480),(590,7121285484550198460570),(613,8375659580162179407987),(619,6936818045460960821362),(621,1139513522344271986),(633,4464575984432851640345),(637,869298643206905946),(640,136904768463029),(650,12987070831177367224400),(655,98967590600818),(656,6936818046562150465651),(657,846779544820039794),(661,206716307021912),(662,810744151738220686),(663,1139543210903273660),(670,1121515067424546930),(676,124257364779122),(678,1085473625619161248),(686,12618090910408166268998),(687,1121523863517569138),(688,13282160193960348811304),(691,134155587002482),(696,15168037003),(697,9298280537012527595635),(699,1080992019110232232),(714,1121528812326723753),(716,869297544567799922),(721,6899870498173819601010),(732,36574175444400737622622240),(734,869297544634531894),(735,12214255649),(740,9298239979876734877750),(750,1139531664017686696),(751,837755300718526519),(753,1139547609687826589),(754,115460667252850),(755,1277985),(759,284753715345052483775252078606),(760,1072112295786884207889086873625),(763,1062196079279622494609178042390),(766,129661537319185482252738592),(767,75264155572101810371231910),(768,103370241644736888634269721),(769,138555109081181),(770,98967590600871),(774,1139543212446777532),(775,710652844971044110869247524896),(777,11677876254),(778,55010367980501777648975902),(779,1121499123699916830),(786,11806461196059701379097),(790,96720485328872199396990991),(804,106114483200033),(814,14315123789751604543522),(819,1139516820946133137),(821,3514655),(822,1121531011081502834),(833,3449113),(834,3514649),(835,3547417),(853,14462706746241732370438),(854,9335174003719268589713),(855,29319808829438023770046493),(860,3186995),(864,106115422855195),(868,3547447),(870,3416379),(879,106115422871725),(881,3547457),(883,10552375365456609140758),(893,64475265903537215234865257122017591328),(896,132506654679185),(901,284755528881373903497283764246),(911,29319845736440270149992480),(921,9335137993064527020204),(923,12654876294568583880726),(926,284753715345052498618726211606),(934,3579060201952221806617),(935,6752314569880270422040),(939,3416435),(940,16108011550),(944,12618009843415447429145),(951,102265050619931),(962,4612122915974116999197),(965,1020135437826175645975857856537),(966,1135009369000501275),(975,106114483200145),(984,80273610948632),(994,105559156531255),(1002,1139547609419415733),(1017,15532703502249109282872),(1038,837768498281513018),(1043,16912195614),(1046,80273610948698),(1055,132506990280849),(1067,1139547609687883957),(1137,1499169),(1144,12281446447),(1164,16108011694),(1165,3383583),(1166,19647258394216945615552526),(1168,124258371461259),(1171,10551947470165694996502),(1173,139104395952245),(1174,19647110820264355939139598),(1175,1072112597870639041122626953241),(1176,3449209),(1182,114362766901263),(1185,36574286124865180886564896),(1187,136904701657289),(1188,2892063),(1194,1080943081916342302),(1197,136905372827849),(1200,139102986346675),(1201,3547423),(1204,34760233285634986286137366),(1208,86441553801713007995387935),(1213,12214067223),(1221,10551974489564368805902),(1223,139104596893867),(1225,14564352155),(1227,139104396050640),(1232,1139513522008596634),(1233,80273610948694),(1235,3514721),(1239,3449143),(1246,1121528813870096557),(1249,124806650757288),(1254,3383607),(1257,2398324453952576544793),(1260,16926990787607296603275286),(1262,3449175),(1264,26599578080260235488083990),(1265,3383639),(1272,1040432131183337622),(1274,3416445),(1281,3579078226246335963158),(1293,1085473625686343855),(1294,1121523314097250473),(1306,103366643761299),(1318,16912711773),(1324,3383667),(1328,136904835449001),(1332,102816753819802),(1334,136905574031544),(1337,309519770017737215563647942678),(1338,13872496542762679066649),(1342,136352328237113),(1343,1121528813870252205),(1358,103915594293390),(1359,96218677321870),(1365,1121523315305357481),(1366,9187523502581048852648),(1368,1693481561116835896),(1373,1396207697464320022),(1378,16106864687),(1383,13872496542762007986201),(1396,136351656190009),(1397,29319845722916825407553568),(1403,6715398548333900587023),(1407,132506319282349),(1408,10551929440923711389721),(1414,1121528813869965457),(1419,596758433233301074223644999712),(1422,29319698144468883111936022),(1424,7626978365443625745080110658355225),(1426,29319698112917294823981078),(1430,29319845736440270149648410),(1435,103366643802266),(1436,26599578080272879938953242),(1438,1544765462205054998),(1440,16926990841650492131721238),(1448,26599578134303431016497166),(1459,10551929453568162258970),(1463,1950094376806318112),(1472,29319808829440772280672285),(1482,914331891708084358),(1488,13651113095330674655303),(1490,710650428004830577800832614425),(1500,139104395952309),(1505,102816284008602),(1508,571996609764109550677930729494),(1515,134702725259445),(1516,1139547061072363632),(1521,1121524415823814868),(1525,37783211944482009621430304),(1526,4464548965583463874585),(1534,6641625096034969722911),(1535,139104395927753),(1545,1139544862318362829),(1548,16175087821),(1550,2398328957001978265617),(1554,11806479192865622130720),(1556,1139547610493149365),(1560,3579060207452397232153),(1563,1121515068766740661),(1566,139102986281117),(1567,11806479223652350337056),(1569,1121528813870317752),(1571,117269494144196338226946082),(1574,139104597450940),(1575,98967590600728),(1578,1777869),(1581,1139544862318100653),(1586,138544975421470),(1587,6899906538516784431238),(1589,126457394577523),(1590,869295894964699280),(1592,10551929453568162258958),(1598,102816485294234),(1610,1040432681274695830),(1614,127008157278374),(1647,98967590600734),(1651,36574286124867380446691360),(1652,102816283992218),(1661,139103388950701),(1665,16106913839),(1670,124258371461295),(1681,132506319184045),(1700,15503081502),(1702,16106971232),(1723,1540294300922478614),(1756,37782289463144991374442527),(1759,12013723782),(1766,824254950485975175),(1770,1040432681274720431),(1774,12987070831177367224352),(1777,11437499272096421175318),(1778,8375664084311025746090),(1780,1139513522210095258),(1781,828762948898177171),(1783,75264524642109965081100456),(1786,139104932995265),(1790,1179681),(1799,12482723863),(1803,132506721845393),(1804,131956831895610),(1809,1572897),(1816,1121530463808970936),(1835,390684202673022125654865013973965024206870),(1838,9298194897145512566875),(1856,138553901154351),(1858,1080990366487117992),(1860,10469466139),(1861,12987016787981636984849),(1864,1139547611298496696),(1865,1139547607540367541),(1868,10588976090494949449784),(1871,131956831944768),(1873,37783396411922195417628697),(1874,284755528844466903997535723542),(1877,328052308252839988871399135960322678136854),(1882,1425511),(1895,75262753488934623635546208),(1897,138554572243047),(1899,11807033199941621514272),(1902,1121530462466449589),(1903,11806758476516061282336),(1916,1012665177679264893948108488729),(1919,1237131),(1921,1121528813869990061),(1926,102816082632846),(1938,842274297670353043),(1940,309521584070549423609117614102),(1942,1589819052812451862),(1959,54102640413455298880331802)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2048908 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3ca438880070be1 0x16fc18988d11aee 0x388c0b380f5002e 0x3c401e880311d6) (w 0x135a003c0190066 0x5246ee40338702 0xd6c77c810e811b 0xab433d834501c6)) (q (w 0x106c35c815703ba 0x145c0b5846b08e2 0x1c941f484b1062a 0x1b3434189dd0db2) (w 0x1a5448d874d164a 0x224c03d81270d26 0x22a442088fb05e2 0x237407a8a03002e))) (q (q (w 0x7a45f5407b901e 0x24541f3825306ae 0xdc019819909ae 0x280c3f6807b0122) (w 0x2374466880f01ea 0x1fec07a816e80f7 0x27e02280170016 0x6e40580f50035)) (q (w 0xd5c39886e30c49 0x112c22e852f038e 0x2b618e8593162e 0xc742dc80450036) (w 0x2dc05688d8816f 0xc7400c85b9008a 0x24c421e8b20816f 0x1cc439483270dc6)))) (q (q (q (w 0xc741358ddd0aaa 0x1e3472b80a28187 0x646a480f50186 0x14e479640a3808a) (w 0x22541358ddd018f 0x3aac0d540dd911a 0x37618e804501ba 0x11407a81ab1c1d)) (q (w 0x6c05180dc81c7 0x38c18e85b9008a 0x1c03d809f016e 0x94002401b8032) (w 0x1a0c09181a10966 0x2fb41f58ba513c6 0xd7c22586d90dba 0x237c46c812f184a))) (q (q (w 0x20ac4698801110a 0x16e405b80e30036 0x1ec022809f063a 0xffa002c0070032) (w 0x339c59685e908d2 0x3a8a00dc4f10232 0xcc26b88cf06ae 0x1ffc18e801b0fbe)) (q (w 0x6e00b8899117e 0x11ca051c31d0409 0x1f4205bc0a3015a 0x2fb43c2835709ae) (w 0x28c05b88271022 0x6e01b801b063a 0x44c05e8211001d 0x5c002801b11e2))))) (q (q (q (q (w 0x1600c800700f6 0xf5c4988ab1064d 0x49c49389e10d2a 0x6e401800f81ea) (w 0x2274475831d1182 0x278203dc8d1002e 0x3d409389271d32 0x2de46088e51006)) (q (w 0x1c00c888700f6 0x5c44e88eb063a 0x200a03dc00511a2 0x2304003807b0146) (w 0x5c002889d11d6 0xa645e4400591c6 0x14fc0b2890680f7 0x2ce44ec83d70362))) (q (q (w 0x237440780a3824e 0x6443d889301f2 0x145748027000e 0x38e09980b881bb) (w 0x206c44485df0ff2 0x35406640ed90ca 0x3aac40840cd9016 0x3b404680cd015a)) (q (w 0x852066c39d004e 0xbdc0af86830056 0x278c36e8bed0246 0x30941af8b67139a) (w 0x112c46f8ba50f16 0x221446c812f015a 0x20ac469880110da 0x16e40038407019a)))) (q (q (q (w 0x2ba400c802701ba 0x3a2c5ec402b800a 0x199c1c587a70ca2 0x1c9428b84e90c06) (w 0x28c48d87ed0612 0x203c46e89271406 0x21ec454889301f2 0x14e42b040a3804e)) (q (w 0x584167873f0b6e 0x145c6ee846b09da 0x277439283e90962 0x246c3a68b251262) (w 0x1fdc49381270d2a 0xc7c438886d10ca 0x1fcc43a40cd8626 0x49c00786950e9a))) (q (q (w 0x21b443287f7124e 0x24c4295400f819a 0x249c09386950256 0x90427980c481ab) (w 0x20146a486131012 0x3c06680ed01aa 0x7410a40c5804e 0x1c9408882f70a2e)) (q (w 0x278c09186870d92 0x57c59c8c310e22 0x1ec27988d6803b 0x2004442801d07ae) (w 0x3c062882b11a6 0x9c00c8407019a 0xb6c1f880b0801f 0x145c6ee852b159e)))))) (q (q (q (q (q (w 0x1c943b4810f0222 0x2c7438889e30d0e 0x28a00ec0f902be 0x140038019001e) (w 0x91405e400f8056 0x1b1c76b8edf05ee 0x21ec40781290dc2 0x2ba446e88fb1082)) (q (w 0x377406388748057 0x2b443e80c304d6 0x16e4013886d10ee 0x269c6ee80e68147) (w 0x1b7437089310d06 0x23bc41a80b88163 0x2f430985ab1406 0x2b413f84728173))) (q (q (w 0x3b7c36c80b11236 0x741eb807b0172 0x1792058c339004e 0x1dcc3b08a7508d2) (w 0x7c150892f0e22 0x236405688df0f0a 0x28c058882b1002 0x64203802b0b72)) (q (w 0x3c19c8027000e 0x2f200fc00515d2 0x248414f402b81ca 0x15241f184410196) (w 0x219a051c29900f6 0x2cf40af40ad8b7a 0x15241d483d70542 0xc4c07c829900f6)))) (q (q (q (w 0x9412681c28163 0x9fc638815f017a 0x1cc4392896313c6 0x10448a880f1bba) (w 0x9c43d88a901f2 0x2cdc57b40c38672 0x5641ba81b9022a 0x280c4b187d71602)) (q (w 0x172420387f70e62 0x219c05680411bba 0x1401380070032 0x1fea056c01f001e) (w 0x207c44f811301c6 0x66463640c58626 0x379428f85a304f6 0x1b7c2cc8099012a))) (q (q (w 0x8440628041046a 0x6405c809301ca 0xc4c01380f90672 0xc4c00e83d700f6) (w 0x6406180ad01f2 0x3c0028027000e 0x8b40c1401d803e 0x8d42a68283012a)) (q (w 0x169c05e88d90127 0x6405888d70b56 0x21b446e8027000e 0x7444d8041000a) (w 0x2da007c00f003e 0x9c46888870036 0xaa00dc86f0626 0x76013829902e2))))) (q (q (q (q (w 0x7447285ab0111 0x7643780271006 0x169c05e809311cd 0x10405188e50b56) (w 0x23ac437801d113a 0xc4c07c801b0032 0x6400788eb10de 0x3e0028027000e)) (q (w 0x1184079401b807a 0x16ac2d380bd11ce 0xbd41508336803b 0x1c4403c86c90312) (w 0x111c21e806f008e 0x1ec1eb83e307be 0x37f400e88e50532 0x3e40ae8e230bce))) (q (q (w 0x16fc00d88eb0626 0x1c0028027001e 0xdc0bc40058032 0x249c08a87b70702) (w 0x2ba4388896302aa 0x1ef43e6810b026a 0x1400c8a030f56 0x16dc4cb87c8800f)) (q (w 0x11ac27682cf0aaa 0xfa422584b10a2e 0x2c9449889dd0e4a 0x49c34a891b13c2) (w 0xca007c639124e 0x17a4041401b806e 0xd4c150848305ea 0x29f409581151342)))) (q (q (q (w 0x1edc1c0801b0f6a 0x1f343e18007001e 0x280c3d587b90f7a 0x1e00280190f7e) (w 0xd5c184806715d1 0x89414886fb050e 0x49409080250f6e 0x5540ac89270966)) (q (w 0x258c4f189f5187e 0x1cc439287270dc6 0x1f3c2778ddd0e16 0x1ebc3e18019000e) (w 0x1efc3dc87bd0f9a 0x1ccc0bb4007800a 0x30f42ee84cb0366 0x1abc59687ab09d2))) (q (q (w 0x11bc00c87b7024e 0x31aa00dc0050f7a 0xaf41e98b950276 0xc0c00d8399006e) (w 0x1eb40758309043a 0x24aa00dc407000a 0xb1c3d589430a12 0x1edc58b86af0896)) (q (w 0x16e43e480710b26 0x1f3400c846f0036 0x6e00287b90f7a 0x7fc0df8c470179) (w 0x197410c835b0e9e 0xafc3db87af0f86 0x73c0e4821e803b 0x74112804b0f62))))))) (q (q (q (q (q (q (w 0xc5c10e83030582 0x1f343d783090636 0x40407e840701d6 0x7600287bd0f5a) (w 0x14bc398835716dd 0x2c5c225845d0a36 0x742dc87c90b26 0x1ee43e680190036)) (q (w 0x2e842ae401b800a 0x13bc23785eb056a 0x37743928a5913c6 0x24401b8198803f) (w 0x1e143db87ab04a6 0x1f3c00f801d011a 0x1c07584070036 0x1ebc00c87c102da))) (q (q (w 0x1eb43dc87cd0f7a 0x1a4a003c0050f7e 0x49c00780430142 0x1efc3d6840712e2) (w 0x1ed43e687bd0032 0x1043db87c1002e 0x61a007c005000e 0x5742f38dfd0716)) (q (w 0x3e0028007001e 0x88c0ae81871bf9 0x1f3c3e687af003e 0x1f045c087ab001e) (w 0x1efc3de87ad0032 0x1400380170f6a 0x70c09f82368037 0x1fc01281150f6e)))) (q (q (q (w 0x5640aa89270966 0x1cc4392896313c6 0xe0c5fe401d9bba 0x1f0412a83b501f6) (w 0x16dc3e4401f82ba 0x1c9c05d86230a2a 0x313c03181f70ed6 0xd5c1ba83830f6e)) (q (w 0x192400f8309030e 0x6c00e815d1bfa 0x1eb42038b810f56 0x3c3e787c10f7e) (w 0x6400380170f6a 0x1600287bd0f9a 0xe418487850fbd 0x230403a8ce90606))) (q (q (w 0x9c00280190002 0x12003c8cf008a 0xc94047400f81b2 0x98403f8c5b04b6) (w 0xe841d2815906ae 0x6e4c786e312c6 0x1cc428b829911c9 0x29b42b383090036)) (q (w 0x64151807309d2 0x4c0b2401b800a 0x103420784410312 0x414c848b128e) (w 0x38c416482c68027 0x36fc6ea401f94fe 0x4141158dcc804b 0x325405f8dd501a2))))) (q (q (q (q (w 0xa8c1bf8e908057 0x2a43c94033800a 0x10cc03e8243088a 0x3bfc05e82170b1a) (w 0x15140c286e70ede 0xe342bb83030396 0x2ee44b0835700ca 0x31545368e910806)) (q (w 0x126c3ea86091852 0xd9a01bc0050002 0xe63028015020a 0xf64428a731129) (w 0x2472012c0250069 0xf7c1af857d127a 0x13540be85c5128e 0xa542508c5508be))) (q (q (w 0x4747188c4304c2 0x1405e85a90ac6 0x243c6dc8ac4806b 0x9405e85a9006a) (w 0xd600283230002 0x10e2e082510b0d 0x12cc02983db0599 0x246c30789dd0e4a)) (q (w 0x11e00280190d2a 0x112c02a81430f35 0x1bea025c8d31056 0x27d409b805d05b2) (w 0x1c9c1ec83db0dc6 0x12c0e38c310e62 0x95c0bf8123008e 0x834021811703fa)))) (q (q (q (w 0x30dc25084a305de 0x15b40fc81890902 0xc8c000804501ea 0x1404b835f1832) (w 0x62a021c8d31056 0x984142816300b6 0x9a406481030a02 0x37ac15983030086)) (q (w 0x8f446b882d0166 0x27c00080971832 0x3d401e80050646 0x441718019008a) (w 0x3411e81408087 0xd40088043033e 0xc8c01b8019007a 0x27c00280010072))) (q (q (w 0x2f2006c04501ea 0xf401a800d0102 0x11407a8019006e 0x401c8323013e) (w 0x1ccc2b9400d800a 0x6cc09e891914c2 0x460d283290996 0x35dc4688737110d)) (q (w 0x11407a8019001a 0x792006c0050022 0x46442888f02a6 0x26f46218bff0c19) (w 0x221a01acac50ac6 0xd401bc73d0022 0x6401580bd0b52 0xd602280f5000a)))))) (q (q (q (q (q (w 0xd41718cfb0925 0x4201ac1a30352 0x340c56285a90e7a 0x640158563017a) (w 0xd42b9804501ea 0x46002800d0352 0xb8c2488d230925 0x6a400280350022)) (q (w 0x2362008c00d0346 0x146c4968a7f0b76 0x1fc21f81351aee 0x1ac0f787110e62) (w 0x6a400280190396 0x1e6a01ac00b0612 0x307401b8ac5161a 0x2c01a80bd0b52))) (q (q (w 0x11407a80050032 0x10b401e40378612 0x67201cc2e31c32 0x221a021c8d71a46) (w 0x10c75a40398072 0xb8c01c873d11ae 0x1400c8011006e 0x36006804501ea)) (q (w 0x17c06c80130a3d 0x9b470c4011800a 0x24241368ed28027 0x377428b84e900e6) (w 0x353201bc0050032 0xda023c8e504da 0xde07a89271292 0xdc46b826d0339)))) (q (q (q (w 0x36428f8013008e 0x114008800500be 0x6c0608e808027 0x16ac47288d7111a) (w 0x4400980bd11e2 0x36428f804501ea 0x36006800500be 0xc2c58081250585)) (q (w 0x222437189630d0e 0x1c44432887f1036 0x4607a81350e7a 0x1a1433586d90585) (w 0x2d0436389cd0246 0x221418582a71bc6 0x20ac469889b10da 0xa4008c0f50022))) (q (q (w 0x1400c8045001a 0x1b1c55d806a8027 0xc2c28b81290e62 0x386440d888903be) (w 0x3d4432888710fe 0x5bc44e401b808a 0x2418582f4806f 0x88414586330542)) (q (w 0x26bc4ee84b108d2 0x12e002827d0032 0x11407a89270035 0xcf402782c28037) (w 0x234c43688850f8a 0x56458080511056 0x18b4432404f81ea 0x56402789270036))))) (q (q (q (q (w 0xdc02586dd0d2a 0x3400880f50026 0x19b2009c019008a 0x11fc00dc947081a) (w 0x17c28f82990916 0x984057404f800a 0x22542d58145017a 0x1464438885111a)) (q (w 0x2bc13082790411 0x46a029c01903aa 0x2f448c85ab005a 0xdc0d7805100a6) (w 0xcbc28f80f5009e 0x34008805f0026 0x360028019008a 0x2f5c6f48e310041))) (q (q (w 0x41406785a9029a 0xac401283d3017a 0x4600280010646 0x4e00a81050899) (w 0x140008011027a 0x5610781048023 0x1e00280a5000d 0x3c0a016c0350055)) (q (w 0xd653f843906c2 0xb405e85a9010e 0x4400a800701ea 0x1400080190016) (w 0x15c479289a2800f 0x231c2d580bd0422 0x319a005c001058a 0xc0c77f8105019e)))) (q (q (q (w 0x1400083230562 0xc0df849a8023 0xc19480128007 0xe00280010022) (w 0xe5c008ce5d0e15 0x16ac60c88e511ae 0xc009c0bd1232 0x1400c800b01ea)) (q (w 0xa3a001c00705c6 0xb8c001838705c6 0x3b7a001c00d000e 0x277436c82ff0c02) (w 0x2413f86951236 0x34002801900ee 0x1e001897b004e 0x36a005c0591c61))) (q (q (w 0xae426a84a3056e 0x31f401f8393032a 0x118c0a7402d800a 0x12341c080d6806f) (w 0x111c54f40459386 0x11ec01b8045143a 0x1400380378422 0xd02022c003001a)) (q (w 0x2c21e85210afe 0x14040d285ff0aa2 0x1e6a027c0050ac6 0x91c1338e170bde) (w 0x6c402689d304c2 0x37bc5568009009e 0x3400280190ac6 0x69405e8003004e)))))))) (q (q (q (q (q (q (q (w 0x17bc1858146809b 0x9c5628877114a 0x2f4026804f8b52 0x5f2026c0190006) (w 0x112c27789970b2a 0x109409881e50e16 0x158c026814f0e02 0x11405e85a9009e)) (q (w 0x25ec01380050032 0x3c3429640458006 0x1c026cd0d088a 0x4c02282e3001a) (w 0x1400c804505c6 0x1e001897b004e 0x3fc03f860f02b1 0xd5c1be8a9d149a))) (q (q (w 0x1410182cb08f6 0x11ea009c1a912f6 0x13c4de83d10456 0x68c19780050032) (w 0xb8c57f40458352 0x4c05e80451232 0x6a40d1812d065e 0xe001800d000e)) (q (w 0x44f880150a3d 0x1402f82bf01b2 0x125c5f18630800f 0x2c0408a803f14d2) (w 0x11a4258871112c6 0x1400c827d083a 0x2baa009c97b004e 0x54428f401581d2)))) (q (q (q (w 0x17c00680070026 0x242003c0050006 0x18447340458532 0x147c197801f158a) (w 0x2f42d480450026 0x17c0068019000e 0x82003c0050006 0x29341ab802f002a)) (q (w 0x136c113826d008e 0x428f81d9084e 0x1402f801901b2 0x2f0c4c980768027) (w 0x3d3a00ac277083a 0x172408a834f0616 0x9e40e282331d3e 0xcbc101803303ae))) (q (q (w 0x4c01380150a3e 0x14001805f001a 0x18b45a84013800e 0x12c43a84690dba) (w 0x1400c800f083a 0x2f42d588c701ea 0x1104083803a802b 0x109c2918049088a)) (q (w 0x82c11f895b0b16 0x5428f8597049e 0x235c07a8a030fce 0x16ac46388e51146) (w 0x1c00980bd1232 0xc02f800d0032 0x3844134003800a 0x2f42d482b51016))))) (q (q (q (q (w 0x92003c8030fe2 0x1fe2000c0010646 0x1c4436486171bc6 0x101c18587610e16) (w 0x6a400380010fee 0x1ffc23788030a6a 0x5a422c83968003 0x16a415a880b104e)) (q (w 0x200c3f88005017a 0x3600c87ff1002 0x22c0f784450621 0x337c00681cb0056) (w 0x3629a8005027a 0x378c17a81db05ed 0x1b8c36483a1074a 0x1c2c752871109de))) (q (q (w 0x1fdc203830b0ec2 0x200c2378001001a 0x20143f887fb1002 0xc00280190ffe) (w 0x1fe41af86fa8003 0x1b8c4fa8d0d044a 0x3bc07b840900ae 0x1c7c59687310e4e)) (q (w 0x20444138ddd0e16 0x2f44058d2301c2 0x202423785ab0b4e 0x1ffc40287f10ff6) (w 0x417188011006 0x600180050032 0x215c13e8c130325 0x3476e8c4c801b)))) (q (q (q (w 0x1ca2006c00504fa 0x20442038ddd0096 0x6428f80e1001e 0x1ffc002805f1006) (w 0x11cc309826d08e6 0xc00088010ff6 0x6c03640019c46 0x3a4a001c2990916)) (q (w 0x1b9c40e838b0656 0x258c02080050e7a 0x9c00c81350e22 0x1ab44aa4013802e) (w 0x200c0038cdf0c2a 0x101c01380190026 0x1e0028df5002e 0x174c26a851d128d))) (q (q (w 0x15ac31885e90c0e 0x1d5c0038aab065a 0x6423781350e12 0x101c29a8027000a) (w 0xcac1c24007802e 0x3a2c3c94013800a 0x1b9c443888f0f3e 0x1c9438889630e7a)) (q (w 0x5c013813513c6 0x1c2c2cd80a6802b 0x1c1c480151006 0x5c20380270032) (w 0x1e02080051bea 0x26c13d82750675 0x21b45628885017a 0x10400980071002)))))) (q (q (q (q (q (w 0x5c20380051bea 0x2401f8864800f 0x6e01e8886802b 0x154c05e83e30059) (w 0x14740d8824d0ad2 0x1a44b482f90c62 0x541b883510542 0x1b2408380050656)) (q (w 0x101c00c81350e22 0x127200ac017004e 0x45400d8015016a 0xfe42f7873d1602) (w 0x1c444b18005000e 0x9c2038019026a 0x1c2a00ac001002e 0x6a010c80318ca))) (q (q (w 0x1cf458080150d82 0x4d438889630042 0x5c20380270032 0x74200ac001000e) (w 0x256c64e857d0062 0x2c6218def068e 0xcac1fc80170746 0xc3c355400b800a)) (q (w 0xbe4091811f0452 0x1b1c59280231bc6 0x3a2c2fb84550e4a 0x13ec1d881810f36) (w 0x9c15384510fc2 0x5c43688d11056 0x28d42a281968047 0x6dc06b8371069e)))) (q (q (q (w 0x8c05e88850422 0xcac0058ac511b2 0x5c20385350032 0x237c400800507f2) (w 0x2e0008007002a 0xf2011c2891e05 0x2f413a86df0136 0x2c19d8023158a)) (q (w 0x5440088d110da 0x1400c800707f2 0x400b8407004e 0x1400b83ec800f) (w 0x5601480048017 0xc0024023800e 0x4011851f002e 0xe002800700be))) (q (q (w 0x1e472801111ad 0x3a2400485fd0399 0xbac526801b0c66 0x286c141838306e2) (w 0x1419580270032 0x2600b84070026 0x243c46c823d111d 0x169c06b88e71016)) (q (w 0x1c2d580bd0012 0x5c0138019080e 0xc000801305c6 0x10c39e80208013) (w 0x75c19082030072 0x1c2d580bd0506 0x1400c8df50496 0x5c20382e3004e))))) (q (q (q (q (w 0x1cf404d886c800f 0x3864742827b0eb2 0x9c0028019009a 0x246400b840705c6) (w 0x9d40574011800e 0x5c00389190022 0x1e00180010012 0x235c3d081eb1119)) (q (w 0x16ac08d880911ca 0x286c20e8293017a 0x13540c98497075e 0x4c62a84030aee) (w 0x6429e855f0656 0x26002805f002e 0x461448017015d 0x1e844b180851315))) (q (q (w 0x235c6ee883f0e62 0x46c2cb88e510ea 0x4405e86130b56 0x5c00c8df50512) (w 0x400180090a3e 0x4e003800500be 0x2464103827503ad 0x2428f8013002e)) (q (w 0xc000800500be 0x37c7674003800e 0x6342f38dfd0c92 0xc0ae8001000a) (w 0x1f3c2f187aa8003 0xad427484ef09e2 0x1ef429a87af000a 0xe00c80010f7e)))) (q (q (q (w 0x2d44042844b02f5 0x1c04203878701a6 0x1ef40028019027a 0x313a003c0010f5a) (w 0x40028007006a 0xdc39e87b6800f 0x30f4627813d080e 0x13bc27887cf0f56)) (q (w 0x16a405e82b509d2 0x11bc00180070f92 0x1ebc00280190f7e 0x1ef40f087b90f82) (w 0xe29a80010f5a 0x10240938d0d0f6d 0x1f3a003c71f165a 0x1c60c84ef072e))) (q (q (w 0x1f0400285ab017a 0x1ef43df846f0f5a 0xc3e382e30032 0x1f1c055800103c2) (w 0xa2a001c0010006 0xb24186849705f6 0xcbc21e82c70aa2 0x4627801f14fe)) (q (w 0x17c01480050ac6 0x52003c0050006 0x6ec62740138006 0x14001805f0026) (w 0x1e00080070f92 0x1f3c2d3800d0f91 0x3c3da8407003a 0xc0f087c10032))))))) (q (q (q (w 0x1ef400387c70f7e 0x1f22006c0010f5a 0x16ac2d380bd03f6 0xc02f800d189e) (w 0x400387c7000a 0x1edc02087ce8007 0x1ef4385873d09de 0x1eb40c684070f7e)) (q (w 0x43e080050032 0x1f3a003c003002e 0x1eb4203800b003a 0x5c3da87c10032) (w 0x1efc00387bd0006 0x443e4400b8002 0x16ac2d38c4f017a 0x400587c70012))) (q (w 0x14003805f0006 0x8005013a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h76 h95 h97 h103 h111 h117 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u47 := (R u111 Z2382 111)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2048908 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3971 u79 79) u109 109),(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1046 u53 53),(R u98 Z1838 98),Z2997⟩,⟨⟨Z302,Z4051,Z302,Z302⟩,Z1216,Z2117,Z3432⟩,⟨⟨Z530,Z4152,Z530,Z530⟩,(R (R Z1389 u95 95) u123 123),Z2348,Z3691⟩,⟨Z817,Z1536,(R u117 Z2736 117),Z3878⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3988,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1083 18),(R u34 Z1922 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z387,Z4072,Z387,Z387⟩,Z1235,(R u98 Z2157 98),Z3491⟩,⟨Z631,Z1421,(R u117 Z2525 117),Z3749⟩,⟨(R u82 Z903 82),(R (R Z1629 u31 31) u64 64),Z2794,Z3912⟩⟩,⟨⟨⟨Z159,Z4013,Z159,Z159⟩,Z1129,(R u111 (R u103 Z1995 103) 111),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u1 Z421 1),(R (R Z4115 u107 107) u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1277,Z2229,Z3572⟩,⟨Z710,(R Z1468 u31 31),(R Z2618 u59 59),Z3800⟩,⟨Z950,(R u34 Z1715 34),Z2898,(R (R Z3931 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4032,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1182,(R u103 Z2047 103),Z3325⟩,⟨⟨Z472,(R Z4133 u112 112),Z472,Z472⟩,(R u82 Z1322 82),(R Z2298 u47 47),Z3618⟩,⟨Z780,Z1507,Z2670,Z3847⟩,⟨(R u18 Z983 18),(R u103 Z1779 103),(R (R Z2959 u123 123) u125 125),(R Z3951 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3975 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1057,Z1852,Z3004⟩,⟨⟨Z317,Z4057,Z317,Z317⟩,Z1223,(R u34 Z2126 34),Z3445⟩,⟨⟨(R (R (R Z563 u76 76) u79 79) u107 107),Z4157,(R (R (R Z563 u76 76) u79 79) u107 107),(R (R (R Z563 u76 76) u79 79) u107 107)⟩,Z1394,Z2374,Z3718⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),Z1541,(R (R u117 Z2749 117) u119 119),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3996 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1095 18),(R u98 Z1937 98),Z3112⟩,⟨⟨Z401,Z4077,Z401,Z401⟩,Z1251,(R u98 Z2163 98),Z3498⟩,⟨Z643,Z1429,(R u34 (R u18 Z2560 18) 34),Z3760⟩,⟨(R u82 Z910 82),Z1646,(R u63 (R u55 Z2815 55) 63),Z3917⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4017,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,(R u55 Z1142 55),(R (R u103 Z2007 103) u119 119),Z3223⟩,⟨⟨(R u65 Z434 65),(R Z4120 u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1286,Z2233,Z3579⟩,⟨Z718,(R (R Z1473 u31 31) u61 61),Z2636,Z3818⟩,⟨Z960,(R u98 Z1735 98),(R Z2908 u119 119),(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4036,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1191,Z2064,Z3335⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R Z4138 u112 112),(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,(R u82 Z1329 82),Z2329,Z3633⟩,⟨Z784,Z1513,Z2681,Z3858⟩,⟨(R u82 Z998 82),(R u34 Z1800 34),Z2965,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3980 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u117 Z1064 117),Z1905,Z3013⟩,⟨⟨Z332,Z4062,Z332,Z332⟩,Z1227,(R u34 Z2134 34),Z3460⟩,⟨⟨Z590,Z4165,Z590,Z590⟩,Z1403,Z2446,Z3724⟩,⟨(R u18 (R u1 Z840 1) 18),Z1547,(R Z2776 u53 53),Z3901⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4000 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1109 82),(R u98 Z1944 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z405,(R Z4085 u112 112),Z405,Z405⟩,Z1262,(R (R Z2193 u47 47) u59 59),Z3524⟩,⟨(R (R Z670 u79 79) u109 109),(R Z1443 u76 76),(R u98 (R u82 Z2586 82) 98),Z3764⟩,⟨Z917,(R (R Z1655 u95 95) u128 128),(R u55 Z2860 55),(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4023 u107 107),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1156,Z2028,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u65 Z446 65),(R (R Z4124 u109 109) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1296 18),Z2242,Z3595⟩,⟨Z722,(R (R Z1496 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),Z3829⟩,⟨Z964,(R u98 Z1740 98),Z2922,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4042,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1200,Z2077,Z3355⟩,⟨⟨Z517,Z4142,Z517,Z517⟩,Z1341,Z2333,Z3641⟩,⟨Z789,Z1527,Z2692,Z3863⟩,⟨(R u82 Z1008 82),(R u34 Z1812 34),Z2977,(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3984,Z88,Z88⟩,Z1076,(R u34 Z1912 34),Z3071⟩,⟨⟨(R u103 Z345 103),(R Z4068 u107 107),(R u103 Z345 103),(R u103 Z345 103)⟩,Z1231,(R u98 Z2148 98),Z3465⟩,⟨Z622,Z1411,(R (R Z2459 u47 47) u64 64),Z3739⟩,⟨(R u82 (R u65 Z866 65) 82),Z1551,(R u117 Z2787 117),(R Z3907 u107 107)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4009,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1119 82),(R u111 (R u103 Z1986 103) 111),Z3177⟩,⟨⟨(R u1 Z414 1),Z4097,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1268,Z2224,Z3553⟩,⟨Z695,Z1447,(R u55 Z2600 55),Z3789⟩,⟨Z935,(R u34 (R u1 Z1666 1) 34),(R u55 Z2866 55),(R Z3925 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4027,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1177 u95 95) u119 119),(R u103 Z2040 103),Z3319⟩,⟨⟨(R u65 Z452 65),(R Z4129 u109 109),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1306 18),(R (R (R Z2274 u76 76) u107 107) u112 112),Z3614⟩,⟨(R (R Z749 u31 31) u47 47),Z1501,Z2655,Z3837⟩,⟨Z970,Z1754,(R (R Z2938 u59 59) u61 61),Z3945⟩⟩,⟨⟨⟨Z288,Z4047,Z288,Z288⟩,Z1212,Z2100,Z3412⟩,⟨⟨Z522,Z4148,Z522,Z522⟩,(R (R Z1367 u31 31) u59 59),Z2339,Z3651⟩,⟨Z793,Z1532,Z2697,Z3873⟩,⟨(R u82 Z1012 82),(R u98 Z1827 98),Z2991,(R Z3965 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3972 u79 79) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1051,(R u98 Z1839 98),Z2998⟩,⟨⟨Z305,(R Z4054 u107 107),Z305,Z305⟩,Z1217,(R u34 Z2119 34),Z3434⟩,⟨⟨Z531,Z4154,Z531,Z531⟩,(R (R Z1390 u95 95) u123 123),Z2349,Z3697⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),Z1538,(R u117 Z2745 117),Z3879⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3989,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1087 18),(R u34 Z1924 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z395,Z4073,Z395,Z395⟩,Z1236,(R u98 Z2158 98),Z3493⟩,⟨Z632,Z1424,(R Z2538 u97 97),Z3756⟩,⟨(R u82 Z906 82),(R (R Z1630 u31 31) u64 64),Z2795,Z3914⟩⟩,⟨⟨⟨Z160,Z4014,Z160,Z160⟩,(R u55 Z1133 55),(R u103 Z1997 103),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u1 Z423 1),(R Z4116 u107 107),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1280,Z2230,Z3574⟩,⟨Z711,(R (R Z1469 u31 31) u61 61),Z2623,Z3813⟩,⟨Z951,(R u34 Z1716 34),Z2901,(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4033,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1184,Z2053,Z3327⟩,⟨⟨(R Z484 u2 2),(R Z4134 u112 112),(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1323 82),(R (R Z2299 u47 47) u61 61),Z3619⟩,⟨Z781,Z1508,Z2678,Z3848⟩,⟨(R u18 Z986 18),(R u103 Z1791 103),(R (R Z2960 u123 123) u125 125),(R Z3952 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3977 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u117 Z1058 117),(R (R Z1875 u39 39) u53 53),Z3007⟩,⟨⟨(R Z323 u39 39),Z4058,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1224,(R u34 Z2128 34),Z3452⟩,⟨⟨Z575,Z4162,Z575,Z575⟩,Z1400,Z2375,Z3719⟩,⟨(R u18 (R u1 Z833 1) 18),Z1542,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3898⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3997 u109 109),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1103 82),(R u98 Z1938 98),Z3113⟩,⟨⟨Z402,Z4078,Z402,Z402⟩,Z1256,Z2166,Z3500⟩,⟨Z650,Z1433,(R u34 (R u18 Z2561 18) 34),Z3761⟩,⟨(R u82 Z912 82),Z1649,(R u63 (R u55 Z2824 55) 63),(R Z3918 u76 76)⟩⟩,⟨⟨⟨Z194,Z4018,Z194,Z194⟩,(R u55 Z1145 55),Z2011,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z437 65),(R Z4121 u107 107),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1288,Z2236,Z3589⟩,⟨Z719,Z1478,(R (R Z2641 u119 119) u123 123),Z3821⟩,⟨Z961,(R u98 Z1736 98),(R (R Z2909 u119 119) u128 128),(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4039 u107 107),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1192,Z2065,Z3337⟩,⟨⟨Z512,(R Z4139 u112 112),Z512,Z512⟩,(R u82 Z1332 82),Z2330,Z3635⟩,⟨Z785,Z1515,Z2682,Z3859⟩,⟨(R u82 Z999 82),(R u34 Z1802 34),Z2966,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3981,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u117 Z1065 117),(R u34 Z1906 34),Z3015⟩,⟨⟨(R u103 Z333 103),Z4063,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1228,(R u34 Z2135 34),Z3462⟩,⟨⟨Z591,Z4166,Z591,Z591⟩,Z1404,Z2448,Z3733⟩,⟨(R u82 (R u65 Z859 65) 82),Z1548,(R u117 Z2781 117),Z3902⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4004,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1113 82),(R u98 Z1948 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z406,Z4087,Z406,Z406⟩,Z1264,(R (R Z2195 u47 47) u59 59),Z3525⟩,⟨Z671,(R Z1444 u76 76),(R u98 (R u82 Z2587 82) 98),Z3765⟩,⟨Z922,(R (R Z1656 u95 95) u128 128),(R u55 Z2862 55),(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4024 u109 109),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1158,Z2029,(R Z3229 u128 128)⟩,⟨⟨(R u65 Z447 65),(R Z4125 u109 109),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1297 18),(R (R Z2270 u107 107) u112 112),Z3596⟩,⟨Z723,(R (R Z1497 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z3830⟩,⟨Z965,(R u98 Z1742 98),(R (R Z2933 u59 59) u61 61),Z3942⟩⟩,⟨⟨⟨Z275,Z4043,Z275,Z275⟩,Z1202,Z2086,Z3375⟩,⟨⟨Z518,Z4145,Z518,Z518⟩,(R (R Z1363 u31 31) u59 59),Z2335,Z3642⟩,⟨Z790,Z1528,Z2693,Z3864⟩,⟨(R u82 Z1009 82),(R u34 Z1813 34),Z2978,(R Z3962 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3985,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1077 18),(R u34 Z1916 34),Z3087⟩,⟨⟨Z353,(R Z4069 u109 109),Z353,Z353⟩,Z1232,(R u98 Z2151 98),Z3467⟩,⟨Z625,Z1412,(R (R Z2460 u47 47) u64 64),Z3741⟩,⟨(R u18 Z891 18),Z1552,(R u117 Z2788 117),(R Z3908 u109 109)⟩⟩,⟨⟨⟨Z139,Z4010,Z139,Z139⟩,(R u82 Z1120 82),(R u103 Z1988 103),Z3196⟩,⟨⟨(R u1 Z415 1),Z4099,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1271,Z2226,Z3559⟩,⟨Z700,Z1452,(R u55 Z2601 55),Z3793⟩,⟨Z938,(R u34 (R u1 Z1668 1) 34),(R u55 Z2869 55),(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4028,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1179 u95 95) u119 119),(R u103 Z2041 103),Z3321⟩,⟨⟨Z455,(R Z4130 u109 109),Z455,Z455⟩,(R u18 Z1308 18),Z2283,Z3615⟩,⟨(R (R Z750 u31 31) u47 47),Z1502,Z2656,Z3840⟩,⟨(R u18 Z971 18),Z1766,Z2946,Z3946⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4048,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1213,(R (R (R Z2111 u97 97) u107 107) u109 109),Z3417⟩,⟨⟨Z524,Z4149,Z524,Z524⟩,Z1369,Z2341,Z3661⟩,⟨Z795,Z1533,Z2699,Z3874⟩,⟨Z1021,(R u98 Z1828 98),Z2992,(R Z3966 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3973 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1052,(R u98 Z1840 98),Z3001⟩,⟨⟨Z308,(R Z4055 u109 109),Z308,Z308⟩,Z1218,(R u34 Z2122 34),Z3437⟩,⟨⟨(R (R (R Z560 u76 76) u79 79) u107 107),Z4155,(R (R (R Z560 u76 76) u79 79) u107 107),(R (R (R Z560 u76 76) u79 79) u107 107)⟩,(R (R Z1392 u95 95) u123 123),Z2354,Z3706⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),Z1539,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3881⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3991,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1089 18),(R u98 Z1932 98),(R Z3097 u64 64)⟩,⟨⟨Z399,Z4075,Z399,Z399⟩,Z1247,(R u98 Z2160 98),Z3495⟩,⟨Z633,Z1425,(R u34 (R u18 Z2551 18) 34),Z3758⟩,⟨(R u82 Z907 82),(R (R Z1631 u31 31) u64 64),Z2805,Z3915⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4015,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u55 Z1136 55),(R u111 (R u103 Z1999 103) 111),Z3220⟩,⟨⟨(R u1 Z424 1),(R Z4117 u107 107),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1282,Z2231,Z3575⟩,⟨Z713,(R (R Z1470 u31 31) u61 61),Z2624,Z3816⟩,⟨Z952,(R u34 Z1719 34),(R (R Z2906 u119 119) u128 128),(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4034,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1187,Z2056,Z3328⟩,⟨⟨Z491,(R Z4135 u112 112),Z491,Z491⟩,(R u82 Z1325 82),(R (R Z2300 u47 47) u61 61),Z3620⟩,⟨Z782,Z1509,Z2679,Z3849⟩,⟨Z995,(R (R Z1796 u97 97) u107 107),(R (R Z2961 u123 123) u125 125),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3978 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u117 Z1059 117),(R u117 (R u103 Z1881 103) 117),Z3010⟩,⟨⟨Z329,Z4059,Z329,Z329⟩,Z1225,(R u34 Z2131 34),Z3456⟩,⟨⟨Z587,Z4163,Z587,Z587⟩,Z1401,(R (R Z2376 u109 109) u112 112),Z3721⟩,⟨(R u18 (R u1 Z836 1) 18),Z1545,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3899⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3998 u109 109),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1107 82),(R u98 Z1942 98),Z3117⟩,⟨⟨Z403,(R Z4081 u107 107),Z403,Z403⟩,Z1259,Z2174,Z3512⟩,⟨Z652,Z1438,(R u98 (R u82 Z2577 82) 98),Z3762⟩,⟨(R u82 Z914 82),(R Z1653 u95 95),(R u55 (R (R Z2829 u39 39) u53 53) 55),(R (R Z3919 u76 76) u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4019,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u55 Z1148 55),Z2025,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z441 65),(R Z4122 u107 107),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1290 18),Z2240,Z3591⟩,⟨Z720,Z1479,(R (R Z2642 u119 119) u123 123),Z3823⟩,⟨Z962,(R u98 Z1737 98),(R (R Z2910 u119 119) u128 128),(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z244,(R Z4040 u109 109),Z244,Z244⟩,Z1197,Z2070,Z3339⟩,⟨⟨Z513,(R Z4140 u112 112),Z513,Z513⟩,(R u82 Z1334 82),Z2331,Z3637⟩,⟨Z786,Z1516,Z2690,Z3860⟩,⟨(R u82 Z1000 82),(R u34 Z1810 34),Z2968,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3982,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u117 Z1069 117),(R u34 Z1910 34),Z3016⟩,⟨⟨(R u103 Z336 103),Z4064,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1229,(R u34 Z2137 34),Z3463⟩,⟨⟨Z618,Z4167,Z618,Z618⟩,Z1406,(R (R Z2456 u47 47) u64 64),Z3735⟩,⟨(R u82 (R u65 Z862 65) 82),Z1549,(R u117 Z2782 117),Z3903⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4005,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1114 82),(R u98 Z1950 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4091,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1265,(R (R Z2196 u47 47) u59 59),Z3539⟩,⟨Z674,(R Z1445 u76 76),Z2594,Z3773⟩,⟨Z926,(R (R Z1657 u95 95) u128 128),(R u55 Z2863 55),(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4025 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1161,Z2031,Z3317⟩,⟨⟨(R u65 Z449 65),(R Z4126 u109 109),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1303 18),(R (R (R Z2271 u76 76) u107 107) u112 112),Z3602⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1499 u95 95) u125 125),Z2647,Z3833⟩,⟨Z966,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2934 u59 59) u61 61),Z3943⟩⟩,⟨⟨⟨Z276,Z4044,Z276,Z276⟩,Z1210,Z2088,Z3384⟩,⟨⟨Z519,Z4146,Z519,Z519⟩,(R (R Z1364 u31 31) u59 59),Z2337,Z3644⟩,⟨Z791,Z1529,Z2695,Z3866⟩,⟨(R u82 Z1010 82),(R u34 Z1815 34),Z2989,(R Z3963 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3986,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1081 18),(R u34 Z1917 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z363,(R Z4070 u112 112),Z363,Z363⟩,Z1233,(R u98 Z2152 98),Z3488⟩,⟨Z628,Z1413,Z2488,Z3745⟩,⟨(R u18 (R Z900 u2 2) 18),Z1606,(R u117 Z2789 117),(R Z3909 u112 112)⟩⟩,⟨⟨⟨Z146,Z4011,Z146,Z146⟩,(R u82 Z1121 82),(R u111 (R u103 Z1989 103) 111),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4101,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1273,Z2227,Z3560⟩,⟨Z701,Z1453,(R u55 Z2606 55),Z3794⟩,⟨Z940,(R u34 (R u1 Z1669 1) 34),(R Z2885 u64 64),(R (R Z3929 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4030,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1180 u95 95) u119 119),(R u103 Z2043 103),Z3323⟩,⟨⟨Z459,(R Z4131 u109 109),Z459,Z459⟩,(R u82 Z1316 82),Z2285,Z3616⟩,⟨Z777,Z1503,Z2664,Z3841⟩,⟨(R u18 Z981 18),(R Z1769 u39 39),Z2947,Z3947⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4049,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1214,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3418⟩,⟨⟨Z525,Z4150,Z525,Z525⟩,Z1370,Z2343,Z3666⟩,⟨Z796,Z1534,(R u117 Z2732 117),Z3875⟩,⟨Z1023,(R u98 Z1836 98),Z2994,(R Z3967 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z3974 u79 79),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u117 Z1053 117),(R u98 Z1841 98),Z3003⟩,⟨⟨Z314,(R Z4056 u112 112),Z314,Z314⟩,Z1222,(R u34 Z2125 34),Z3439⟩,⟨⟨(R (R (R Z561 u76 76) u79 79) u107 107),Z4156,(R (R (R Z561 u76 76) u79 79) u107 107),(R (R (R Z561 u76 76) u79 79) u107 107)⟩,(R (R Z1393 u95 95) u123 123),Z2355,Z3716⟩,⟨(R (R Z827 u79 79) u112 112),Z1540,(R (R (R u117 Z2748 117) u119 119) u125 125),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3995 u107 107),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1094 18),(R u98 Z1936 98),Z3111⟩,⟨⟨Z400,Z4076,Z400,Z400⟩,Z1248,(R u98 Z2161 98),Z3496⟩,⟨Z634,Z1427,(R u34 (R u18 Z2557 18) 34),Z3759⟩,⟨(R u82 Z909 82),Z1643,(R u63 (R u55 Z2811 55) 63),Z3916⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4016,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u55 Z1139 55),(R u111 (R u103 Z2002 103) 111),Z3221⟩,⟨⟨(R u1 Z426 1),(R Z4118 u107 107),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1285,Z2232,Z3578⟩,⟨Z717,(R (R Z1471 u31 31) u61 61),Z2630,Z3817⟩,⟨Z953,(R u34 (R Z1729 u2 2) 34),(R (R Z2907 u119 119) u128 128),(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4035,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1190,(R Z2063 u112 112),Z3333⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R Z4137 u112 112),(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,(R u82 Z1328 82),(R (R Z2302 u47 47) u61 61),Z3632⟩,⟨Z783,Z1510,Z2680,Z3854⟩,⟨(R u82 Z997 82),Z1799,(R (R Z2964 u123 123) u125 125),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3979 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1063,(R u117 (R u103 Z1894 103) 117),Z3012⟩,⟨⟨(R u103 Z330 103),Z4061,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1226,(R u34 Z2132 34),Z3458⟩,⟨⟨Z588,Z4164,Z588,Z588⟩,Z1402,(R (R Z2377 u109 109) u112 112),Z3722⟩,⟨(R u18 (R u1 Z838 1) 18),Z1546,Z2753,Z3900⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3999 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1108 82),(R u98 Z1943 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z404,(R Z4083 u109 109),Z404,Z404⟩,Z1260,(R (R Z2191 u47 47) u59 59),Z3521⟩,⟨(R (R Z666 u79 79) u109 109),(R Z1441 u76 76),(R u98 (R u82 Z2583 82) 98),Z3763⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1654 u95 95) u128 128),Z2859,(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4020,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1150 u31 31),Z2026,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u65 Z443 65),(R Z4123 u107 107),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1293 18),Z2241,Z3593⟩,⟨Z721,(R (R Z1495 u95 95) u125 125),(R Z2643 u119 119),Z3824⟩,⟨Z963,(R u98 Z1739 98),Z2912,(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z262,(R Z4041 u112 112),Z262,Z262⟩,Z1199,Z2076,Z3341⟩,⟨⟨Z516,Z4141,Z516,Z516⟩,Z1337,Z2332,Z3639⟩,⟨Z787,Z1525,Z2691,Z3861⟩,⟨(R u82 Z1007 82),(R u34 Z1811 34),Z2972,Z3960⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3983,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1070,(R u34 Z1911 34),Z3017⟩,⟨⟨(R u103 Z342 103),Z4065,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1230,(R u98 Z2145 98),Z3464⟩,⟨Z621,Z1407,(R (R Z2458 u47 47) u64 64),Z3737⟩,⟨(R u82 (R u65 Z864 65) 82),Z1550,(R u117 Z2783 117),Z3904⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4006,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1115 82),(R u103 Z1985 103),(R Z3123 u128 128)⟩,⟨⟨(R u1 Z411 1),Z4095,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1267,Z2223,Z3542⟩,⟨Z694,(R Z1446 u76 76),Z2597,Z3774⟩,⟨Z934,(R u34 (R u1 Z1663 1) 34),(R u55 Z2865 55),(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4026,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1167,(R Z2034 u39 39),Z3318⟩,⟨⟨(R u65 Z450 65),(R Z4127 u109 109),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1305 18),(R (R (R Z2272 u76 76) u107 107) u112 112),Z3613⟩,⟨(R (R Z748 u31 31) u47 47),Z1500,Z2652,Z3835⟩,⟨Z967,Z1746,(R (R Z2935 u59 59) u61 61),Z3944⟩⟩,⟨⟨⟨Z287,Z4046,Z287,Z287⟩,Z1211,Z2089,Z3395⟩,⟨⟨Z521,Z4147,Z521,Z521⟩,(R (R Z1366 u31 31) u59 59),Z2338,Z3649⟩,⟨Z792,Z1530,Z2696,Z3868⟩,⟨(R u82 Z1011 82),(R u98 Z1826 98),Z2990,(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3987,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1082 18),(R u34 Z1918 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z378,Z4071,Z378,Z378⟩,Z1234,(R u98 Z2154 98),Z3489⟩,⟨Z630,Z1414,(R Z2511 u53 53),Z3746⟩,⟨(R u82 Z902 82),(R (R Z1628 u31 31) u64 64),Z2793,Z3911⟩⟩,⟨⟨⟨Z158,Z4012,Z158,Z158⟩,Z1126,(R u111 (R u103 Z1993 103) 111),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u1 Z420 1),(R (R Z4114 u107 107) u109 109),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1274,Z2228,Z3561⟩,⟨Z705,Z1455,(R u55 Z2613 55),Z3799⟩,⟨Z948,(R u34 Z1714 34),Z2897,(R (R Z3930 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4031,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1181 u95 95) u119 119),(R u103 Z2044 103),Z3324⟩,⟨⟨Z460,(R Z4132 u109 109),Z460,Z460⟩,(R u82 Z1319 82),(R (R Z2297 u47 47) u61 61),Z3617⟩,⟨Z778,Z1504,Z2665,Z3842⟩,⟨(R u18 Z982 18),(R u103 Z1778 103),Z2948,(R Z3950 u107 107)⟩⟩,⟨⟨⟨Z300,Z4050,Z300,Z300⟩,Z1215,(R (R (R Z2116 u97 97) u107 107) u109 109),Z3420⟩,⟨⟨Z529,Z4151,Z529,Z529⟩,Z1381,Z2345,Z3670⟩,⟨Z797,Z1535,(R u117 Z2733 117),Z3876⟩,⟨Z1037,(R u98 Z1837 98),Z2995,(R (R Z3970 u79 79) u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
