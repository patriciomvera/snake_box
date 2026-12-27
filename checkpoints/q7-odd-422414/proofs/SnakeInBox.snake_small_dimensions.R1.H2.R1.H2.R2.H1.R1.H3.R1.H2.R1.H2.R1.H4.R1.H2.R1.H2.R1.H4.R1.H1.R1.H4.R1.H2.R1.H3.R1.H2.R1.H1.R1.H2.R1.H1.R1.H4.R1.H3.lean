import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2546825 : Store4 := (node (node (node (node (node (lf 17314234374) (lf 15906611405) (lf 17314234374) (lf 17314234374)) (node (lf 14698127515) (lf 121510263619740) (lf 14698127515) (lf 14698127515)) (node (lf 15772115115) (lf 3162371) (lf 15772115115) (lf 15772115115)) (node (lf 1531963) (lf 3391869) (lf 1531963) (lf 1531963))) (node (node (lf 1171471) (lf 114912656949392) (lf 1171471) (lf 1171471)) (node (lf 87971601793174) (lf 194621209395299) (lf 87971601793174) (lf 87971601793174)) (node (lf 96768768688270) (lf 3309867) (lf 96768768688270) (lf 96768768688270)) (node (lf 4228341791) (lf 1179664) (lf 4228341791) (lf 4228341791))) (node (node (lf 7674566190327676371080) (lf 16443482325) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 160532187676712) (lf 15638003880) (lf 160532187676712) (lf 160532187676712)) (node (lf 133602945179827) (lf 3359055) (lf 133602945179827) (lf 133602945179827)) (node (lf 1630279) (lf 113261912113206) (lf 1630279) (lf 1630279))) (node (node (lf 118209782210711) (lf 120960977617098) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879653543) (lf 1666395090623021106) (lf 11879653543) (lf 11879653543)) (node (lf 11437260579666835947558) (lf 3424615) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14027399305) (lf 133054732320846) (lf 14027399305) (lf 14027399305)))) (node (node (node (lf 13423149193) (lf 114363102478534) (lf 13423149193) (lf 13423149193)) (node (lf 14698373275) (lf 778271) (lf 14698373275) (lf 14698373275)) (node (lf 7315365933) (lf 3449251) (lf 7315365933) (lf 7315365933)) (node (lf 103366643826858) (lf 3383707) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 43433863553039) (lf 133605092925651) (lf 43433863553039) (lf 43433863553039)) (node (lf 1318945) (lf 16242262243) (lf 1318945) (lf 1318945)) (node (lf 11879702701) (lf 3359031) (lf 11879702701) (lf 11879702701)) (node (lf 1548473) (lf 102265050841116) (lf 1548473) (lf 1548473))) (node (node (lf 1812127763) (lf 1540282755446259734) (lf 1812127763) (lf 1812127763)) (node (lf 12081004712) (lf 1630361895557480490) (lf 12081004712) (lf 12081004712)) (node (lf 133053390684339) (lf 3359067) (lf 133053390684339) (lf 133053390684339)) (node (lf 127008023109831) (lf 1490998) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 1261038684136980500) (lf 120410617757850) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 15637815465) (lf 134156727763122) (lf 15637815465) (lf 15637815465)) (node (lf 101717107957927) (lf 3539307) (lf 101717107957927) (lf 101717107957927)) (node (lf 58829979639883) (lf 126458467762266) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 1663117) (lf 1712209) (lf 1663117) (lf 1663117)) (node (lf 1302559) (lf 6376054815) (lf 1302559) (lf 1302559)) (node (lf 1433647) (lf 3383707) (lf 1433647) (lf 1433647)) (node (lf 1548349) (lf 3506559) (lf 1548349) (lf 1548349))) (node (node (lf 11745239183) (lf 133055538430163) (lf 11745239183) (lf 11745239183)) (node (lf 2214846481) (lf 128108608643271) (lf 2214846481) (lf 2214846481)) (node (lf 11879686289) (lf 3522871) (lf 11879686289) (lf 11879686289)) (node (lf 1515681) (lf 1277980) (lf 1515681) (lf 1515681))) (node (node (lf 2080563207) (lf 118761685926086) (lf 2080563207) (lf 2080563207)) (node (lf 56628540203047) (lf 129207784521898) (lf 56628540203047) (lf 56628540203047)) (node (lf 12685058227) (lf 3375457) (lf 12685058227) (lf 12685058227)) (node (lf 5436416071) (lf 128655343566906) (lf 5436416071) (lf 5436416071))) (node (node (lf 50029859676187) (lf 761947) (lf 50029859676187) (lf 50029859676187)) (node (lf 58827831894059) (lf 16443408564) (lf 58827831894059) (lf 58827831894059)) (node (lf 101167352135830) (lf 3424627) (lf 101167352135830) (lf 101167352135830)) (node (lf 15772278987) (lf 1884262) (lf 15772278987) (lf 15772278987)))) (node (node (node (lf 1400987) (lf 114912858316945) (lf 1400987) (lf 1400987)) (node (lf 88521357615255) (lf 1585318752055590944) (lf 88521357615255) (lf 88521357615255)) (node (lf 11142112669538808283150) (lf 3490079) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12685107357) (lf 102264245534736) (lf 12685107357) (lf 12685107357))) (node (node (lf 13892837519) (lf 14832804051) (lf 13892837519) (lf 13892837519)) (node (lf 270353) (lf 1044962122311188646) (lf 270353) (lf 270353)) (node (lf 32439284424723) (lf 3547567) (lf 32439284424723) (lf 32439284424723)) (node (lf 1679561) (lf 1294366) (lf 1679561) (lf 1679561))) (node (node (lf 5838921751) (lf 14564360392) (lf 5838921751) (lf 5838921751)) (node (lf 127005875364007) (lf 1990771) (lf 127005875364007) (lf 127005875364007)) (node (lf 16443220149) (lf 3514795) (lf 16443220149) (lf 16443220149)) (node (lf 14564270279) (lf 119860592590926) (lf 14564270279) (lf 14564270279))) (node (node (lf 50031738740763) (lf 761933) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550774955) (lf 208914994659388) (lf 12550774955) (lf 12550774955)) (node (lf 3825655849) (lf 3424633) (lf 3825655849) (lf 3825655849)) (lf 14832738507)))) (node (node (node (node (lf 1006706695) (lf 1695823) (lf 1006706695) (lf 1006706695)) (node (lf 12550660251) (lf 778331) (lf 12550660251) (lf 12550660251)) (node (lf 4094009387) (lf 3187075) (lf 4094009387) (lf 4094009387)) (node (lf 11584834534455804051482) (lf 3416479) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 17043571204103) (lf 1728595) (lf 17043571204103) (lf 17043571204103)) (node (lf 87971601793166) (lf 133606435250403) (lf 87971601793166) (lf 87971601793166)) (node (lf 96768768655502) (lf 3457327) (lf 96768768655502) (lf 96768768655502)) (node (lf 4228309039) (lf 133050571571216) (lf 4228309039) (lf 4228309039))) (node (node (lf 7674638247921714299016) (lf 1761367) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1417385) (lf 1925227) (lf 1417385) (lf 1417385)) (node (lf 133603213631667) (lf 3359063) (lf 133603213631667) (lf 133603213631667)) (node (lf 56630687948871) (lf 117659958689846) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 12215107735) (lf 990912328639266970) (lf 12215107735) (lf 12215107735)) (node (lf 12416524455) (lf 133605898215603) (lf 12416524455) (lf 12416524455)) (node (lf 11437260579666835947542) (lf 3457383) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 15638143177) (lf 119861129461846) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 1171597) (lf 114363102478478) (lf 1171597) (lf 1171597)) (node (lf 6936696433977169445004) (lf 6376087639) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15906218155) (lf 3482023) (lf 15906218155) (lf 15906218155)) (node (lf 103366643826842) (lf 3408255) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 43432789794823) (lf 133605361361107) (lf 43432789794823) (lf 43432789794823)) (node (lf 2214846493) (lf 1892455) (lf 2214846493) (lf 2214846493)) (node (lf 97318524526737) (lf 3408183) (lf 97318524526737) (lf 97318524526737)) (node (lf 1548465) (lf 113260167282716) (lf 1548465) (lf 1548465))) (node (node (lf 5570256915) (lf 12617996332616565440534) (lf 5570256915) (lf 5570256915)) (node (lf 1368103) (lf 129758144512202) (lf 1368103) (lf 1368103)) (node (lf 7852171315) (lf 3391835) (lf 7852171315) (lf 7852171315)) (node (lf 117661570236615) (lf 113262180548666) (lf 117661570236615) (lf 117661570236615))) (node (node (lf 1261038684136980488) (lf 1810525) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 1400875) (lf 133605831098546) (lf 1400875) (lf 1400875)) (node (lf 101717107957911) (lf 3482023) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698520779) (lf 128657491050586) (lf 14698520779) (lf 14698520779)))) (node (node (node (lf 1269903) (lf 5436465229) (lf 1269903) (lf 1269903)) (node (lf 86441664369572614550798358) (lf 6375989279) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 25841409253391) (lf 3490073) (lf 25841409253391) (lf 25841409253391)) (node (lf 4094124061) (lf 3539327) (lf 4094124061) (lf 4094124061))) (node (node (lf 13892722831) (lf 6241820755) (lf 13892722831) (lf 13892722831)) (node (lf 2214830097) (lf 127008828350631) (lf 2214830097) (lf 2214830097)) (node (lf 11879653521) (lf 3391803) (lf 11879653521) (lf 11879653521)) (node (lf 1450145) (lf 100066161770526) (lf 1450145) (lf 1450145))) (node (node (lf 3691241495) (lf 118761685926038) (lf 3691241495) (lf 3691241495)) (node (lf 10847144907794660253702) (lf 1941613) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12148170901) (lf 3408225) (lf 12148170901) (lf 12148170901)) (node (lf 7047028807) (lf 1523770) (lf 7047028807) (lf 7047028807))) (node (node (lf 50031738724379) (lf 6241869853) (lf 50031738724379) (lf 50031738724379)) (node (lf 1342130966160048171) (lf 206715971502136) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 101167352037526) (lf 3539315) (lf 101167352037526) (lf 101167352037526)) (node (lf 15772377291) (lf 133056342933606) (lf 15772377291) (lf 15772377291)))) (node (node (node (lf 1663131) (lf 114912858284177) (lf 1663131) (lf 1663131)) (node (lf 88521357615247) (lf 193520355377184) (lf 88521357615247) (lf 88521357615247)) (node (lf 97318524510375) (lf 3522847) (lf 97318524510375) (lf 97318524510375)) (node (lf 12684992669) (lf 113259361976336) (lf 12684992669) (lf 12684992669))) (node (node (lf 13892968591) (lf 16443416787) (lf 13892968591) (lf 13892968591)) (node (lf 10805829789) (lf 127558852591782) (lf 10805829789) (lf 10805829789)) (node (lf 63225878470707) (lf 3178821) (lf 63225878470707) (lf 63225878470707)) (node (lf 1745097) (lf 113261375242286) (lf 1745097) (lf 1745097))) (node (node (lf 30238650327059) (lf 12765570287955625001034) (lf 30238650327059) (lf 30238650327059)) (node (lf 100067236446375) (lf 1666395641519816786) (lf 100067236446375) (lf 100067236446375)) (node (lf 16443154581) (lf 3539297) (lf 16443154581) (lf 16443154581)) (node (lf 15638012103) (lf 126457662455886) (lf 15638012103) (lf 15638012103))) (node (node (lf 10671595675) (lf 761885) (lf 10671595675) (lf 10671595675)) (node (lf 129205167038635) (lf 208914457788476) (lf 129205167038635) (lf 129205167038635)) (node (lf 466999) (lf 3449251) (lf 466999) (lf 466999)) (lf 15906480331)))) (node (node (node (node (lf 1543626759) (lf 12322848423588720623630) (lf 1543626759) (lf 1543626759)) (node (lf 14698143899) (lf 778327) (lf 14698143899) (lf 14698143899)) (node (lf 7315234859) (lf 3293443) (lf 7315234859) (lf 7315234859)) (node (lf 11584834534455803985946) (lf 3506557) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 25840603766799) (lf 63228026216531) (lf 25840603766799) (lf 25840603766799)) (node (lf 87971601760398) (lf 15705358563) (lf 87971601760398) (lf 87971601760398)) (node (lf 96218677297294) (lf 3522863) (lf 96218677297294) (lf 96218677297294)) (node (lf 4228309023) (lf 86871887822876) (lf 4228309023) (lf 4228309023))) (node (node (lf 7674638256168252850316) (lf 1540282755446358086) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1482921) (lf 59930564976683) (lf 1482921) (lf 1482921)) (node (lf 102266796671155) (lf 3424599) (lf 102266796671155) (lf 102266796671155)) (node (lf 12027664488512367419398) (lf 119858981978166) (lf 12027664488512367419398) (lf 12027664488512367419398))) (node (node (lf 14362591383) (lf 120960977617050) (lf 14362591383) (lf 14362591383)) (node (lf 11342766217) (lf 134156727894226) (lf 11342766217) (lf 11342766217)) (node (lf 11437260579666835849238) (lf 3391851) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14564270217) (lf 128657222615126) (lf 14564270217) (lf 14564270217)))) (node (node (node (lf 1269901) (lf 114363102445710) (lf 1269901) (lf 1269901)) (node (lf 8117414157133615939732) (lf 6376087631) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15906250925) (lf 3514795) (lf 15906250925) (lf 15906250925)) (node (lf 103366643761306) (lf 3441023) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 43433863667727) (lf 133605361377491) (lf 43433863667727) (lf 43433863667727)) (node (lf 2214846481) (lf 1612345848116297766) (lf 2214846481) (lf 2214846481)) (node (lf 11879702697) (lf 3424567) (lf 11879702697) (lf 11879702697)) (node (lf 1548449) (lf 117658213859356) (lf 1548449) (lf 1548449))) (node (node (lf 1237015) (lf 119311441748119) (lf 1237015) (lf 1237015)) (node (lf 30239724216359) (lf 129758144512170) (lf 30239724216359) (lf 30239724216359)) (node (lf 4094107701) (lf 3490139) (lf 4094107701) (lf 4094107701)) (node (lf 126457663258823) (lf 119859250413626) (lf 126457663258823) (lf 126457663258823))) (node (node (lf 1269787) (lf 6241869909) (lf 1269787) (lf 1269787)) (node (lf 32438747504683) (lf 2007157) (lf 32438747504683) (lf 32438747504683)) (node (lf 100617327796375) (lf 3359091) (lf 100617327796375) (lf 100617327796375)) (node (lf 129207314800843) (lf 1785946) (lf 129207314800843) (lf 129207314800843)))) (node (node (node (lf 1400975) (lf 5436465225) (lf 1400975) (lf 1400975)) (node (lf 86441664369572614550798350) (lf 193520355475536) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 11142112670088899674150) (lf 3359007) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 12685107381) (lf 85771570872336) (lf 12685107381) (lf 12685107381))) (node (node (lf 113810124972175) (lf 6241820693) (lf 113810124972175) (lf 113810124972175)) (node (lf 270365) (lf 127558852821190) (lf 270365) (lf 270365)) (node (lf 1466419) (lf 3522875) (lf 1466419) (lf 1466419)) (node (lf 103366442483872) (lf 113260301500446) (lf 103366442483872) (lf 103366442483872))) (node (node (lf 5838725143) (lf 118761685827734) (lf 5838725143) (lf 5838725143)) (node (lf 100617059377319) (lf 15906717900) (lf 100617059377319) (lf 100617059377319)) (node (lf 16443154611) (lf 3440993) (lf 16443154611) (lf 16443154611)) (node (lf 5436416009) (lf 133053390143546) (lf 5436416009) (lf 5436416009))) (node (node (lf 32437673615379) (lf 6241869853) (lf 32437673615379) (lf 32437673615379)) (node (lf 102816082665643) (lf 25233883192) (lf 102816082665643) (lf 102816082665643)) (node (lf 100617260679318) (lf 3375481) (lf 100617260679318) (lf 100617260679318)) (node (lf 6241787981) (lf 1917034) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 1663147) (lf 114912791199888) (lf 1663147) (lf 1663147)) (node (lf 88521357582479) (lf 1859683) (lf 88521357582479) (lf 88521357582479)) (node (lf 97318524477583) (lf 3178789) (lf 97318524477583) (lf 97318524477583)) (node (lf 4228341815) (lf 117657408552976) (lf 4228341815) (lf 4228341815))) (node (node (lf 113811198828687) (lf 14832836821) (lf 113811198828687) (lf 113811198828687)) (node (lf 10805829777) (lf 127008761233574) (lf 10805829777) (lf 10805829777)) (node (lf 11289668611578937106450) (lf 3342661) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 1745101) (lf 1425454) (lf 1745101) (lf 1745101))) (node (node (lf 30238650327047) (lf 12765570287955625000986) (lf 30238650327047) (lf 30238650327047)) (node (lf 126455515512999) (lf 1666395641519816754) (lf 126455515512999) (lf 126455515512999)) (node (lf 1499191) (lf 3342691) (lf 1499191) (lf 1499191)) (node (lf 14564335817) (lf 128656685744206) (lf 14564335817) (lf 14564335817))) (node (node (lf 102815008792731) (lf 121510733455517) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550791339) (lf 778303) (lf 12550791339) (lf 12550791339)) (node (lf 12416639157) (lf 3187075) (lf 12416639157) (lf 12416639157)) (lf 14832771277)))) (node (node (node (node (lf 4764852231) (lf 12322848423588720590862) (lf 4764852231) (lf 4764852231)) (node (lf 120409073901723) (lf 778319) (lf 120409073901723) (lf 120409073901723)) (node (lf 7315267629) (lf 3326211) (lf 7315267629) (lf 7315267629)) (node (lf 11584834533905444192282) (lf 3359103) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 43432789811215) (lf 50033618214931) (lf 43432789811215) (lf 43432789811215)) (node (lf 87421510402190) (lf 16242229475) (lf 87421510402190) (lf 87421510402190)) (node (lf 1450033) (lf 3309875) (lf 1450033) (lf 1450033)) (node (lf 4228243487) (lf 100066027552796) (lf 4228243487) (lf 4228243487))) (node (node (lf 1812111379) (lf 1540282755446358038) (lf 1812111379) (lf 1812111379)) (node (lf 1482925) (lf 1630362445917470762) (lf 1482925) (lf 1482925)) (node (lf 133053122248883) (lf 3490135) (lf 133053122248883) (lf 133053122248883)) (node (lf 127008023060679) (lf 128655075131446) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 14362787991) (lf 120960977551514) (lf 14362787991) (lf 14362787991)) (node (lf 15637749927) (lf 134156727894194) (lf 15637749927) (lf 15637749927)) (node (lf 11437260579116744491030) (lf 3441003) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1663051) (lf 1753174) (lf 1663051) (lf 1663051)))) (node (node (node (lf 1400973) (lf 113813011087502) (lf 1400973) (lf 1400973)) (node (lf 8117414157133615890572) (lf 6376087583) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8707709976289488486540) (lf 3547567) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102816283967642) (lf 3473791) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 10671497359) (lf 133055269994707) (lf 10671497359) (lf 10671497359)) (node (lf 270367) (lf 1612345298024710182) (lf 270367) (lf 270367)) (node (lf 11879702673) (lf 3473719) (lf 11879702673) (lf 11879702673)) (node (lf 1515697) (lf 126454307012636) (lf 1515697) (lf 1515697))) (node (node (lf 2080563219) (lf 118211661586583) (lf 2080563219) (lf 2080563219)) (node (lf 30239724199943) (lf 129758144315562) (lf 30239724199943) (lf 30239724199943)) (node (lf 12416622771) (lf 3318163) (lf 12416622771) (lf 12416622771)) (node (lf 126458200129735) (lf 126456320278586) (lf 126458200129735) (lf 126458200129735))) (node (node (lf 32437673631771) (lf 6241869901) (lf 32437673631771) (lf 32437673631771)) (node (lf 58827831877675) (lf 958579) (lf 58827831877675) (lf 58827831877675)) (node (lf 101167352135846) (lf 3391859) (lf 101167352135846) (lf 101167352135846)) (node (lf 14698537163) (lf 133055537627226) (lf 14698537163) (lf 14698537163)))) (node (node (node (lf 1663119) (lf 5436465169) (lf 1663119) (lf 1663119)) (node (lf 86441664369572614550765582) (lf 193520355475488) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11142112670088899674126) (lf 3440927) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 12685107373) (lf 86871082516496) (lf 12685107373) (lf 12685107373))) (node (node (lf 11745353871) (lf 14564368595) (lf 11745353871) (lf 11745353871)) (node (lf 2214830097) (lf 127558852821158) (lf 2214830097) (lf 2214830097)) (node (lf 32439284441139) (lf 3350935) (lf 32439284441139) (lf 32439284441139)) (node (lf 178126521466952) (lf 117658348077086) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 5838659591) (lf 118211594469526) (lf 5838659591) (lf 5838659591)) (node (lf 127005875314855) (lf 15906472108) (lf 127005875314855) (lf 127005875314855)) (node (lf 16443187381) (lf 3490145) (lf 16443187381) (lf 16443187381)) (node (lf 14027399367) (lf 117661569302606) (lf 14027399367) (lf 14027399367))) (node (node (lf 50029859659795) (lf 761941) (lf 50029859659795) (lf 50029859659795)) (node (lf 11745468587) (lf 25233784888) (lf 11745468587) (lf 11745468587)) (node (lf 1515577) (lf 3408249) (lf 1515577) (lf 1515577)) (node (lf 14027432139) (lf 1982578) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 11611021453) (lf 114912791167120) (lf 11611021453) (lf 11611021453)) (node (lf 720663361889681550) (lf 63229100089443) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 96768768688294) (lf 3309863) (lf 96768768688294) (lf 96768768688294)) (node (lf 4228341807) (lf 119856431841296) (lf 4228341807) (lf 4228341807))) (node (node (lf 6493974569610265067656) (lf 16443449557) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 10805813393) (lf 1908841) (lf 10805813393) (lf 10805813393)) (node (lf 102816619602099) (lf 3342663) (lf 102816619602099) (lf 102816619602099)) (node (lf 14228750536) (lf 102266795671606) (lf 14228750536) (lf 14228750536))) (node (node (lf 47832447049751) (lf 12765570287955624935450) (lf 47832447049751) (lf 47832447049751)) (node (lf 126456052383911) (lf 1666395641519685682) (lf 126456052383911) (lf 126456052383911)) (node (lf 34638441930791) (lf 3359079) (lf 34638441930791) (lf 34638441930791)) (node (lf 15638077641) (lf 1687630) (lf 15638077641) (lf 15638077641))) (node (node (lf 120407194837147) (lf 121510733389981) (lf 120407194837147) (lf 120407194837147)) (node (lf 15772016811) (lf 25636356158) (lf 15772016811) (lf 15772016811)) (node (lf 12416639145) (lf 3375485) (lf 12416639145) (lf 12416639145)) (lf 15906513101)))))
set_option maxRecDepth 65536 in
private def p2546825 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6fa1fcc22d04a1 0x75c10543fb83ba 0xe241af43fd841e 0xffe1c4831486bf) (w 0x962200c37b06f1 0xdec1aa440383ba 0xd421bcc379080b 0x101e04b83ff87fe)) (q (w 0xc34204c39105fd 0x103604b840b8632 0x103e188838705fd 0xe241ba441186ea) (w 0x10561c483508827 0xbfc1a88389070d 0xd8a20cc29b082f 0xca220dc2af0616))) (q (q (w 0x7b413044138826 0x107e07382c0883b 0xfea210c22d04c1 0x86c0df41f783ee) (w 0xff40e742198432 0xc3c18d421b841e 0x45606881148637 0xec2211c1430311)) (q (w 0xbd2212c3ed04e6 0x70410644118822 0x45e0788116884f 0x10a61f181c907d1) (w 0xb92215c061014d 0x8a61148253047e 0x9520abc15705e1 0x25a216c1d703ba)))) (q (q (q (w 0x10be0d280af00a6 0xc5418883510531 0x7de11b81f68623 0x28a18ac0d9056d) (w 0xd641ab4431807a 0xc26184832c8867 0xd44196c3890691 0x10d60e482088693)) (q (w 0xca21c6c38d05fd 0xdec1a243298712 0xd0a18bc317086f 0xdac1c743438712) (w 0xc92191c2ff0646 0x3dc0904325861e 0xdae1a1835081ef 0xe0c1c044398492))) (q (q (w 0xc3618683188703 0x6da18cc1290191 0xec092443b8676 0x10fe0f78266887b) (w 0x83a220c0370145 0x622221c269049e 0x29a222c18b0032 0x29a223c083006e)) (q (w 0xe241a04449807a 0x81c225c3510683 0xd2e1c1834a889b 0x113e10680170411) (w 0xfa2228c1ef04c1 0x4821f9c3f3044a 0xe42229c03b01fa 0x7fc16b439186b2))))) (q (q (q (q (w 0x6ec0de822088ab 0x115e17782f48443 0x11660c980f10309 0xdb21b8c37b06e1) (w 0xc3c1b9436d8712 0xf1406883e886e7 0xbde1ba82f68713 0xdda1f4c2110419)) (q (w 0xdf418043778702 0x304000831d06fb 0xc761c1836e8183 0x21b7c0f10231) (w 0x28a180c3030602 0xbbc16f43038176 0x116e14383e085bf 0xf6222ec2870781))) (q (q (w 0x59222fc283050e 0xc3c19a446181a2 0xcd60bd82f4861f 0xcba231c04d014d) (w 0x6c168430b8616 0x5c168432f8032 0x3840904465802a 0xc2e185836288cf)) (q (w 0xf2a1b1c38306c9 0xa1c1ed4365850e 0x94c0ec81cc88d3 0x8b4134446b84ae) (w 0xd861bd836088db 0x82a1bdc1c9041d 0x64051446f8026 0x8f40df44718242)))) (q (q (q (w 0x7f4216825308e7 0x11d601e820a885b 0xa7c198837305c1 0x7e4132437382ce) (w 0x7de0fb825488ef 0x79611f81e5037d 0x83a23cc0ff0249 0xdf419d447b807a)) (q (w 0x30219dc1b70002 0x28a09bc1370272 0x50c0c74139805e 0x11f60cb818c86fb) (w 0xeea23fc28707b9 0x8b412943bb850e 0x120e12082e48903 0x822115c22b04ca))) (q (q (w 0xffc14b448583da 0x11de23b8268890f 0x1042244c2b3054d 0x105c14b441185de) (w 0x99400d82608917 0x9241b5829a891b 0x1e40d08092891f 0x7a4038825e8923)) (q (w 0x5540ac81888927 0xffe1ff829a82b3 0x49224ac1c904ad 0x6c237446788ce) (w 0x9741a4829688df 0x12660a182e6892f 0xa5a24dc07f0145 0x24a1a2c345080a)))))) (q (q (q (q (q (w 0x4041be43ff87fe 0xbc05e809e86fb 0xbfc1c88346813f 0x102c24843918492) (w 0xe2e1c582fe880b 0x122a24ec27b0915 0xcf40db449f84e2 0xcf601c820e836f)) (q (w 0xa521c7c38f05fd 0xd1a1c3c387082a 0x6941c8434786b2 0xc3c1c9439180be) (w 0xcc20c3c2ff030e 0x58c1c983318672 0x1640bd833985fe 0xd641c282fa882b))) (q (q (w 0x42c16b435786ae 0x7360e682508217 0xb94175815505e1 0x128606e816e870b) (w 0xa62251c2a30709 0x17c04944a58692 0xd5421b8246894f 0x12a60bf816e86ab)) (q (w 0x12ae168801904cd 0x107e15a841f0579 0xcce19983830715 0xdac14a4383830a) (w 0x96412944ad8492 0xe1e1c382fe895f 0x112e102844b0531 0xd32226c44d0535)))) (q (q (q (w 0x8f4130434d86b2 0x12ce04482688963 0x9420c1c3330305 0x4c05243338392) (w 0xa2421744b58142 0xa3e1478490885f 0x129a248c03708f1 0xa1424744a7834a)) (q (w 0x127e141849e891f 0xffa256c2850959 0xa0c24b43ff8512 0x2b6056828e892f) (w 0x2147c3050001 0xe4c17f4001860e 0xc161ac831285ff 0x2147c34f051d))) (q (q (w 0xa442534001866e 0xc4e0cf8458860f 0xc9a148c2910721 0x8e42414327851e) (w 0xb9c11d82ea866f 0xd6613a8492869f 0xba21c8c2f105d1 0x102c04943938446)) (q (w 0x1b411182648817 0x842134459848e 0x8c412844278492 0x81c00280008907) (w 0xaf40ed82b6840f 0xd561aa82968927 0x63c0c68151028d 0xc461888092894f))))) (q (q (q (q (w 0x632122c1c30489 0x120a25bc19701f6 0x5ba25cc1bb038e 0x9f40df44bb8286) (w 0x804085427d84fe 0xa62085c2cb05a2 0xd5c14c427f882e 0x28a165c27b0326)) (q (w 0x53c0a443578042 0xfea0a7c17502e6 0x97a0bac23d03fa 0x9121a4c2970692) (w 0x7f40df4245844a 0x12f60a184a087f7 0x28a25fc1c90569 0x8ec20e44c1806a))) (q (q (w 0x5c106423b8482 0x10d2261c1c9086a 0xbbc17c44c583de 0x13260f1841e898f) (w 0x11ca1bcc379052d 0xafc15d41f983f2 0x132e0f8820a88e7 0x83c266c01b0145)) (q (w 0x13460f3820e899f 0x962269c2370461 0xad20eec1dd0442 0x7fc0df44c98992) (w 0x1356112824683ff 0x28a26bc0350149 0x110c05344d980f6 0x1d4000444383de)))) (q (q (q (w 0x125e139849689b7 0x137611f823705c9 0x49226fc03b041d 0x3fc092c46701be) (w 0x138605b83a488cf 0x138e0df823d04c9 0x83c0ba801304c5 0x82619981ef0412)) (q (w 0xaba131c2890771 0x11dc271430b8616 0x76612b825303b2 0x952271c1b30241) (w 0x8e41fd44d389a6 0x75e0eb826904ce 0x5121fdc47b08ea 0x139617582e502aa))) (q (q (w 0x138e052801909c5 0xc0a0fbc1f70419 0x724092430380f6 0x6c00c847b09cf) (w 0x21405144e98146 0xbaa276c26309d7 0x55417544ef845a 0xbaa0aac22d05ca)) (q (w 0x13c61168155028a 0x13ce22f808504c5 0xf7a22bc17b08ad 0x6b40c64287850e) (w 0x5ca27bc0fd09eb 0x7bc1fd44f981b2 0x98c0428263050e 0xf427180a687f7))))))) (q (q (q (q (q (q (w 0x59a271c263050e 0xfbc09d829f0616 0xa94062814505d6 0x10a40e4824f01be) (w 0x741f5847b0382 0x4841e680cb01fe 0xbf40d984530246 0x1841e2804d007a)) (q (w 0xfec14283e309c6 0x13a413182870506 0xfec1f184e300c2 0xa141418287007a) (w 0xe426740df84c6 0xaf407380da8617 0xa0c1f640db856a 0xa0e01c828681cf))) (q (q (w 0x75c105428784c6 0x13b407341d7841e 0x5240b84287850e 0x53c06e80c501c6) (w 0x98c04280e681c7 0x53e09d81608293 0x7241bd81f70929 0x52422180e683ef)) (q (w 0x13cc05340e784c6 0xbd20a4c0e704c6 0x58c09a82e905da 0x117402682fd02f6) (w 0x98c0a480e700c2 0xda41b383310802 0x184278829d0592 0xeec078818103ce)))) (q (q (q (w 0x9a40f9847f01be 0x98c0a482870132 0x115a15ac0e708be 0x5ec0b1832906ea) (w 0xbf415a845b0276 0x524030845d009a 0xd9215ac0e704c6 0x9a400e82b509ea)) (q (w 0x524143809908be 0xdca15ac0e704c6 0x11a2164c2fd01a2 0x11fc15482c901b6) (w 0x51c0a8818d0202 0x13406f83bb026a 0x18422e82870132 0x524127822304c6))) (q (q (w 0x117c15a822d08b6 0xe0426340db81ce 0xbca0a3c1910656 0xafc17784c706ee) (w 0x51c0b280cb0572 0x9ac0c882fd02f6 0x51c230846882a3 0xeec17e817b02a2)) (q (w 0xaa4133826b01be 0x63c0c58101003a 0xa1c04c804d01b6 0x93c131806108ba) (w 0xad4116845b0292 0xb7a06dc0e708be 0x5ec0b1832b063a 0x4ec111804d05fa))))) (q (q (q (q (w 0x8b422d80db06ca 0x98c0a4806108ba 0x36e073845f056a 0x62a06fc10b04cd) (w 0xa0c06d40e7835a 0x8e413340db84c6 0x12aa0a3c4b3045e 0xa141f341498216)) (q (w 0xa7c16e40db81b6 0xb340fd82d082a3 0xa40168396831f 0xed4012839a83f7) (w 0xb420641fb83f6 0xed403783aa845f 0x1bc1d842638796 0x97a037c3d30772))) (q (q (w 0xa0e17e8273094a 0x482142c12d0631 0xad60c682878026 0xae6173834f02ad) (w 0x1cc0f482170505 0xb261bc82f4857f 0xbf410b81e90895 0x72e24981ca83d3)) (q (w 0xf7a0f4c27303d1 0x2d41d442df842e 0x36423a846a85e7 0x85c22642f580c2) (w 0x9cc1d4431985fa 0x6760ce83c88653 0x6e40de8231095d 0xcae17783a2837b)))) (q (q (q (w 0x632164c2fd0591 0x20c1b2c0a3002a 0xda60d183bc86cf 0xd1426a43738792) (w 0xd5617e8354868b 0x7a21bac0670141 0xdc1b941e9816e 0xbb41c943778146)) (q (w 0xe4e02c848e86f3 0xee21bbc08306ed 0xddc0d2c3c9034a 0x8740dc821e86ef) (w 0x87607882c68373 0x5c210fc0b50749 0xd3c17842b98572 0x7b410542f185ce))) (q (q (w 0xa7c20d838e869f 0x77e0ef82c0871f 0x94612881db0399 0xe6e0918015023d) (w 0x10921d2c0830855 0xf0a1dac26b04ca 0xa2c26a43bb80aa 0xd6614683588517)) (q (w 0xafa122c28d0489 0xc9c09e428d816e 0x97402480570296 0x89414582e105b6) (w 0x118a024c2fd053e 0x15e18c848f0042 0x75a09ec26b04c9 0x85c1d5414b83da)))))) (q (q (q (q (q (w 0x5f40644225872a 0xd74150428b82fe 0xd7c1038245055e 0x12b41a883410686) (w 0x15a103c2fd052a 0x7410d40578386 0xa8616f83a0848b 0xa1a15fc2fd0536)) (q (w 0x124c16042878032 0x15c1f342b7856e 0x2a40ce809900c2 0x6841dc4057842e) (w 0xb0601b84d8842f 0x85c16dc03708e1 0xb8600e8120842f 0xe8416f803d08ea))) (q (q (w 0xb7e10b80bd0422 0xbd41f381c3040d 0x9cc141822303ce 0x32c1468073092e) (w 0x81e0ce80d907e2 0xa360428057014d 0x79c11382f507cd 0x125c14182070446)) (q (w 0xf7c14683ed00e6 0x3641f880a90372 0x73a0dcc3a1033a 0x6410783fd0856) (w 0xdc0dc8121003a 0x6741cd80d90762 0xb7c10b80bd0176 0x67c1de81a10772)))) (q (q (q (w 0x67e0cf83bc8373 0xb5a0e7c2730691 0xaf20c7c2cd031e 0x7c410d41cb8396) (w 0x7760ee8252840f 0x6cc0b9811d0149 0x67c0dc819d035e 0x50415482b6842f)) (q (w 0x1244064817d02de 0x674094812d01b2 0x73a113c19f0372 0x6cc05241cf85fa) (w 0x89c00d821b00c2 0x6740dc819f007a 0xfb403981ce8507 0x86c1d881e703de))) (q (q (w 0x10ac05180a90176 0x89c0ce803d0506 0x15c05141cf833e 0xfc409783a1014e) (w 0x67c0e783df044e 0x15e0cf80370372 0x9241a18351057d 0x1841f380b30386)) (q (w 0x1ec1d88217009a 0xfc40e783df00ae 0xbf4113812f0742 0xee40cf81b9033a) (w 0x65422240578342 0xbc406b82a48167 0x67e0a184bb033b 0x12ea0d0c27b0591))))) (q (q (q (q (w 0x3220dcc4bd01c2 0xbbc1fb41cf827e 0x86e0d982b4842f 0xb32113c0510001) (w 0xada086c18f021a 0x88c09e40e981d2 0x5cc06b81ce827b 0xde417c40d782e2)) (q (w 0x103c1a6837f04ba 0x4ec0b142838812 0x6400e846c82c7 0xad600b8268851b) (w 0xafe1ed80d10781 0xf1a164c02907c1 0x122a166c3bf01e2 0x15c0a742df81b6))) (q (q (w 0xbd602983ba829f 0xfe20ecc22d03b1 0x9420edc1db03c6 0xcdc1fc82b103de) (w 0x11b40ed81bf03f2 0x76e116826508ee 0x60a0f1c1770369 0x3ec211418380ae)) (q (w 0x7e60d383b881f7 0x47e0c48169023d 0x5a60cb80f90845 0x6da128c0db081d) (w 0x56213cc27904ee 0x12640a182f10202 0xac606c839a82b3 0xac418a80d901d1)))) (q (q (q (w 0xbc617a83b681d3 0x48217ec0ff0879 0x3da18ac46501fe 0x1ec09c40f78062) (w 0x86e0d6821a8633 0xc9e0cc80bb06cd 0xb1617d82c504bd 0x58217dc05d0601)) (q (w 0xbea0b0c179019a 0xa41eb42fb80b6 0xd7602b840e8693 0xa6a1bcc4070535) (w 0xeae14b827b044a 0xe7a1dbc0270819 0x4d40c143bb84e2 0xf6e10883108787))) (q (q (w 0xe520c1c13b0305 0xee2055c0ab0162 0xfd21f5c31b012a 0xe5a1f7c3d301e2) (w 0x87a055c0ab09c2 0x2e41ca421f815e 0x9ec1d84395816a 0x2e4057839687f7)) (q (w 0xf64014839e872f 0x106e212848a880f 0xa841c380b90775 0x10a605a83b08847) (w 0x6d2032c06502e1 0x116221ec0bf0262 0x1541c6840b086e 0x103421b84268887)))))))) (q (q (q (q (q (q (q (w 0x9ac2214427871a 0x106410884268887 0x7ec1508378884f 0x9c41f6437983f2) (w 0x2bc221848a8897 0x56615181588887 0x110a07dc19701f5 0x8bc1ec444383f2)) (q (w 0x109c02a80af093e 0x15405781f90886 0x9a4171810a80ab 0x5b4277410b84ce) (w 0xa8c15b84a30452 0x121c0494229845a 0xb8e130806d04d6 0x11ac02681f30216))) (q (q (w 0x9a2085c2290942 0x8f4140426985c6 0x100c0208379017e 0x8fc24681e506f2) (w 0xfe40f580170022 0xba402682b304d2 0x7e40b8816f05d6 0xb41314041845a)) (q (w 0x9f418d80970126 0xaec14b81c706b6 0x7640ed826b02da 0x7e4134801b091a) (w 0x13741c2402d845a 0x5cc24082570566 0x8b4020802d009a 0x6ec11f81cc805b)))) (q (q (q (w 0x5ac235404182ae 0x106116804105d2 0x25e0ab82410919 0x9a2085c22d0215) (w 0xe14026822b0036 0xb601682a508d6 0x4441f3822d0216 0x42e02a80af03f2)) (q (w 0x962020c2290081 0x94c0e3801b0962 0xa940b581d904ae 0x10404b82e505d2) (w 0x15408583e7045a 0x25e02a83e68083 0x30c151828d031d 0x1340f982688217))) (q (q (w 0xb4116810b08d6 0x1040bf8097045a 0x11ba016c0af03f2 0x3740b9804d07b6) (w 0x8ec0ab404180da 0x5ac216846e812f 0x9ac020809705d2 0x7b420e846d0452)) (q (w 0x7241044041845a 0xe1419b8450812f 0x10404b810b854a 0x11541674041845a) (w 0x7b4236828d08de 0x10406180970216 0x44401683e7045a 0xb602a80af03f2))))) (q (q (q (q (w 0x10f2020c425090d 0xacc12b40978336 0x1e41e940c382e6 0x55e22582968217) (w 0x55a0cdc4c904a9 0xb405781f9082e 0x8841278390805b 0x6ee0f884cb041e)) (q (w 0x676062819d0951 0xc4401f81bb0541 0x2240068013084a 0x3940d6819900da) (w 0x6e4222837d018a 0x1341f381590942 0x3ec14584bb02e2 0x5a406440c58286))) (q (q (w 0x67a07dc1430166 0x3ee05980fb02fe 0x4440168143018a 0xb602a80af03f2) (w 0x66a062c41107ed 0x8bc1ef419b8392 0x131425c419f83f2 0x12fc264841f03be)) (q (w 0x7b40a441b98392 0x93c13281568293 0x840368433041a 0x102c204821104d6) (w 0x67c20c848b081a 0x7e41f380af009a 0x85421d41bb80aa 0x7d41ef82770602)))) (q (q (q (w 0x14420b82970536 0x7e4057819f009e 0x100c242823080a3 0x12540e48255046e) (w 0x1541f3802d00a2 0x66c028419f8376 0xf9c016819f0552 0x38a0cdc1bb00aa)) (q (w 0x66c0dd802d0222 0x2ce09f80b281c7 0x24a0cdc0f90319 0x12dc03680890082) (w 0x2cc02680c9012e 0x3240cb84448083 0xaa405982b702da 0x1341bc81f90082))) (q (q (w 0x6a40b584448083 0x12dc06440418082 0x122426980c2812f 0x25c044801b05a2) (w 0x5c40b9813f0202 0x3ac23e80d68187 0xc941f5811900da 0x7ec150829b06b6)) (q (w 0x35e0b980cb03f2 0x43c04481bd05a9 0x4c407c801f08fa 0x30c06b80c9032e) (w 0x31200fc171027e 0x10400f80c382ee 0xb407181f907ce 0x25a00fc0af00aa)))))) (q (q (q (q (q (w 0x2cc0f8837b0026 0x7c1f381b90552 0x7e071802d00aa 0x1060cd806d0815) (w 0x10204bc0dd02e5 0x73c04b8197009a 0x44400f80c30942 0x38c01680af03f2)) (q (w 0xb621f8424803f 0xed40cc80bf0369 0x8341d0824f0266 0x8440368021004a) (w 0x1064245840b081a 0x10a020c17f009a 0x9410583a10022 0xb2008c2110042))) (q (q (w 0x464075818d0332 0x9ac192846f0022 0x106424582ff0422 0x5cc06580e501c2) (w 0x5fc1f380510082 0x15405781f9003e 0x72412a401181c6 0x9620782f6803f)) (q (w 0xee2016c3290799 0x85c0a840118022 0x3ea020c3f707ea 0x122a021c14302b2) (w 0x9ec112405187f6 0x84410682a080ab 0x2ce1ca8050812f 0x108c133826b070d)))) (q (q (q (w 0xe400b82a10832 0x4405d807b0146 0x15c1e9407b8166 0xc6203dc07b0167) (w 0x10a420d40c3817a 0x35e01784ea818b 0x122a017c02f0999 0x2cc06240dd8852)) (q (w 0x1ec05e80c301ae 0x15c028407b8022 0x12d2062c39507a6 0x78400440e180c2) (w 0x682004c03f008a 0x15c1ea83a905de 0xe8a01fc05705e6 0xd241ce40458592))) (q (q (w 0x1162038045068a 0xf741f0804907b1 0xd5412483f30386 0xf8c0f483d68093) (w 0x1241ce83ad07ca 0xdb41968343008a 0x3da022c29706a2 0x15c0c240498256)) (q (w 0x39602b811681c7 0xc42075c057030d 0xa4c11740f78512 0x3ee02b838281f3) (w 0x58a087c0bb0935 0x68c0b0411780ae 0x3e60d380f88257 0x282098c017028d))))) (q (q (q (q (w 0x26407340a18106 0x39e0d8814302e2 0xe82099c1ef028d 0x79c1ef82050052) (w 0x1ec07382a1028e 0x2f41d583510682 0xa600880a90176 0x4cc0e0843902ad)) (q (w 0x1340b681cb057a 0x54053413f8552 0x634080813f014f 0x2a41f381ad0316) (w 0x4fe008807b01ce 0xfc20a3c21705f1 0x4cc01440418082 0x109412280448053))) (q (q (w 0x274014804d02ba 0x63408080510302 0x2a405d80bd035a 0x4403d80e7027e) (w 0x440d6818d014e 0x4403d808300f6 0xe040c881468053 0x10940ab835306ce)) (q (w 0x116014807b0022 0x1f603e819906c9 0x27604381310145 0x1f404e83950089) (w 0x116014807b0022 0x4402280830271 0x672014c02900f6 0x10c25e808306fa)))) (q (q (q (w 0x4408880290286 0x5a4145404380f6 0xa603d80430052 0x10e215801509e9) (w 0x44021809b0749 0x1ec050802900f6 0x46008802900c2 0xa6036835701c9)) (q (w 0x10e05482a10831 0x712022c0ad0771 0x136c15681d3067e 0xa7c1c783b70046) (w 0xfd41f883a107a6 0x10341c6836107ee 0x13441e540238816 0xb4038835904be))) (q (q (w 0x112038c3cd0752 0x5c41f6804d00c2 0x4bc0a081550742 0x1161e982a5050a) (w 0x15c150807907fd 0x1ee1dc83d307da 0x86a008c0110779 0x46c0c4407d81fa)) (q (w 0x4a409681cf02de 0x3d4064409b836a 0x6bc0bf81a9023e 0x354064409d82fa) (w 0x6ac0ca81970736 0x274008807d0136 0xb041dc407d8022 0xe2c18e80408137))))))) (q (q (q (q (q (q (w 0x1f4050c0b3013b 0x2b607f810c814f 0x4d41538011014e 0x2c404b8418814f) (w 0xd1c12483a10382 0x314059809b0812 0x5c40b7804d023a 0x4bc0d983e7014e)) (q (w 0x28204dc07d0022 0x2861538135015a 0x46c0c780b30045 0x1341dc80af0196) (w 0x384050817102de 0x1f4153809b0486 0x4409781290366 0xd1c05984088137))) (q (q (w 0xbac0268223048e 0xf9c14281410572 0xa9404d801100fa 0x102418680448143) (w 0x1f405083d300ae 0x322022c09b0022 0x28609681290282 0x23a053c4d90729)) (q (w 0x29c055808d001a 0x56c20c829504d6 0x88c0e082e9012e 0xd1c21982470492) (w 0x6cc059804d0812 0x32408e8171025e 0x1f404d80a102de 0xf9c008812d0252)))) (q (q (q (w 0x84426582a0801b 0xf4c02b8418811b 0x4740468397011f 0x3407080a102de) (w 0x6cc097809b008a 0x272006c07d0022 0xf4c153831500ae 0x1f4008800d026a)) (q (w 0x2ec21383b8808b 0x2cc05480510086 0x2a4011404387ce 0x15c03e80430486) (w 0x1841dc831507a6 0x340da80110086 0x5c402682a700fa 0x8e022816f0196))) (q (q (w 0xee4059806f0815 0x13401180bf017a 0x2a403e804502e2 0xf4a011c00d036a) (w 0xb84105404380fa 0x11610882a10076 0x10c02b80a90831 0x440068045036a)) (q (w 0x146022808e8087 0x1860a080490191 0x2f41cd80d500ca 0x340da80230086) (w 0x1c41e840658022 0xcb420780570772 0xbac127829706a2 0x3fc14682a5084a))))) (q (q (q (q (w 0x5c403280310242 0x2f41cd80d500c2 0x2a40118043017e 0x1f4008800d036a) (w 0x6ac03e8050801b 0xb6c1cb8011001a 0x4400681ab035a 0x10e03e80b28047)) (q (w 0xc4090800f0011 0x6ac0d6839b01aa 0x260118011001a 0xb5c100826700f5) (w 0x5c04582cf0156 0x3fc17e800b0026 0x13403e84790922 0x6ac09781290366))) (q (q (w 0xa140a082a902a6 0x3a40b782b109f2 0x26004801101b2 0x12402283970831) (w 0x6bc00882db0516 0x2602180090362 0xbc2005c273075d 0x104c08b400d80b2)) (q (w 0xe9c18983be801f 0x3f40924011878e 0xc623280a28047 0x36c02b83c30505) (w 0x34419181188087 0x1cc021404581b6 0x36c13f40438326 0x14606d82968093)))) (q (q (q (w 0x1861f880d10791 0xa6a032c0db0125 0x36c04a406f81b6 0x1ee06d825c80e3) (w 0xa6203ec0db04b5 0x36c14a408b81b6 0x23e06d8248811b 0x91a049c0db0495)) (q (w 0x36c206409581b6 0x26e06d8410812f 0x105204ec0db0671 0x36c17f40a181b6) (w 0x2b606d838c814f 0x1022058c0db0715 0x36c07540bf81b6 0x32606d840a818b))) (q (q (w 0xd7206ac0db0595 0x36c20c40d981b6 0x39606d82c481c3 0x60a073c0db01f5) (w 0x36c01240e981b6 0x3ae06d849c804b 0x2206ec0db01b9 0x36c202400981b6)) (q (w 0x3d61a3808e81b7 0x3617a800d0765 0x22a07dc3170125 0xcea080c21304de) (w 0xcea025c2330096 0x232023c235008e 0x99a086c0bf0866 0x414071411b810e)))))) (q (q (q (q (q (w 0x9d402141058212 0x4261a380be8087 0x2fa08cc3ef0231 0x42c1f640f581ea) (w 0x47617782dc8217 0x252062c13b0189 0x2b421b82df027a 0x36e02b80da823f)) (q (w 0x8e01e81c90045 0x2a4011839307cd 0x57402b83cd06ee 0x11d4108847b0382) (w 0xf404281d68047 0x4941bd80668243 0x57421880a50032 0x1640474129807a))) (q (q (w 0x23c0ee83e6811f 0xcb403d82230686 0x264108808b06a2 0xb405e802300da) (w 0x2a423a80bb0242 0x15c23d81c10252 0xabc0af803e8047 0x15c1e883d5053e)) (q (w 0xa941e7835f09ca 0xd0c04783e70392 0x484016808b06a2 0x2a423a82110176) (w 0x11ec0ae81c10252 0x93c07f80570772 0x72401181250892 0xd441a1808f07ce)))) (q (q (q (w 0x2a405d802d0116 0xf40ae80570252 0x11d4108847b0382 0x19a011c3b90242) (w 0x57401e80fd09ce 0xee423d84470772 0x6c21840238046 0x8c01e82e10366)) (q (w 0x8e1b483df0772 0x8c016c0090791 0x4bc14384308047 0x240d2403f817a) (w 0x8e011809100af 0x45203dc0bd09ad 0x68c022408b8346 0xff40ff820a808b))) (q (q (w 0x38402a82de811f 0x24602983c480ab 0x144037821504f1 0x3f607880e68133) (w 0x22a01ec03d0249 0x754023408b81e2 0x3fe138810c808f 0x6da086c2a3065d)) (q (w 0xb7c070826d042a 0x40605f84330202 0xba208ac17b02c9 0x10ea090c2410472) (w 0xe52094c26d04de 0x214220412d81ae 0x4ce11683f68263 0xfda09cc2e707ed))))) (q (q (q (q (w 0x11b41fb413d8546 0x50616c82a6827f 0xfda0a1c2d90905 0xb64253414789e2) (w 0x54e16c832a82a3 0x1020aac1d907ed 0x10841fb404185b2 0x10e02183f682af)) (q (w 0xfda086c10d07ed 0x13dc22041218242 0x39407140838106 0x1ce03982750326) (w 0x43201bc03708cd 0x841f440e381d2 0x436004815081cb 0x18a084c1090129))) (q (q (w 0x93c18540638012 0x1bc1b5809282a3 0x80c01181088127 0x4261f38223009a) (w 0xa9409c82ed0669 0x1f209cc0ad0802 0x59c1c480d10016 0x2fc1a68139026a)) (q (w 0xef41e480ad0612 0x2e1018023024a 0x130c10884250091 0x7405180bb0016) (w 0x80c01180390036 0x79c0048223009a 0x7bc126824f0286 0x113a005c0630212)))) (q (q (q (w 0x6c05180bd0442 0x93c031800b0072 0x19a005c1f10212 0x2c19e8009049e) (w 0x544033400b80c6 0x18c00580a90012 0x6e01c83028017 0x1aa00ec0590229)) (q (w 0x8e0fa8069008e 0x2e199800b003d 0x10d200fc1ef03ad 0x89a005c00b02ea) (w 0x12c04a4047809e 0x72414883e68093 0x20c02b404b8382 0x13e059800906e6))) (q (q (w 0x13c0534057817e 0x18e02780e080b3 0xb7c10a82fb0251 0x72033c04f01c2) (w 0x192034c04f01a2 0x13c0384065809e 0x1f6027816480e3 0x25a041c04f02cd)) (q (w 0x13c16f4095809e 0x26e027809a812f 0x272053c04f093d 0x13c050409d809e) (w 0x2ce02782508143 0x2c2056c04f0159 0x13c06440b1809e 0x2fe02780f6817b))))))))) (q (q (q (q (q (q (w 0x3aa012c04f0049 0x13c06e40c9809e 0x386027811881bb 0x3d2075c04f023d) (w 0x13c02a40f5809e 0x3de027810080ab 0xdba07fc04f01fd 0x13c00e4101809e)) (q (w 0x13e21280dc803b 0x38206ec0530179 0x6409240e18042 0x2401d81ef06f6) (w 0x42601d81ef03ae 0x88c1f3800d0125 0x8640fe80ab04c2 0x8440e083fd037e))) (q (q (w 0x2404280810416 0x7bc01d810909be 0x340978220801b 0x7bc01d82870416) (w 0x17c07d8306801b 0xec00681d68127 0xcc1cb400d83de 0x382019c01f0072)) (q (w 0x7c00a810d00c2 0x5040a48059064a 0x7bc09f800d077a 0x7bc133800b0012) (w 0x25402f83c88017 0xf9c019801f0042 0xe41dc80090016 0x31c22a400b803e)))) (q (q (q (w 0x23c0ab8121028a 0xb3c1a782070282 0x6400481ef0292 0x5600580890026) (w 0xc3c040806d0021 0x24005808900b2 0x14c00683bd002a 0x87c005806d017a)) (q (w 0x2c04280810772 0x214040821e8023 0x2141dc40158016 0x64c073401f8016) (w 0xef416683a7077e 0xcc02f80bc8067 0x224040806d001a 0xdec1f3801f002a))) (q (q (w 0x2c00981ef0022 0x9ac05f400d8012 0x17c0498223083a 0x84410781c100da) (w 0xf9c00f80150416 0x4c0f7800d06f6 0xefa008c0110016 0xb4c00883a701aa)) (q (w 0x84400a800d059e 0x20400980890416 0x7bc004800b0032 0x3609982648017) (w 0x14403780030045 0x10cc0358065085e 0x14c0578305061a 0xac03b80008007))))) (q (q (q (q (w 0x3dc0238095017a 0x4e0bd809a8023 0xee200ac0090792 0x30c150401f815e) (w 0x30c1dd4023811a 0x7c05c804f0046 0x43a011c0b306a2 0x4b4099807f056a)) (q (w 0x4c00f80230152 0x1f2009c0090792 0x1641d7833101a2 0xfc01783bd06f6) (w 0xd403d817b009a 0x2d4054821f072a 0x8e00980090792 0x4c011801b003d))) (q (q (w 0x7e07680c08027 0x122011c02b09b5 0xd1c0e8800703ea 0x3d405e8095012e) (w 0xc7a003c06300ae 0x20c0bc80d3051e 0x164198813b022e 0xce03383be805f)) (q (w 0xd6079828f0641 0x2f4135806d0019 0x5541f34039812e 0x2f403680ea8077) (w 0x25401180bc807f 0x17402d80008047 0x41c16340018046 0x17c01d404981de)))) (q (q (q (w 0xd4404c403b809a 0x36c1ec80b30046 0x18405383cc80c3 0x6000809880c3) (w 0xf62032c0b306a2 0xf2a032c065014e 0x18403283cd0066 0x441e040338012)) (q (w 0x460048033078a 0xba019c0a70121 0x2f407c802b00ea 0x1f2015c2ab012a) (w 0x4bc09180cb02f6 0x8401383bd0732 0x2b404a80f90612 0x272013c0530056))) (q (q (w 0xf2c09d805302f6 0x9ac2464027804e 0x9c0088133012e 0xf9a015c05f07ce) (w 0x9c015803f0072 0x11c04c40118022 0x2405983510782 0x8c04c40278022)) (q (w 0xf040598351004e 0x460048011077e 0x12c04a80e500c5 0x32c23980248047) (w 0xc2400e817b0096 0xb41f38011015a 0x7dc00b8434803b 0x8c031804d0422)))))) (q (q (q (q (q (w 0x46008801d005a 0xbbc0bd800f0669 0x2bc008400f8122 0x5e02f80ea8023) (w 0x34409381e300f9 0x29c1f6401d8116 0xdc409d80408047 0xf9a012c011015a)) (q (w 0x240128147002e 0x1b4008802d054a 0x2bc01680dd0216 0x7b400083de802f) (w 0x504036801701be 0x600880d906a2 0x1e40008009001d 0x25a000c0090792))) (q (q (w 0x1a006c00d04d6 0x42c00683e700be 0x241e4800100da 0x16c08180348003) (w 0xf2400280e9018a 0x2f402b830d00e2 0x5c16181110002 0x107423540058012)) (q (w 0xbd4099809704d6 0x2400280bd009a 0x1600b80010022 0x2400280330179) (w 0xafc04140018002 0x240a4805301f2 0x2b418483bd002e 0x4ec00881410002)))) (q (q (q (w 0xe240488082800b 0xc241de800900f2 0x1e09d8011015a 0x53c0a6812b003d) (w 0x31402d805d0226 0x1c05e807101d2 0xc341de813b000a 0x4056830900ae)) (q (w 0x840a583de800b 0x1b401d809501f2 0x42c06e400781ba 0xef400b8005000e) (w 0xf4c057802d0002 0x1621280508003 0x1e21880190079 0x412005c00b0045))) (q (q (w 0xee2006c0490052 0xcbc018400f8002 0x5e09d811c8023 0x1a200cc0d70541) (w 0x64031401f8662 0x8c00083b90016 0x2ec06483b08003 0xef2000c001001e)) (q (w 0xb6c1de400b825e 0x8e16083bc8033 0xef2012c0370779 0x4c41de4007800e) (w 0xa600983e6804f 0x162012c0090049 0xa40078025003e 0x3a00fc3f10002))))) (q (q (q (q (w 0x9600080a9004e 0x9e15080ff07d9 0x94013800b0031 0x40548009000e) (w 0x64400e4007801e 0x294036804d01fa 0xc9402280210146 0xfc407880590662)) (q (w 0x7c1fa800707a6 0x1e00080a9001e 0xdd2005c0a10051 0x2a00cc0130152) (w 0x2a410e800d026e 0xd8c02c830f064a 0x1fc00c400b8162 0x10a4000800f0012))) (q (q (w 0x6c007400d8002 0xe7c0a980428037 0x130403680e2803b 0x2dc0c982f9003a) (w 0xdfc00d83b1084a 0x1c00080a90166 0xfd400683d3001e 0xec403983ec803b)) (q (w 0xc3c1a5801b003f 0x2cc02c80b106fe 0x6e00e800d07a6 0x4414e80170279) (w 0x405480ad06e2 0xfd41e9800f000e 0x72c14e800a8023 0x40406580cf019a)))) (q (q (q (w 0x2a401184d90042 0xf4c00780070026 0x6c0088059064a 0xdfc1e9801f0002) (w 0xd2c02c830f0166 0xb400680110162 0x2003c0870003 0x46c000400b864e)) (q (w 0x3600380188003 0xf240bd800300ad 0x27a001c3b90012 0x2c02a80eb009a) (w 0x3e001800707ce 0x1c09983b500a1 0xd44001800b000a 0x3a002c0150166))) (q (w 0x9ac212800103de 0xc0058005012e 0x4004800c8003 0x2c02740018006) (w 0x10006 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2546825 : (runProg 5 (evenMask 217) (s2546825,get4 s2546825 0) p2546825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h48 h55 h56 h59 h61 h69 h76 h95 h96 h97 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3936 u56 56) u76 76) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u60 := (R (R (R Z4163 u56 56) u120 120) u124 124)
  have u62 := (R (R (R Z4164 u56 56) u120 120) u126 126)
  have u44 := (R u60 (R u48 (R u12 Z2242 12) 48) 60)
  have good : Claims4 f s2546825 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R u98 Z1948 98),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨(R u69 Z653 69),(R (R Z2381 u112 112) u126 126),(R u69 Z653 69),(R u69 Z653 69)⟩,⟨(R u69 Z1069 69),Z3317,(R u69 Z1069 69),(R u69 Z1069 69)⟩,⟨Z1447,Z3874,Z1447,Z1447⟩⟩,⟨⟨Z300,(R (R Z2063 u112 112) u120 120),Z300,Z300⟩,⟨(R (R Z773 u95 95) u111 111),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1179 u95 95) u119 119),Z3524,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u63 Z1569 63),(R (R Z3914 u56 56) u120 120),(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩,⟨⟨Z401,(R u98 Z2160 98),Z401,Z401⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R Z2699 u114 114) u120 120) u124 124),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1265,Z3680,Z1265,Z1265⟩,⟨Z1746,Z4038,Z1746,Z1746⟩⟩,⟨⟨Z557,(R (R Z2323 u111 111) u125 125),Z557,Z557⟩,⟨(R u82 Z997 82),(R (R Z2938 u59 59) u61 61),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R Z1363 u59 59),Z3787,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u98 Z1838 98),Z4111,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R (R Z2005 u111 111) u119 119),(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,⟨(R u69 Z664 69),(R u63 (R u48 Z2392 48) 63),(R u69 Z664 69),(R u69 Z664 69)⟩,⟨(R u18 Z1094 18),Z3333,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3881,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z310,Z2093,Z310,Z310⟩,⟨Z777,(R (R (R Z2539 u81 81) u97 97) u114 114),Z777,Z777⟩,⟨(R u96 Z1210 96),Z3572,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z3945,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z2195 u44 44) u59 59),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2726 u55 55) u61 61),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1286 u73 73) u81 81),Z3733,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨Z1789,(R (R Z4046 u56 56) u120 120),Z1789,Z1789⟩⟩,⟨⟨(R (R u12 Z588 12) u44 44),(R (R Z2328 u111 111) u125 125),(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨(R u82 Z1009 82),(R (R Z2961 u123 123) u125 125),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1369,Z3809,Z1369,Z1369⟩,⟨Z1866,Z4127,Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z2011,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,⟨Z724,(R u63 Z2401 63),Z724,Z724⟩,⟨Z1129,Z3341,Z1129,Z1129⟩,⟨Z1500,Z3885,Z1500,Z1500⟩⟩,⟨⟨(R u69 Z329 69),(R (R Z2115 u73 73) u97 97),(R u69 Z329 69),(R u69 Z329 69)⟩,⟨(R u48 Z786 48),Z2623,(R u48 Z786 48),(R u48 Z786 48)⟩,⟨(R u96 Z1222 96),Z3579,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z3957 u56 56) u120 120),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z2217 u111 111) u123 123),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z935,(R (R Z2752 u119 119) u125 125),Z935,Z935⟩,⟨(R u82 Z1319 82),Z3758,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u34 Z1800 34),Z4060,(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩,⟨⟨Z622,(R u62 (R u48 Z2332 48) 62),Z622,Z622⟩,⟨Z1038,(R (R (R Z3017 u114 114) u124 124) u126 126),Z1038,Z1038⟩,⟨(R (R Z1390 u95 95) u123 123),Z3837,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u69 Z1894 69),(R (R Z4154 u56 56) u120 120),(R u69 Z1894 69),(R u69 Z1894 69)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z2041,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,⟨Z751,(R (R u48 Z2459 48) u64 64),Z751,Z751⟩,⟨(R Z1155 u55 55),Z3465,(R Z1155 u55 55),(R Z1155 u55 55)⟩,⟨(R u96 Z1529 96),Z3902,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨(R u69 Z341 69),(R u98 Z2148 98),(R u69 Z341 69),(R u69 Z341 69)⟩,⟨(R u48 (R u12 Z795 12) 48),(R Z2644 u123 123),(R u48 (R u12 Z795 12) 48),(R u48 (R u12 Z795 12) 48)⟩,⟨Z1247,Z3620,Z1247,Z1247⟩,⟨(R u98 Z1735 98),(R (R Z3977 u56 56) u120 120),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u12 Z522 12),(R (R (R Z2275 u76 76) u112 112) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z961,Z2912,Z961,Z961⟩,⟨(R u82 Z1332 82),Z3763,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1827 98),Z4104,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z634,(R u62 (R u48 Z2343 48) 62),Z634,Z634⟩,⟨(R u69 Z1057 69),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u69 Z1057 69),(R u69 Z1057 69)⟩,⟨(R u60 Z1403 60),Z3860,(R u60 Z1403 60),(R u60 Z1403 60)⟩,(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z1958,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u69 Z658 69),(R u63 (R u48 Z2385 48) 63),(R u69 Z658 69),(R u69 Z658 69)⟩,⟨(R u18 Z1081 18),Z3318,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R Z1470 u61 61),Z3875,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨Z305,Z2064,Z305,Z305⟩,⟨(R (R Z774 u95 95) u111 111),Z2525,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1180 u95 95) u119 119),Z3540,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u63 Z1571 63),Z3915,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨Z402,Z2170,Z402,Z402⟩,⟨(R u82 Z906 82),Z2700,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1274,Z3716,Z1274,Z1274⟩,⟨Z1763,Z4039,Z1763,Z1763⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u76 76),(R Z2324 u111 111),(R (R (R Z559 u67 67) u73 73) u76 76),(R (R (R Z559 u67 67) u73 73) u76 76)⟩,⟨(R u82 Z998 82),Z2958,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z1364 u59 59),Z3789,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R u98 Z1839 98),Z4114,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R (R Z2008 u111 111) u119 119),(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨Z718,(R u63 Z2394 63),Z718,Z718⟩,⟨(R u82 Z1109 82),Z3335,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3882,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z318,Z2096,Z318,Z318⟩,⟨(R u48 Z781 48),Z2594,(R u48 Z781 48),(R u48 Z781 48)⟩,⟨Z1211,Z3574,Z1211,Z1211⟩,⟨(R u128 (R u96 Z1647 96) 128),Z3949,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩⟩,⟨⟨(R u1 Z424 1),(R Z2196 u59 59),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z917,(R (R Z2747 u119 119) u125 125),Z917,Z917⟩,⟨(R u18 Z1297 18),Z3735,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R Z1794 u67 67) u97 97),Z4053,(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩⟩,⟨⟨(R (R u12 Z590 12) u44 44),Z2329,(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨Z1023,(R (R Z2964 u123 123) u125 125),Z1023,Z1023⟩,⟨Z1370,Z3830,Z1370,Z1370⟩,⟨(R u69 Z1887 69),Z4128,(R u69 Z1887 69),(R u69 Z1887 69)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u48 Z2013 48),(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨Z747,(R u63 Z2402 63),Z747,Z747⟩,⟨Z1141,Z3437,Z1141,Z1141⟩,⟨(R u62 Z1510 62),Z3886,(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩,⟨⟨(R u69 Z330 69),(R u34 Z2122 34),(R u69 Z330 69),(R u69 Z330 69)⟩,⟨(R u12 Z788 12),Z2636,(R u12 Z788 12),(R u12 Z788 12)⟩,⟨(R u96 Z1225 96),Z3591,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z3964,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z2219 u111 111) u123 123),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R Z940 u17 17),Z2753,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u82 Z1322 82),Z3759,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u34 Z1802 34),(R (R Z4061 u56 56) u120 120),(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨Z628,(R u48 Z2333 48),Z628,Z628⟩,⟨(R (R Z1046 u5 5) u17 17),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R (R Z1046 u5 5) u17 17),(R (R Z1046 u5 5) u17 17)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3841,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u69 Z1898 69),Z4155,(R u69 Z1898 69),(R u69 Z1898 69)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z2044,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,⟨Z752,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z752,Z752⟩,⟨Z1156,Z3467,Z1156,Z1156⟩,⟨(R u96 Z1540 96),Z3906,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨(R u69 Z342 69),(R u98 Z2151 98),(R u69 Z342 69),(R u69 Z342 69)⟩,⟨(R u96 Z806 96),(R (R Z2645 u119 119) u123 123),(R u96 Z806 96),(R u96 Z806 96)⟩,⟨Z1248,Z3632,Z1248,Z1248⟩,⟨(R u98 Z1736 98),Z4022,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z524,(R Z2297 u61 61),Z524,Z524⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2933 u59 59) u61 61),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u82 Z1334 82),Z3764,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u98 Z1828 98),Z4108,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u69 Z646 69),(R u62 (R u48 Z2345 48) 62),(R u69 Z646 69),(R u69 Z646 69)⟩,⟨Z1058,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z1058,Z1058⟩,⟨(R u60 (R u12 Z1404 12) 60),Z3861,(R u60 (R u12 Z1404 12) 60),(R u60 (R u12 Z1404 12) 60)⟩,(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z1982 u55 55),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u69 Z659 69),(R u63 (R u48 Z2388 48) 63),(R u69 Z659 69),(R u69 Z659 69)⟩,⟨(R u18 Z1083 18),Z3325,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R Z1471 u61 61),Z3878,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨Z308,Z2076,Z308,Z308⟩,⟨(R (R Z775 u95 95) u111 111),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3543,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u63 Z1572 63),Z3940,(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩,⟨⟨Z403,(R (R Z2191 u44 44) u59 59),Z403,Z403⟩,⟨(R u82 Z907 82),Z2710,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R Z1282 u73 73) u81 81),Z3719,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R Z1768 u33 33),Z4040,(R Z1768 u33 33),(R Z1768 u33 33)⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u76 76),(R (R Z2325 u111 111) u125 125),(R (R (R Z560 u67 67) u73 73) u76 76),(R (R (R Z560 u67 67) u73 73) u76 76)⟩,⟨(R u82 Z999 82),(R (R Z2959 u123 123) u125 125),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z1366 u59 59),Z3803,(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨(R u98 Z1840 98),Z4119,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R (R Z2009 u111 111) u119 119),(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨Z720,(R u63 Z2396 63),Z720,Z720⟩,⟨(R u82 Z1115 82),Z3337,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3883,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z320,Z2102,Z320,Z320⟩,⟨(R u12 Z782 12),(R (R Z2616 u55 55) u59 59),(R u12 Z782 12),(R u12 Z782 12)⟩,⟨(R u96 Z1213 96),Z3575,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z3950,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩⟩,⟨⟨Z512,Z2200,Z512,Z512⟩,⟨Z922,(R (R Z2748 u119 119) u125 125),Z922,Z922⟩,⟨(R u18 Z1299 18),Z3739,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R (R Z1795 u67 67) u97 97),Z4055,(R (R Z1795 u67 67) u97 97),(R (R Z1795 u67 67) u97 97)⟩⟩,⟨⟨Z618,(R u48 Z2330 48),Z618,Z618⟩,⟨Z1025,Z2965,Z1025,Z1025⟩,⟨Z1381,Z3833,Z1381,Z1381⟩,⟨Z1892,(R (R Z4129 u56 56) u120 120),Z1892,Z1892⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R u48 Z2016 48),(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,⟨Z748,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z748,Z748⟩,⟨(R Z1151 u55 55),Z3460,(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R u96 Z1527 96),Z3896,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨Z335,(R u34 Z2135 34),Z335,Z335⟩,⟨(R u48 (R u12 Z790 12) 48),(R (R Z2641 u119 119) u123 123),(R u48 (R u12 Z790 12) 48),(R u48 (R u12 Z790 12) 48)⟩,⟨Z1235,Z3596,Z1235,Z1235⟩,⟨(R u96 (R Z1653 u95 95) 96),Z3969,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z2221 u111 111) u123 123),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z948,(R (R (R Z2800 u114 114) u120 120) u126 126),Z948,Z948⟩,⟨(R u82 Z1323 82),Z3760,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u34 Z1812 34),Z4062,(R u34 Z1812 34),(R u34 Z1812 34)⟩⟩,⟨⟨Z630,(R u62 Z2339 62),Z630,Z630⟩,⟨Z1051,(R (R u60 (R (R Z3094 u44 44) u59 59) 60) u64 64),Z1051,Z1051⟩,⟨(R (R Z1393 u95 95) u123 123),Z3858,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u34 Z1916 34),(R (R Z4158 u56 56) u120 120),(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R (R Z2061 u112 112) u120 120),(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,⟨Z755,Z2488,Z755,Z755⟩,⟨Z1161,Z3488,Z1161,Z1161⟩,⟨(R u63 Z1566 63),Z3907,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨Z346,(R u98 Z2154 98),Z346,Z346⟩,⟨(R u96 Z811 96),(R (R Z2646 u119 119) u123 123),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R Z1256 u17 17),Z3641,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u98 Z1739 98),(R (R Z4030 u56 56) u120 120),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z529,(R Z2299 u61 61),Z529,Z529⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2934 u59 59) u61 61),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨Z1341,Z3774,Z1341,Z1341⟩,⟨(R u98 Z1836 98),Z4109,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z647,Z2362,Z647,Z647⟩,⟨(R u69 Z1063 69),(R u63 Z3246 63),(R u69 Z1063 69),(R u69 Z1063 69)⟩,⟨(R u96 Z1421 96),Z3866,(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R u98 Z1942 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z1983 u55 55),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z660,(R u63 (R u48 Z2390 48) 63),Z660,Z660⟩,⟨(R u18 Z1089 18),Z3327,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R Z1473 u61 61),Z3880,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨Z309,Z2077,Z309,Z309⟩,⟨(R (R Z776 u95 95) u111 111),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1182,Z3560,Z1182,Z1182⟩,⟨(R u63 Z1573 63),Z3944,(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z2193 u44 44) u59 59),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u82 Z910 82),(R (R Z2722 u55 55) u61 61),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1285 u73 73) u81 81),Z3722,(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨Z1780,Z4045,Z1780,Z1780⟩⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u76 76),(R (R Z2326 u111 111) u125 125),(R (R (R Z562 u67 67) u73 73) u76 76),(R (R (R Z562 u67 67) u73 73) u76 76)⟩,⟨(R u82 Z1000 82),(R (R Z2960 u123 123) u125 125),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z1367 u59 59),Z3805,(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z1852,(R (R Z4120 u56 56) u120 120),Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R (R Z2010 u111 111) u119 119),(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,⟨Z723,(R u63 Z2398 63),Z723,Z723⟩,⟨Z1126,Z3339,Z1126,Z1126⟩,⟨(R (R Z1499 u95 95) u125 125),Z3884,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u69 Z328 69),(R (R Z2114 u73 73) u97 97),(R u69 Z328 69),(R u69 Z328 69)⟩,⟨(R u48 (R u12 Z784 12) 48),(R (R Z2620 u55 55) u59 59),(R u48 (R u12 Z784 12) 48),(R u48 (R u12 Z784 12) 48)⟩,⟨(R u96 Z1216 96),Z3577,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z3955,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩⟩,⟨⟨(R u12 Z513 12),Z2211,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z934,(R (R Z2750 u119 119) u125 125),Z934,Z934⟩,⟨(R u82 Z1316 82),Z3756,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R Z1796 u67 67) u97 97),Z4059,(R (R Z1796 u67 67) u97 97),(R (R Z1796 u67 67) u97 97)⟩⟩,⟨⟨Z621,(R u48 Z2331 48),Z621,Z621⟩,⟨Z1032,(R u62 (R u60 Z2966 60) 62),Z1032,Z1032⟩,⟨(R (R Z1389 u95 95) u123 123),Z3835,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u69 Z1893 69),Z4130,(R u69 Z1893 69),(R u69 Z1893 69)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R u48 Z2020 48),(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,⟨Z749,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z749,Z749⟩,⟨(R Z1153 u55 55),Z3463,(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨(R u96 Z1528 96),Z3897,(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩,⟨⟨(R u69 Z340 69),(R u98 Z2145 98),(R u69 Z340 69),(R u69 Z340 69)⟩,⟨(R u48 Z792 48),(R (R Z2642 u119 119) u123 123),(R u48 Z792 48),(R u48 Z792 48)⟩,⟨Z1236,Z3613,Z1236,Z1236⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3970,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u12 Z521 12),(R (R Z2222 u111 111) u123 123),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z952,(R (R (R Z2805 u114 114) u120 120) u126 126),Z952,Z952⟩,⟨(R u82 Z1329 82),Z3762,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1826 98),Z4103,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z631,(R u62 (R u48 Z2341 48) 62),Z631,Z631⟩,⟨(R u69 Z1052 69),(R (R u60 (R (R Z3096 u44 44) u59 59) 60) u64 64),(R u69 Z1052 69),(R u69 Z1052 69)⟩,⟨Z1394,Z3859,Z1394,Z1394⟩,⟨(R u98 Z1932 98),(R (R Z4162 u56 56) u120 120),(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨(R u69 Z276 69),(R (R Z2062 u112 112) u120 120),(R u69 Z276 69),(R u69 Z276 69)⟩,⟨(R Z771 u95 95),Z2499,(R Z771 u95 95),(R Z771 u95 95)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3505,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u63 Z1568 63),Z3908,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨Z400,(R u98 Z2157 98),Z400,Z400⟩,⟨(R u96 Z817 96),Z2647,(R u96 Z817 96),(R u96 Z817 96)⟩,⟨Z1262,Z3651,Z1262,Z1262⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z4034,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z531,(R Z2300 u61 61),Z531,Z531⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2935 u59 59) u61 61),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨Z1346,Z3784,Z1346,Z1346⟩,⟨(R u98 Z1837 98),(R (R Z4110 u56 56) u120 120),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z648,Z2364,Z648,Z648⟩,⟨(R u69 Z1065 69),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R u69 Z1065 69),(R u69 Z1065 69)⟩,⟨(R u96 Z1425 96),Z3873,(R u96 Z1425 96),(R u96 Z1425 96)⟩,(R u98 Z1943 98)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2546825 ok2546825)
