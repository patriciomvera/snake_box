import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 837769598330101906) (lf 121510733455517) (lf 3162467)) (node (lf 14161240211) (lf 8389107765) (lf 1630362445917470762) (lf 136349643374616)) (node (lf 120407194820755) (lf 120410416455883) (lf 68727597867061) (lf 136354877866086)) (node (lf 12416524425) (lf 133605361344659) (lf 3359007) (lf 12416524425))) (node (node (lf 11208417415) (lf 170427993702438) (lf 6375989279) (lf 3375473)) (node (lf 30238650327047) (lf 4094042145) (lf 13429788193594314162220) (lf 117658348077086)) (node (lf 18144022421519) (lf 7315529805) (lf 2039929) (lf 18144022421519)) (node (lf 3288703019) (lf 1761367) (lf 3162419) (lf 3288703019))) (node (node (lf 13624369291) (lf 136901614297257) (lf 1892455) (lf 3391869)) (node (lf 118209782210711) (lf 56630687883271) (lf 13577380161132188991536) (lf 138550679928886)) (node (lf 2214846489) (lf 936862535504150670) (lf 14020102025498824900668) (lf 2214846489)) (node (lf 3288653839) (lf 14430027926) (lf 3350935) (lf 3288653839))) (node (node (lf 86871016292486) (lf 1414162721943142426) (lf 66528037642313) (lf 1785946)) (node (lf 32437673631771) (lf 5973286983) (lf 134706483716307) (lf 138552290541646)) (node (lf 6912663591) (lf 50033618231379) (lf 1056881) (lf 6912663591)) (node (lf 32439284441139) (lf 120960977617098) (lf 3457359) (lf 32439284441139)))) (node (node (node (lf 9799024774) (lf 4094074931) (lf 14832803997) (lf 3424615)) (node (lf 954862087250813074) (lf 139100906021045) (lf 130307900334251) (lf 102265050841116)) (node (lf 120409073868939) (lf 120410282221707) (lf 136905641320629) (lf 136355146301546)) (node (lf 3959791659) (lf 1744981) (lf 3490079) (lf 3959791659))) (node (node (lf 109962438189190) (lf 12416639155) (lf 1802400) (lf 3391859)) (node (lf 87421443301523) (lf 175930450772000) (lf 139104127639757) (lf 131951999451166)) (node (lf 10551960966121102950414) (lf 15906480331) (lf 1693423836756607064) (lf 10551960966121102950414)) (node (lf 7315365933) (lf 52232775720983) (lf 3408183) (lf 7315365933))) (node (node (lf 112160656171146) (lf 833265998702641304) (lf 1612345298024710182) (lf 3408255)) (node (lf 7896026205551489900690) (lf 113812943986823) (lf 132507057856721) (lf 126456320278586)) (node (lf 10805813401) (lf 1712209) (lf 139104597410012) (lf 10805813401)) (node (lf 166029477330958) (lf 66526426882073) (lf 3473729) (lf 166029477330958))) (node (node (lf 3422740499) (lf 12550824091) (lf 132506789404873) (lf 1982578)) (node (lf 32437673615379) (lf 14027399367) (lf 134156727894226) (lf 131955757547606)) (node (lf 127005875314855) (lf 50033618214931) (lf 3260675) (lf 127005875314855)) (node (lf 32439284424723) (lf 120410617757850) (lf 3342675) (lf 32439284424723)))) (node (node (node (lf 4764852231) (lf 12685090997) (lf 139103053717661) (lf 3391851)) (node (lf 17044108140551) (lf 139100905906333) (lf 129758144315562) (lf 126454307012636)) (node (lf 51129505521691) (lf 129207314768011) (lf 139104933028053) (lf 138554572243056)) (node (lf 7181000715) (lf 7852499029) (lf 3309861) (lf 7181000715))) (node (node (lf 5033287691) (lf 12416639127) (lf 63229100089443) (lf 3252619)) (node (lf 100615985504407) (lf 1745101) (lf 139104127393965) (lf 102266795671606)) (node (lf 10805829787) (lf 1695823) (lf 136905574121656) (lf 10805829787)) (node (lf 12685025453) (lf 12617996333166656897094) (lf 3522871) (lf 12685025453))) (node (node (lf 43432789794827) (lf 1531963) (lf 127558852821158) (lf 3539327)) (node (lf 101715631349911) (lf 127008023109831) (lf 132506722107568) (lf 138550948364346)) (node (lf 1482921) (lf 132505178595533) (lf 1139544861982818492) (lf 1482921)) (node (lf 401449) (lf 51133398278219) (lf 3178821) (lf 401449))) (node (node (lf 5570453523) (lf 4094124085) (lf 136905372803273) (lf 100065759117336)) (node (lf 50031738740763) (lf 15638012041) (lf 1099011914909499570) (lf 126458467762266)) (node (lf 126455112851590) (lf 133605092925651) (lf 3350935) (lf 126455112851590)) (node (lf 11289668611578937106450) (lf 68725718605853) (lf 3359067) (lf 11289668611578937106450)))) (node (node (node (lf 11208302727) (lf 16443220149) (lf 6376087631) (lf 3244397)) (node (lf 47832447000599) (lf 1532087) (lf 62129722712109) (lf 138548935098396)) (node (lf 121508719763613) (lf 1053962173263995018) (lf 1135043461982863540) (lf 121508719763613)) (node (lf 129205167022219) (lf 16443482325) (lf 3359023) (lf 129205167022219))) (node (node (lf 10403045515) (lf 12282290327) (lf 133606435250403) (lf 3449251)) (node (lf 118209782161559) (lf 56630151028807) (lf 1135039063399170220) (lf 126456051843126)) (node (lf 720663361889681550) (lf 12322848423588720590862) (lf 2072701) (lf 720663361889681550)) (node (lf 15906218125) (lf 118211661586583) (lf 3473723) (lf 15906218125))) (node (node (lf 5301723143) (lf 32439015923739) (lf 66528037642343) (lf 1490998)) (node (lf 828746454143238280) (lf 963883583378350214) (lf 1666395641519816786) (lf 128656685744206)) (node (lf 3691323431) (lf 16174948557) (lf 8658067569) (lf 3691323431)) (node (lf 11879678120) (lf 12765570287405265141786) (lf 3342661) (lf 11879678120))) (node (node (lf 10403111059) (lf 68723570860085) (lf 1117020816129196200) (lf 119856968712216)) (node (lf 120407194837147) (lf 58829979639883) (lf 66528306159669) (lf 138553095848026)) (node (lf 12416524455) (lf 133604958691475) (lf 3514795) (lf 12416524455)) (node (lf 133603213615283) (lf 14832853197) (lf 3539291) (lf 133603213615283))))) (node (node (node (node (lf 1138823) (lf 1089971177462849682) (lf 139103053766861) (lf 3309923)) (node (lf 14161436819) (lf 8389107757) (lf 1630362445917274154) (lf 138548666662936)) (node (lf 120407194820747) (lf 129206509478091) (lf 13724936103172250435636) (lf 138553901154406)) (node (lf 15637881001) (lf 981902380739747986) (lf 3408159) (lf 15637881001))) (node (node (lf 13355901063) (lf 170427993702422) (lf 14832771233) (lf 3457393)) (node (lf 47830836371463) (lf 175930450870320) (lf 139104396091627) (lf 119857371365406)) (node (lf 17044242358287) (lf 7315628109) (lf 66528306077785) (lf 17044242358287)) (node (lf 4094009387) (lf 52232775721043) (lf 3277107) (lf 4094009387))) (node (node (lf 13624500363) (lf 136901614297241) (lf 1612345848116297798) (lf 3416479)) (node (lf 118209782145159) (lf 12027736546106405347334) (lf 13577312604388730732592) (lf 113262180548666)) (node (lf 2214830105) (lf 114363102478478) (lf 14020102025498824769596) (lf 2214830105)) (node (lf 2886000655) (lf 118211594469526) (lf 3375425) (lf 2886000655))) (node (node (lf 113259295359110) (lf 12685107379) (lf 66528037642281) (lf 1884262)) (node (lf 50029859676187) (lf 7047028807) (lf 134706483716275) (lf 119861129461846)) (node (lf 6912532487) (lf 63227757764691) (lf 3162371) (lf 6912532487)) (node (lf 63225610018867) (lf 990912328639266970) (lf 3490127) (lf 63225610018867)))) (node (node (node (lf 1105927) (lf 12416622771) (lf 16980353229) (lf 3457383)) (node (lf 954862087519248530) (lf 103916399599773) (lf 130307900137643) (lf 113260167282716)) (node (lf 6862900449933387776138) (lf 129207314800843) (lf 139104664576213) (lf 138554169589866)) (node (lf 7181017131) (lf 6241820755) (lf 3522847) (lf 7181017131))) (node (node (lf 1138699) (lf 101717107957927) (lf 14765654176) (lf 3424627)) (node (lf 100615582834835) (lf 178126521466952) (lf 139104127639725) (lf 133051511095326)) (node (lf 10551960965571011592206) (lf 14832771277) (lf 1693423836756508760) (lf 10551960965571011592206)) (node (lf 11879686315) (lf 48934106488855) (lf 3424567) (lf 11879686315))) (node (node (lf 112161730035853) (lf 1116994424628740264) (lf 128108608643271) (lf 3441023)) (node (lf 7896026202252887867526) (lf 127008023060679) (lf 132506990739664) (lf 128655343566906)) (node (lf 88521290514584) (lf 62127843434573) (lf 139104597409980) (lf 88521290514584)) (node (lf 166029074677774) (lf 12691900403601361141784) (lf 3506497) (lf 166029074677774))) (node (node (lf 5570224147) (lf 12550758555) (lf 132506789404841) (lf 2031736)) (node (lf 50029859659795) (lf 15638012103) (lf 134156727894194) (lf 133055269191766)) (node (lf 127004935774343) (lf 63227757748243) (lf 3285391) (lf 127004935774343)) (node (lf 63225878470707) (lf 1810525) (lf 3424599) (lf 63225878470707)))) (node (node (node (lf 2617434119) (lf 12416622741) (lf 139103053652125) (lf 3441003)) (node (lf 30238650343447) (lf 851282596235411612) (lf 129207784521898) (lf 128653330300956)) (node (lf 121506840682651) (lf 1053962173398221003) (lf 139104933028021) (lf 136355683172466)) (node (lf 10994736881380184383498) (lf 14832804051) (lf 3326245) (lf 10994736881380184383498))) (node (node (lf 2885902347) (lf 12282388647) (lf 194620672491619) (lf 3375481)) (node (lf 118208171548823) (lf 14228750536) (lf 1135039063399416012) (lf 113261912113206)) (node (lf 88521357582479) (lf 43435743043599) (lf 16712106168) (lf 88521357582479)) (node (lf 11879686285) (lf 12617996333166656897046) (lf 3359035) (lf 11879686285))) (node (node (lf 5301723147) (lf 33539064487979) (lf 127558852591782) (lf 1245208)) (node (lf 101715631349897) (lf 118211393151111) (lf 1990771) (lf 117661569302606)) (node (lf 1482925) (lf 14027448521) (lf 1056863) (lf 1482925)) (node (lf 925745) (lf 12765570287955625001034) (lf 3195205) (lf 925745))) (node (node (lf 10134659219) (lf 4094124077) (lf 136905372803241) (lf 102264782405656)) (node (lf 50031738707987) (lf 1044949476249747592) (lf 133605831098546) (lf 128657491050586)) (node (lf 1384489) (lf 118211795902611) (lf 3416479) (lf 1384489)) (node (lf 11289920813158069854226) (lf 68725718556701) (lf 3391835) (lf 11289920813158069854226)))) (node (node (node (lf 10134610055) (lf 16443154581) (lf 6376087583) (lf 3309933)) (node (lf 30238650327059) (lf 1532063) (lf 68727060930637) (lf 100066161770526)) (node (lf 8117414155484147122316) (lf 6241755211) (lf 1117027414004367540) (lf 8117414155484147122316)) (node (lf 102266125508746) (lf 14832803989) (lf 3457327) (lf 102266125508746))) (node (node (lf 11476787339) (lf 828762948696850582) (lf 15705358563) (lf 3187075)) (node (lf 118208171532435) (lf 56630687899719) (lf 1974385) (lf 128655075131446)) (node (lf 1318945) (lf 12322848423038629232654) (lf 68727329366109) (lf 1318945)) (node (lf 8707709976289488486540) (lf 14430126278) (lf 3506491) (lf 8707709976289488486540))) (node (node (lf 5301854223) (lf 1414163272303001642) (lf 62129454243881) (lf 1523770)) (node (lf 828750302635278472) (lf 1035941177416278150) (lf 1666395641519816754) (lf 131955220676686)) (node (lf 6912548903) (lf 16174948553) (lf 1056893) (lf 6912548903)) (node (lf 16107577516) (lf 121510733439179) (lf 3211591) (lf 16107577516))) (node (node (lf 12013723795) (lf 68723570860077) (lf 1117024664621220008) (lf 126454038577176)) (node (lf 120407060603027) (lf 50033081278475) (lf 68727329415253) (lf 128658296356966)) (node (lf 15637749927) (lf 133605361377491) (lf 3547567) (lf 15637749927)) (node (lf 133603213631667) (lf 16980353243) (lf 3178845) (lf 133603213631667))))) (node (node (node (node (lf 1204359) (lf 1089973376486105234) (lf 121510733389981) (lf 3342691)) (node (lf 86321931657363) (lf 8389107741) (lf 1630361895557480490) (lf 86871887822876)) (node (lf 120409073901723) (lf 113813212455051) (lf 139104933028083) (lf 131957099724906)) (node (lf 15637749897) (lf 1089988771796639890) (lf 3440927) (lf 15637749897))) (node (node (lf 13356032135) (lf 170427993604118) (lf 1802448) (lf 3482023)) (node (lf 47832447049751) (lf 175930450870304) (lf 132507057873101) (lf 126454441230366)) (node (lf 10551960966121102983190) (lf 14027432139) (lf 13872528070710125199448) (lf 10551960966121102983190)) (node (lf 7315234859) (lf 48934106587207) (lf 3309875) (lf 7315234859))) (node (node (lf 7453250302387237781643) (lf 136901614280857) (lf 1612345848116297766) (lf 3359103)) (node (lf 6715326495144419672198) (lf 118211393167559) (lf 13577380161132188794928) (lf 117660227125306)) (node (lf 10805829789) (lf 114363102445710) (lf 14020102025498287898684) (lf 10805829789)) (node (lf 166029477363750) (lf 66526426882133) (lf 3408193) (lf 166029477363750))) (node (node (lf 113260302033034) (lf 103916399648923) (lf 13282160193960348811304) (lf 1917034)) (node (lf 32437539397643) (lf 7047094345) (lf 134706483585203) (lf 126458199326806)) (node (lf 56628540137479) (lf 63227623530515) (lf 3187075) (lf 56628540137479)) (node (lf 63225878454323) (lf 120960977617050) (lf 3244369) (lf 63225878454323)))) (node (node (node (lf 1543626759) (lf 12685058227) (lf 14832738461) (lf 3342697)) (node (lf 1237015) (lf 139100906021037) (lf 129758144512202) (lf 117658213859356)) (node (lf 8043492070650799079562) (lf 120410416439435) (lf 139104664576181) (lf 133057014022256)) (node (lf 3959775243) (lf 7852433491) (lf 3178789) (lf 3959775243))) (node (node (lf 1812062219) (lf 101717107957911) (lf 1704096) (lf 3539315)) (node (lf 118207768879251) (lf 1679561) (lf 139104396091597) (lf 136350046027806)) (node (lf 88521357615255) (lf 15906513101) (lf 136905641238713) (lf 88521357615255)) (node (lf 12684992683) (lf 52232641470487) (lf 3473719) (lf 12684992683))) (node (node (lf 1171471) (lf 1116994424628740248) (lf 127008828350631) (lf 3473791)) (node (lf 7896026205551489900678) (lf 118210990497927) (lf 132506990739632) (lf 131953878499386)) (node (lf 160532187676712) (lf 1513254010252525640) (lf 139104597278908) (lf 160532187676712)) (node (lf 1450033) (lf 1794139) (lf 3522881) (lf 1450033))) (node (node (lf 3422773267) (lf 846779546229620890) (lf 136904835915977) (lf 2064508)) (node (lf 32437673615371) (lf 15638077641) (lf 134156727763122) (lf 136353804124246)) (node (lf 127005875298439) (lf 12470404365078758055954) (lf 3293443) (lf 127005875298439)) (node (lf 63225610002451) (lf 68725718605909) (lf 3490135) (lf 63225610002451)))) (node (node (node (lf 4764917767) (lf 16443187381) (lf 9298154428528259072156) (lf 3457387)) (node (lf 47830836387863) (lf 1135011022429913244) (lf 1941613) (lf 131951865233436)) (node (lf 103914386186389) (lf 981897982156300426) (lf 136905641074869) (lf 138554706460786)) (node (lf 129205167038635) (lf 16443416787) (lf 3162411) (lf 129205167038635))) (node (node (lf 5033385995) (lf 12282388631) (lf 194621209362531) (lf 3408249)) (node (lf 100615582834823) (lf 1630279) (lf 1080994218401956012) (lf 117659958689846)) (node (lf 10805829783) (lf 12322848423588720623686) (lf 16712007864) (lf 10805829783)) (node (lf 15906250925) (lf 12617996333166656798742) (lf 3391803) (lf 15906250925))) (node (node (lf 2080497671) (lf 33539064487963) (lf 127008761233574) (lf 1277980)) (node (lf 720660063086346376) (lf 127007486173319) (lf 64329148424243) (lf 119860592590926)) (node (lf 12081004712) (lf 132505178595529) (lf 25636634718) (lf 12081004712)) (node (lf 7583703085) (lf 12765570287955625000986) (lf 3227973) (lf 7583703085))) (node (node (lf 10403094675) (lf 4094124061) (lf 132506789159081) (lf 113259898847256)) (node (lf 50031738707979) (lf 1663051) (lf 2007157) (lf 131956025983066)) (node (lf 7046832169) (lf 133605361361107) (lf 3449251) (lf 7046832169)) (node (lf 11289920815357093109778) (lf 12839492372788570325020) (lf 3473755) (lf 11289920815357093109778)))) (node (node (node (lf 11208351879) (lf 1499191) (lf 6376054863) (lf 3342701)) (node (lf 47830836371475) (lf 1499295) (lf 68727060930605) (lf 102265185058846)) (node (lf 1302559) (lf 7315497035) (lf 1135041812513849524) (lf 1302559)) (node (lf 128655344099466) (lf 16443416725) (lf 3506479) (lf 128655344099466))) (node (node (lf 13624270987) (lf 136901614297269) (lf 16242229475) (lf 3219847)) (node (lf 118209782145171) (lf 56630687948871) (lf 62129722695729) (lf 131953610063926)) (node (lf 18144022470681) (lf 114912858300615) (lf 68727329366077) (lf 18144022470681)) (node (lf 3288686631) (lf 118211594469526) (lf 3522875) (lf 3288686631))) (node (node (lf 113810124955787) (lf 1414163272303001626) (lf 66527500755017) (lf 1687630)) (node (lf 828750302635262088) (lf 1035945575462789254) (lf 1666395641519685682) (lf 133054732320846)) (node (lf 56628540153895) (lf 1080978823360118984) (lf 8658034801) (lf 56628540153895)) (node (lf 16107577512) (lf 121510733439131) (lf 3342667) (lf 16107577512))) (node (node (lf 14161207443) (lf 68723570860061) (lf 1925227) (lf 131951596797976)) (node (lf 120407060603019) (lf 58829174300683) (lf 68727329415221) (lf 131956831289446)) (node (lf 12416589993) (lf 120410953375891) (lf 3383707) (lf 12416589993)) (node (lf 133602945163411) (lf 14832853149) (lf 3318163) (lf 133602945163411))))) (node (node (node (node (lf 1204363) (lf 1482805) (lf 16980353237) (lf 3359079)) (node (lf 117108525703317) (lf 95509714816837451367415836) (lf 130307900334283) (lf 100066027552796)) (node (lf 120409073868947) (lf 129207314784459) (lf 136905641320661) (lf 133056611369066)) (node (lf 1400875) (lf 1089990970819895442) (lf 3473695) (lf 1400875))) (node (node (lf 110512261243017) (lf 1396146124410372118) (lf 14765654176) (lf 3359091)) (node (lf 47832446984199) (lf 1441222253529661472) (lf 132507057873069) (lf 128653464518686)) (node (lf 10551960966121102983182) (lf 14832738507) (lf 1693423836756607080) (lf 10551960966121102983182)) (node (lf 7315267629) (lf 48934106587159) (lf 3359031) (lf 7315267629))) (node (node (lf 95118293049483) (lf 136901614182553) (lf 1612345848116068390) (lf 3383707)) (node (lf 7895918115861830975622) (lf 127007486189767) (lf 13577380161131920359472) (lf 119859250413626)) (node (lf 10805829785) (lf 113813011087502) (lf 139104664527069) (lf 10805829785)) (node (lf 166029477363726) (lf 66526426882121) (lf 3440961) (lf 166029477363726))) (node (node (lf 113260302033030) (lf 12550824107) (lf 136905372803303) (lf 1966192)) (node (lf 50031738724379) (lf 7047159881) (lf 133605898215603) (lf 128657222615126)) (node (lf 100616656707719) (lf 63228026216531) (lf 3227907) (lf 100616656707719)) (node (lf 63225475784723) (lf 120960977551514) (lf 3162451) (lf 63225475784723)))) (node (node (node (lf 2617368583) (lf 16443154611) (lf 16980353181) (lf 3359083)) (node (lf 30238247673875) (lf 139100905971869) (lf 129758144512170) (lf 119857237147676)) (node (lf 33537319477275) (lf 129206509461643) (lf 134706483601589) (lf 136355548954736)) (node (lf 7181131819) (lf 6241853525) (lf 3260709) (lf 7181131819))) (node (node (lf 2885804043) (lf 12416639143) (lf 1859683) (lf 3342709)) (node (lf 87421443301511) (lf 1745097) (lf 139104396091565) (lf 138549069316126)) (node (lf 88521357615247) (lf 15906611405) (lf 16712106216) (lf 88521357615247)) (node (lf 15906218155) (lf 47834326425623) (lf 3506487) (lf 15906218155))) (node (node (lf 2080497675) (lf 1116994424628641944) (lf 127558852821190) (lf 3506559)) (node (lf 7896026205551422750854) (lf 127007083520135) (lf 132506990543024) (lf 136351925076026)) (node (lf 1417385) (lf 14027448525) (lf 139104060407996) (lf 1417385)) (node (lf 401453) (lf 52233044189259) (lf 3547567) (lf 401453))) (node (node (lf 5570256915) (lf 1548349) (lf 136904835915945) (lf 85772107743256)) (node (lf 50029859659787) (lf 14027399305) (lf 1099011914909499570) (lf 138552827412566)) (node (lf 100066833784966) (lf 120410953392339) (lf 3326211) (lf 100066833784966)) (node (lf 63225878437907) (lf 68725718605901) (lf 3178841) (lf 63225878437907)))) (node (node (node (lf 4765048839) (lf 12685058197) (lf 6376087639) (lf 3178861)) (node (lf 30238247673863) (lf 1135011022429847708) (lf 68727060930667) (lf 136349911810076)) (node (lf 121506572230805) (lf 1053955576194228362) (lf 139104664330421) (lf 138555109113976)) (node (lf 129204227498123) (lf 14295916693) (lf 3309867) (lf 129204227498123))) (node (node (lf 5033517067) (lf 100617327796375) (lf 194621209395299) (lf 3424633)) (node (lf 118207768879239) (lf 47834058006599) (lf 1135037413930401964) (lf 119858981978166)) (node (lf 10805829775) (lf 12322848423588720623630) (lf 136905574121656) (lf 10805829775)) (node (lf 15906349229) (lf 12617996332616565440534) (lf 3440955) (lf 15906349229))) (node (node (lf 43432789794823) (lf 33539064422427) (lf 1908841) (lf 1294366)) (node (lf 828750302635278484) (lf 127008023044231) (lf 63228563054643) (lf 126457662455886)) (node (lf 1368103) (lf 16174948559) (lf 8658067577) (lf 1368103)) (node (lf 7583703081) (lf 12765570287955624935450) (lf 3293509) (lf 7583703081))) (node (node (lf 14161191059) (lf 8389107771) (lf 1080992019110232232) (lf 117657945423896)) (node (lf 85232590957988797898440714) (lf 50033081294923) (lf 68727597867123) (lf 136354072559706)) (node (lf 11879653543) (lf 120410819158163) (lf 3482023) (lf 11879653543)) (node (lf 133602945179827) (lf 14832853205) (lf 3490139) (lf 133602945179827)))) (node (node (node (lf 13355835527) (lf 30239992635415) (lf 6376054815) (lf 3285391)) (node (lf 47832446984211) (lf 12483739806) (lf 13429734148749316948012) (lf 113260301500446)) (node (lf 18144022454287) (lf 6241787981) (lf 1135043461982617780) (lf 18144022454287)) (node (lf 1417261) (lf 1098999269653364884) (lf 3522863) (lf 1417261))) (node (node (lf 11476885643) (lf 101717107875993) (lf 16242262243) (lf 3375485)) (node (lf 118208171532423) (lf 47834057990151) (lf 13577380161132188991568) (lf 136351656640566)) (node (lf 2214846493) (lf 114363102478534) (lf 14020102025498824900700) (lf 2214846493)) (node (lf 3288686607) (lf 14430126230) (lf 3277117) (lf 3288686607))) (node (node (lf 113810124955783) (lf 1414163272302936090) (lf 66527500754985) (lf 1753174)) (node (lf 1269787) (lf 1646665) (lf 1666395090623021106) (lf 136353267253326)) (node (lf 3691307015) (lf 1728595) (lf 1056889) (lf 3691307015)) (node (lf 1466419) (lf 120410684874907) (lf 3408207) (lf 1466419))) (node (node (lf 12013756563) (lf 4094074909) (lf 1630362445917470794) (lf 133051108442136)) (node (lf 120409073885339) (lf 12175328513094859710474) (lf 68727597867093) (lf 133056342933606)) (node (lf 15637815465) (lf 133605092909203) (lf 3244315) (lf 15637815465)) (node (lf 133603213598867) (lf 139103053766869) (lf 3514795) (lf 133603213598867))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c661a382e90685 0x1602303c6470c0d 0x1c762e1871b8c8e 0x49238fc6470b85) (w 0xec030472181e2 0x17362bd85cc8e47 0x162415485790b95 0x18de31c86368b97)) (q (w 0x10e422747258b8e 0x1ca632385988e4f 0x1cae2be86450aa9 0x1912396c6470c65) (w 0x191c2d9472f8c8e 0x182e2bb860a8b67 0x1cbc31947318892 0x166638f85988e5f))) (q (q (w 0xf82396c72d0b4d 0xbb423d47338616 0x1cde0bd847a8e6b 0x188239cc01b0689) (w 0x162a39dc6450c8e 0x5840e2473d8af6 0x1d06270848c8e7f 0x15523a1c1d30551)) (q (w 0x15ec32847458c9e 0x1a522c5c58b0aaa 0x2dc1e0474784ea 0x1d2e07881268e93) (w 0x223a6c18f038d 0x18ec2d0474f83fe 0x16860a681f30b1a 0xf023a8c2770545)))) (q (q (q (w 0x82c100475385d2 0x16ce2d985c28eab 0x17523abc4a30995 0xd5c21647598c62) (w 0x1d762be863e8eb7 0x10b22f0c6250bc1 0x17fc2f1475f86b6 0x16aa2cec59d0bc7)) (q (w 0x1d742c045758aea 0x190432185c48b03 0x1d7620b86a28b57 0x16ea3b0c6470be1) (w 0x190c2da47638af2 0x17da3b2c5830b6b 0x15c42ec47638ec6 0xaca3b3c5930556))) (q (q (w 0x102c203876986a6 0x1db6214842d0ed7 0x1da23b7c2d1067d 0x192c2aa477187f2) (w 0x102c20382b28c97 0x100c18083e68ee7 0x1dde1bd83ba8eeb 0x1b8a3bcc3810011)) (q (w 0x166a3bdc419083a 0x174004477d8aee 0x1ca6394863e8eff 0x1bba3c0c34f0565) (w 0x223c1c6af083e 0x169a3c2c1010206 0x1c9429445a78c8e 0x1e1e2d385c28e4b))))) (q (q (q (q (w 0x77c12e4789844a 0x8942bc85ae8f17 0x18e42f5478d8b12 0x1e3e2ba85848bd7) (w 0x15542cd86250c99 0x167a3c8c1c90b37 0x100c159459f8af6 0x1e5632186408f27)) (q (w 0x168a2bcc5790b11 0x15ae2c781f50ad6 0x164a2c4c5d10555 0xf9a2b8c14d0ae2) (w 0x14142994593861a 0x1e661be83be8f2f 0x123a3cdc50509d5 0x190c2f9479d8872))) (q (q (w 0x1e862af86ac8f3f 0x1dcc15983590849 0xd123d1c51108e2 0xd5c38847a585a2) (w 0x141429747a78dc2 0x1ba423386e48f53 0xcfc01e80608dcb 0x1d7435047ab868a)) (q (w 0x107c20d86e28d43 0xc341f046a18d42 0x9dc13a86988ebb 0xa9c38f86448f5b) (w 0x116422346458aaa 0x1ab421086de8e3f 0x172e2e581288f5f 0x1d41cd81170115)))) (q (q (q (w 0x45e21886a680eb 0x5ec268439b8d56 0xbb423c47b182ee 0x193a3d9c4cf099a) (w 0x162c094464f8bfe 0x1ed62bb86228b17 0x1ede0d681b70921 0x183a3dcc32d0971)) (q (w 0xb541a2460f8c8e 0x9f40c7825e8f77 0x93c0a8824c8f7b 0x93e31c862a849b) (w 0x191c31345b78b6e 0x133419684b68c57 0x11e4268464789a2 0x1f060be81d88f7f))) (q (q (w 0x18fa3e1c5ab0549 0xdbc15947c58c1e 0x18a432185a88f8f 0x1f2e02f877e8f93) (w 0x18d23e6c6330a55 0x1f3e293853f0f2a 0x9723e8c1ab02a9 0x5523e9c2a50b66)) (q (w 0x18ec2b147d582fa 0x534000858d0faf 0x1f6e0c581910fb3 0x88a3eec6430c51) (w 0x18cc2d485290752 0x189c314857d0ae6 0x1cb429445738aa6 0x13741d683a30446)))))) (q (q (q (q (q (w 0x72a1d1c5530ae6 0x166415343ad831e 0x158c0004573838e 0xba416e45638aca) (w 0x16a601183448acb 0xd0a313c4f709b9 0x97a2b2c3470aca 0x154c13b82a50b66)) (q (w 0x18a60c786ce8b67 0x22396c3550565 0x15ec2de407980f2 0x11260b084488af7) (w 0x16f601f80410925 0x124a3efc30b068d 0xe8a3f0c03b007a 0x128c24747e389ee))) (q (q (w 0x15de2bb85c88fcb 0x17262a982750fa5 0x15322bbc5770c45 0x1522311c4f504de) (w 0x7ac2e447d38946 0x1e4e1ff87928b93 0x1f9e15287870445 0x146a30ac6250c29)) (q (w 0x18962a785490432 0x802308c6430c21 0xd541a247e9841a 0x1fb62bd825a8fd7) (w 0x179a3f7c3990a9d 0x13dc37045e78c76 0x1dc61fb87708fe3 0x10923f9c429085a)))) (q (q (q (w 0x105c33047f586ae 0x1fe61e4852a8fef 0x15123fdc1d30ccd 0x147c27547fd892e) (w 0x200604080088fff 0xf02401c2c50781 0xacc1c98425067a 0xfa2402c803077e)) (q (w 0x125c262480786f6 0x182631c86089013 0xaca31cc2d1068d 0xfe4159480b858a) (w 0x203e162833e901b 0x132c267817f08f1 0xf0e16983c288f3 0xaca408c1450855))) (q (q (w 0xf04192881385d2 0xe4c1594815884a 0x147240cc753102f 0x206e2978535042a) (w 0x14a2406c3f71019 0x53c0ed481d8792 0xcf41dd41db83ba 0x207e09a842883bb)) (q (w 0x11da410c20b0491 0x208e29785330306 0x20962a681b70969 0xd4c3c048278a92) (w 0x71c39485448f03 0x1ca62a9818f092e 0x205a414c357067d 0x1982415c353069e))))) (q (q (q (q (w 0x1512416c65d0832 0x17422bec57d0c7e 0x174615580010fae 0x1f5e0f081e90fb1) (w 0x13aa417c35b0565 0xcac2144831885e 0x105c3694833885a 0x1972369c77b0daa)) (q (w 0x1d9c0a6477b883a 0x1dee3bd865e8ecf 0x17409c8041068d 0x20de1bd83be906b) (w 0xf9441cc39909d1 0xc2c19f483b86ea 0x14bc0c18532907b 0x88c3c382a8907f))) (q (q (w 0x15ae2b5814c8f0f 0x21061f4832707c9 0x210e20f80950249 0x14a2422c6430b05) (w 0x13dc397c5550e5e 0x21263cf8648908f 0x1742425c55507a6 0x114a426c2f705f6)) (q (w 0xc5a427c2ed05d2 0x21461f283e10082 0x214e111878f0251 0x21562ad82850549) (w 0x1c962af87250549 0xac4157835d0849 0x216619784b690af 0x15f61e9857d0be1)))) (q (q (q (w 0x134223fc49708fd 0x14243ea45f188ce 0x17ce42285f28fab 0xd3415587590bc9) (w 0xda41b085d0869b 0x1d661ac882e8bcb 0x20be17c80e307ad 0x134426581b510b1)) (q (w 0x21662ac884a908b 0x1eaa42dc0e10249 0xd0a42ec345003a 0x177242fc0410072) (w 0x417f856f0b82 0x1776254848c85ff 0x218623181d70981 0x5a4431c46b08a1))) (q (q (w 0x155432785ec90cb 0x1552433c3b50c9f 0x6bc0cd48698c92 0x1904321864890d7) (w 0x14fc321c5550c83 0x17662ec82aa8c93 0x55425c816b10c5 0x21b62d5854490c7)) (q (w 0x124a437c4c90a5d 0x17b2438c4b9035e 0x19042a245ed8bfe 0x29443346418aaa) (w 0x21ce003819a90cf 0x98443ac57b0ca1 0xc3c00448778aaa 0x16c62e785b090f3))))))) (q (q (q (q (q (q (w 0x173e2aa82230ca2 0x8e1dd8023077d 0x21ee1a1801f067d 0x54c25c487d86ae) (w 0x22062d8822690ff 0x220e01182db0775 0x221619f887b05b9 0x1092443c0a50249)) (q (w 0x1552444c32f065a 0x1164221473b8e76 0x223617a84929117 0x11bc22881790a69) (w 0x224611484ea911f 0x224e28481f709d5 0x225618a800305b1 0xb622eac5d50555))) (q (q (w 0x113c44bc451004a 0x226e16a84549133 0x1cde227873708a9 0xd1244ec4670a5d) (w 0x14142a4489f803a 0x228e07882609143 0xacc3c083031109 0xc1c1fc83e0914b)) (q (w 0x22a627a8542914f 0xaaa455c0f107ad 0x10bc27445d78bae 0x13cc107851e915b) (w 0x11cc0aa48af89d2 0xda41b0884c9163 0x17de2ff85f686c3 0x15522ffc10907d1)))) (q (q (q (w 0xac41ae487590ea 0x123402183149167 0x21d412e48b5891e 0x22de203854890eb) (w 0x21241ea48b98a16 0xfdc39948498aaa 0x22f63b985489177 0xeea45fc07b0011)) (q (w 0x119c26548c185a2 0x1c8620d87209187 0x242bc40910ad 0x15bc000456d8ada) (w 0x159e2b380008adf 0x532000c5690001 0x163c0a645698b1a 0x5362c8814c8b1b))) (q (q (w 0x1552155c5d30555 0x19342aa458f8ca2 0x164631d86008aab 0xaaa2cac63b0b29) (w 0x18c42b342ab8c7a 0x174e31885d48acf 0x1632000c61f0001 0x17f42b6458d8c3e)) (q (w 0x17562fe85d68adb 0x1d422b7c5c10add 0x107c44345c18ab6 0x17f620f88668baf) (w 0x18061e383c50ba9 0x177a30fc7cb0685 0x53c3df46318f3e 0x11e431dc4b7036a))))) (q (q (q (q (w 0x193611687548c7b 0x133a328c2750549 0x1cac2e14751865e 0x1f2e39d84c48f7f) (w 0x1692433c5770989 0xc241f348878ada 0x231e1808884918b 0x11e2464c5b10445)) (q (w 0xe4c41c48cb895a 0x13ac1ca84f29073 0x233e2578154919b 0xcfc468c03d0631) (w 0x6d425b48d3868a 0x22da25bc4cb09a2 0xa0c2b84825904a 0x2356283889c916f))) (q (q (w 0x235e15f82b70ba1 0xa9a2c0c5810a89 0x22b246cc2770aee 0x20c1c148ad86be) (w 0x23762b7860491b7 0xaa2433c867054d 0xd7c27648df8f7e 0x20c60ef883091c3)) (q (w 0x2112320c4970c81 0x125c3e548e388ce 0x239619283e08f97 0x239e1fc842506f6) (w 0x23a63a285790249 0xa92475c7950a85 0xbe42be48ed8b9a 0x1efc152457d892e)))) (q (q (q (w 0x23be2f0833a8f7f 0x12e2478c71d0549 0x21c424648f3835e 0xafc15b884c91eb) (w 0x23de25188b4856f 0x127e24f85d50c35 0xf7c42f887b0011 0x175613a87be87bf)) (q (w 0x186e24e849b0ecd 0x14ca3b3c21102a9 0x144441348f98462 0x23f606f83e691f7) (w 0x23d247fc5110a91 0xd7c1df48f58616 0xaa42bb84c69203 0x38c1f883d48aef))) (q (q (w 0x241610c854e9207 0x1232483c32d0c49 0xbe44254909864e 0x242e05983be9097) (w 0x104620884130565 0x14fa209c5710c39 0xd7c1dd490d892e 0x24461e9890f856a)) (q (w 0xf041dd807d070d 0xb2c234844e9227 0x245e165844e922b 0x246617582e90995) (w 0x246e26782ed0999 0x22ba48ec0b30781 0x10e4246491f8872 0x142c1b884e89243)))))) (q (q (q (q (q (w 0x143628684ea9247 0xc7e18f831b0669 0xdb2492c07d0011 0x249e26d84d900e2) (w 0x24a625283070919 0xeea495c9150565 0xac2b1492d8596 0x24c627b890c925f)) (q (w 0x552499c31107cd 0xbac2284935841e 0xc9c45a493788aa 0xf0249cc4391242) (w 0x24641dd493b85ae 0x24fe0ef8222927b 0x152a49ec4a31279 0x2b4004494189c2))) (q (q (w 0x250445a4943816e 0xf9c04083849283 0xfe418388a7128b 0x1d6421549478562) (w 0x252e0eb85c09293 0x21324a6c2770c89 0xaf41d8494f8146 0x186c0eb82a292a3)) (q (w 0x15142a1850109fe 0xd2c24d84be92a7 0xabc174891292ab 0xabc165891292af) (w 0xab423484b692b3 0x20418b83e692b7 0xc5e4288385000e 0x36c06e80730115)))) (q (q (q (w 0x1cbc31182a480e7 0x257600d89248c47 0x100620284010565 0x1234249832f11e5) (w 0x257e05f893a91e7 0x5ba4b0c0bf0781 0x258e228844f004a 0x258a4b2c2cb0781)) (q (w 0x11444478535045e 0xdac04e83b692cf 0x25ae252848c92d3 0x245a4b6c46d089d) (w 0xe6440d491788da 0x25c6233889d12df 0x25ce15784711035 0x132a4bac8171105))) (q (q (w 0x25141f04977894a 0x12ac3db854e928b 0x25e613b82a48f6f 0xa9a07dc0fb07c9) (w 0x8f4298497b84ee 0xc1c2ee45318a26 0x12ac146854e8bbb 0xabc176881a92fb)) (q (w 0x192c12784d892ff 0x14bc22b84469303 0x261611e85329307 0x14d24c3c2910a9d) (w 0x128c23984cd02fa 0x262e28981549313 0x10924c6c1ab03b1 0x131a4c7c325064e))))) (q (q (q (q (w 0x54428e48d991b2 0x1d643ab499188ee 0x25461b389509327 0x25424bbc75912ed) (w 0x14244c2464f8c9e 0x26163e1854292a3 0x15324cac88f12c5 0xcac1594997836e)) (q (w 0x266e257854a9333 0x236e27488db09d5 0x259a4cec439122d 0xb4422749678872) (w 0x26861808944933f 0xf024d1c3030565 0x208a39cc2d30e72 0x1cca4d2c2af0a22))) (q (q (w 0xaca4d3c399072a 0xac44d048fb91f6 0x1e4c47f82b29343 0x26a620083e691ff) (w 0x13f627e81e309b5 0x26ae15782c51225 0x124c4d6c03b0685 0xb1c19f49af861e)) (q (w 0x25ae181896a9363 0x1ccc1f3808107bd 0x13dc2a143df8616 0xaae15585da9367) (w 0x7560ea81d70ae1 0x57622f815d0889 0xd0a2edc0a50251 0x24041ea49b585ea)))) (q (q (q (w 0x26e61878342936f 0x26ee1bf80bd077d 0xdc44dec50709d1 0xe0408383e8937f) (w 0x2706181833e820f 0x12da396c3510e59 0xacc1aa89c388e2 0x271e1aa880e938b)) (q (w 0x259a4e4c37f077d 0x5f4268496788ce 0x1dbc468834482fb 0xb1446948d185a2) (w 0xca431d49cb855a 0xc9c40b463b88f2 0x13c413283e4939b 0x99628583750a9a))) (q (q (w 0xf920f8c5a303e1 0x5b444d45a386ee 0x3ee1c080fa9137 0x273e0b682d508a5) (w 0xb441e0807d1181 0xac4256862493a3 0x11bc123853493a7 0x25b6163896c93ab)) (q (w 0xd124ebc32d0565 0xd9c1d949d98592 0x1d8e3b1825e93b7 0xdec4eec2c50775) (w 0x27862bd825e93bf 0xf524f1c3fb0fe9 0x10e439b49e581ce 0x21fe43f851e93cf)))))))) (q (q (q (q (q (q (q (w 0xf024f4c0211249 0x10e424949eb85a6 0x27be13e854493db 0x27c623084630c35) (w 0x15a24f9c2810549 0xf024fac1cf03a2 0x3bc2b6480b9016 0x102415949f781d6)) (q (w 0x27ee21289f9881a 0x5324fec2710549 0x15324ffc1cf03a2 0x2041f04a01841a) (w 0x10e44384a0387ce 0x22b423f48719242 0x6c60d884ce915b 0x2816071841b024d))) (q (q (w 0xd0a464c08d1191 0x1e4c1f24a0780c2 0x282e0ab84549413 0x208a4b7c96f0a5d) (w 0xcfa40dc81b1322 0x1f24112499186aa 0x1f2629784f509b2 0xf0203cc079077d)) (q (w 0x1f9a506c3bb13d2 0x283e13a87e78aa6 0xaa2508c1df0fcd 0xe4c4cc4a138f12) (w 0x8024ccc3e907ce 0x13cc2748a15841e 0x28660d78154942f 0x13ca3c4c7890549)))) (q (q (q (w 0x83c2794a1b86f6 0x1f6250ec37b09d2 0x8042794a1f8346 0x1e1a510c37b143a) (w 0x154c3c447878aa6 0x11540bd816e8f13 0x237421b4a23889e 0x1f9e0f587e691bb)) (q (w 0x21ae249886b0919 0x2662512c2d108a9 0xd1c1a1899985d2 0x28a616582b2944f) (w 0x1f62515c2d11445 0x13620adc16302b6 0x16dc26e4a2d8862 0xbd424a849089bb))) (q (q (w 0x16562ca85688b6f 0x882517c59f0389 0xb441e04a3183d6 0x16662cc81c49467) (w 0x92251ac2eb0781 0x28de299883f0422 0x11520cec03b0339 0xaca51cc01d003e)) (q (w 0x1eb432d47758eea 0xe141c983e69477 0xd244da4a3d8bfe 0x1f8e0f587e2947f) (w 0x1faa520c3930709 0xbac1a242c98592 0x96a3f5c355096e 0x1e020f0c1e104f2))))) (q (q (q (q (w 0x9e6214842d0812 0x1dca521c3270685 0x7ac5074a45858e 0x1fe62a987f8941f) (w 0x132a523c2eb05b9 0xa342a54a4988e2 0x1d5410581550956 0x13a40418533107e)) (q (w 0x124a525c50509d6 0x195a526c48f0652 0x294632e8a4f80b6 0x162a529c0930b15) (w 0xfe41f34a5580b6 0x3843454a57860e 0x123a52cc6c30d3e 0x175c3544a5b894e))) (q (q (w 0x882372c6bd0dca 0x1b9635e86e50f1e 0x12fc2eb85590d5d 0x16b42d787b50af2) (w 0xfc442c45af8442 0x1e3e35b86c10d0e 0x1bbc34685c310a9 0x1e3c11085af0b4e)) (q (w 0xd240ab86e50d42 0x28e416a834508aa 0x115c0ef830f0012 0x288a2d7c44105ea) (w 0x1b9618a800305b2 0x1ed4261c1d30985 0x16b63c782210b5a 0x1bd435480e30d29)))) (q (q (q (w 0x115c0ef85af0b5a 0xd141a486a105ea 0xb5422a81571472 0x35409d830f0012) (w 0xb5422a89e90032 0x46c372830f0012 0xe5c14d82690492 0xacc4df883906ea)) (q (w 0x296c1af8a4b1046 0x6dc24a8493149a 0x1d540ca848f0372 0x20fc299820b02aa) (w 0x13ac27480830a5e 0x236c1ed84248b5b 0x158438845af89d2 0x34421646e58ab6))) (q (q (w 0x16bc1768a350492 0x124c2d682af05da 0x82c0aa8755032a 0x20c297883f0a66) (w 0x10522d6c4eb09d2 0x44e212842d0226 0x165a2d7c7ed0b1d 0xe4c1c346ef8ada)) (q (w 0x11521eec3dd0f1f 0x10e422844558872 0x21661c983828fdb 0x15223f7c7ef0a35) (w 0x12ac2474997932e 0x14663f78518937f 0x10d23f7c75909a1 0xcd252ec5710c0a)))))) (q (q (q (q (q (w 0x23bc2fa4a5f85f2 0xaca477c3d3056a 0xbe4332437386e6 0x1fc63f886dc94c3) (w 0x19b4531c4f70cd1 0x10a4419841494cb 0x29a6282854a94cf 0x12d2535c4310d71)) (q (w 0x13d44704a6d865e 0xab4157841491c3 0x14aa538c42914df 0x1e5431b854513e2) (w 0x152c536854c94e7 0xefc01180c494db 0xc4407e83e694eb 0x29e61a4842c94ef))) (q (q (w 0x20e42124a7b8276 0x74c22c84c094fb 0x113c17487b094ff 0x10f2540c47508a2) (w 0x1d644ad44e389c6 0x24143e9495b855e 0x1dcc2a749058946 0x2a1623384cc9507)) (q (w 0x1092543c0410215 0x90429a4a898eb2 0x2a2e251854a8483 0xb6a546c2f907ad) (w 0x2a3e1c38913000a 0x224621c88910b59 0x722548c18f0901 0x11a4159459d8b3a)))) (q (q (q (w 0xa640cd4a93894a 0x2a5e23682b2952b 0xd0a54cc2390781 0x54c14b4a9b8616) (w 0x1cc42aa4295852a 0xf2433942978862 0xf2433847318d9e 0x20c1024a9d8d7e)) (q (w 0x22ca54fc20f09ca 0xbac44148b3855e 0xbbc0144aa18776 0x2a8e1ab8a508053) (w 0x13a403d82351429 0x28564668371077e 0x191a3f5c2ad0fd5 0xbac29a464788e6))) (q (q (w 0xa7434e4aa58776 0x12a42a74aa78532 0x2aae28a82b29553 0x1aca556c3fd0851) (w 0x145c1594aaf80b6 0x1ee4196854d0a2f 0x2041ee4ab182a6 0x25ee2ad897a87bb)) (q (w 0x2022455c41b1155 0x155c4d948098ab2 0x1ff62ac87fc9367 0x20ba20bc41713b5) (w 0x106c481482f8832 0x1d2e20d874a9207 0x27ca4b4c41f12d1 0x107c2ed49db8aae))))) (q (q (q (q (w 0x27ce2ae8a7e8bb7 0x283a327c4190c9d 0x53c3234a0f8286 0x211e2ab88468c8f) (w 0x2612463c2ad118d 0x156446c49858ab6 0x9961ff826491b3 0x196032800300cd)) (q (w 0x19e06480050199 0x24c2064c55912a9 0x15843a140cd8aba 0x1d0e20c884a87ff) (w 0x1ffa425c55b1299 0x1408547ff919a 0xa144c2410b8006 0x225a4a6c6d11263))) (q (q (w 0x111244bc7270872 0xc2c51349558862 0x2ace15e844694ff 0xc5255ac605086d) (w 0xaf43814ab7864a 0x1e543fe4ab98dc2 0x114449b847a9577 0x1234021819a957b)) (q (w 0x17c1644abf891e 0x123c52684b88593 0x2b0e149854c9583 0x2b16001830f0ac9) (w 0x266a488c9110669 0x6ea563c4af0a32 0x1472024c4b30092 0x16342df41bb872a)))) (q (q (q (w 0x147627b86be8967 0x206a2c6ca9d0d69 0x116429345bf8732 0x2b261bd84e8953b) (w 0xf9a565c37b0045 0xc442ff4acd81fe 0x146628c854a959f 0x26ca568c2ed0a69)) (q (w 0x150a569c5570c86 0x18fc470c3d511c2 0x2b563a2872b0bee 0x88a56bc2bd0d3d) (w 0x10c4034ad983d6 0x27440044adb807e 0xeec1ed833e95bb 0x284e2a98a1295bf))) (q (q (w 0x37c1af84dd04c1 0x1aca130c3e707c2 0x14d226ec6d702c2 0x5843314ae188e6) (w 0x1a3a572c65915c7 0x49c3a58ae781c2 0x2bae233896295d3 0x10a2573c0f115cd)) (q (w 0x205c0114aed8ee6 0x14b6296899a902f 0x56e364815b0449 0x266e07380f10d09) (w 0x2bbe20c841b0d3d 0x19cc34e80950d89 0x584049867a95e3 0x2bce3cf882e8cf7))))))) (q (q (q (q (q (q (w 0x1c02517ca2f0b1d 0x1dda57ac6bf02c2 0xba43bb4af785d6 0x241868aa095f3) (w 0x1ddc276844b00f6 0xacc1cc88391596 0x210441b880715ee 0x1552403c37b07ca)) (q (w 0x2941124af78ab2 0x7140178a1e95f7 0x13d44184a1f8392 0x18242938221088a) (w 0x1432222c6370aea 0x6544df41f983f2 0x26fe0e982a69063 0x1bea0f4c1e9044d))) (q (q (w 0x7243a686bb02c2 0x17042ad886c95fb 0x15842af870e90db 0x7ee0fd84ec95ff) (w 0xce2580c07b077d 0x51c2164b03857a 0x1d8e3b183d6960b 0x64a140c281116d)) (q (w 0x22de0e281c9005e 0x297627b850114b9 0x14f6293853d0981 0x12024dac04d1369) (w 0xc344f444818c2a 0x2c26185887a960f 0x21f2585c0ed0ac5 0x27842c7487d8616)))) (q (q (q (w 0x1294181849093c3 0xdb61b684de961b 0x2c3e25283070921 0x1fd2588c3f71389) (w 0x23341c14b1387d6 0x1e7c4704b1589e6 0xd3c46348e18f2a 0x97c3b2812a962f)) (q (w 0x2c6605085628ecb 0x1092417c5f3105d 0xe342814b1b8f02 0x140e23887ee871b) (w 0x14ba58ec5050a99 0x157454e4b1f8a8e 0x2c8e0e985c09643 0x1f62592c1590441))) (q (q (w 0x2843ec4b2782b2 0x3a45854b298136 0x26c58c4b0b8ad2 0x16be0c785ae9633) (w 0x10cc26d838d09bd 0x15a42b885910c5e 0x18be21c8a4a871b 0x53421984f909b5)) (q (w 0x13c2b644f98c06 0x20c1004b2b80aa 0x2cb625184ce8107 0x289a597c3fb0851) (w 0x1f8624987e1007e 0x2cc60d581b50921 0x22599c91b1505 0x7dc28640ab8156))))) (q (q (q (q (w 0x104c25041f78872 0xd0617a83408827 0x187618e861d0941 0x1d2a59ac1d31095) (w 0x11d41594b3780b6 0x26d64da84829673 0x7d259dc1450851 0x15fc07b41f5910e)) (q (w 0x1b40fa40f78ace 0x159e052865883eb 0x1a2a143c4b3050d 0xaf422444b3850a) (w 0x221e27a88ea8aff 0x139627284e70b59 0x1952475c2850ca9 0x175c32c4b3d81c6))) (q (q (w 0x2abe557869a967f 0x2545a0c05b0251 0x2d160e986449687 0x144c5a3c2450a65) (w 0x2d2e4d1848c9693 0xbfa39dc73b098d 0x5843c84b4d8636 0x58415e82968f23)) (q (w 0x1a541428710969f 0x1a5407186f496a3 0x2d563e0853496a7 0x2c0a5abc0f111d1) (w 0x21d22cec1610b3a 0x9d432a4b5983be 0x1b54073868a96b7 0x15e40df874a96bb)))) (q (q (q (w 0x9dc3a2884b13c2 0x119c29a4b5f81e2 0xc002810c96c3 0x1a5c1428716821b) (w 0x2d96078865a96c7 0x196a314c6290e11 0x2c644fa4b67966e 0x157c0e988de96d3)) (q (w 0x2d7e2ad8b5e96d7 0x21d25a2c5611689 0x2d40554b6d83d6 0x91428485328157) (w 0x2ace0b08ab296df 0x2dc636c84970db5 0x5525b9c20702a9 0x12a45a54b7582d6))) (q (q (w 0x63c4514b4b8566 0x5fe0bf87d09147 0x1c225bbc16112a9 0x2a7637d8705153a) (w 0x1a5c35680e10f79 0x19525bcc6cf0e2e 0x16c5024b7b81c2 0x15125bec6990dc2)) (q (w 0xb0a5bfc6e116e2 0x296447442ab8556 0x128c55f42c394aa 0x1b4407886f894b3) (w 0x11e023811a9703 0x49408dcb650cc1 0x2de65bc87089707 0x1c2a5c2c0fd07c5)))))) (q (q (q (q (q (w 0x1dba5c3c6d1031e 0x1cd44608959160e 0x2af4168899f0e6e 0x23041ca89128e6f) (w 0x664249491385a2 0x1f3639587cc8333 0xe544284b0788b2 0x15342a7851b0962)) (q (w 0x2e2610782048963 0x1b1a5c5c85d1449 0x1dba5c6c68901c6 0x5c25c7c9d110f2) (w 0x116439d4b91804a 0x216c390868e8e77 0x2e5624b86489727 0xd0a5cbc72d0685))) (q (q (w 0x1ff437a477f8efe 0x2c0e20e8b029733 0x209252fc41914bd 0x54c5634825880e) (w 0x140e1578502958f 0x29525a1c41d1685 0x10745a74a558842 0x254e2b08952969f)) (q (w 0x2a325cdc43909d1 0x142c41244198832 0x21b613b886c904b 0x1f2a546c55f11bd) (w 0xf2432947cb8ab2 0x2b5e56b86a4973b 0x10925cecb9d0cd5 0x1cc43624b9f87f6)))) (q (q (q (w 0x2e8607386988d8b 0x2e8e36383f10d11 0x4f6329813d0ca9 0x1bc2560c1b71581) (w 0x19b25d2c69101ce 0x40f84ba7892e 0x10b401480dc8003 0x28cc0bd873681bb)) (q (w 0xf820f8c99f144a 0x2594159473786f6 0x24b649682b2933f 0x13455187a514a1) (w 0xb441ab8b8a8f4b 0x2ea64ad82b29717 0x1a8a09ec13d0cad 0x1e625d5c99b15ce))) (q (q (w 0xc2c5014bad817a 0xc2c4798a02975f 0x26a607e89a89763 0x1dd239dc73b0cc5) (w 0x16641534775858a 0x2ece185886a8b33 0xb6a5dac37109d9 0xe042794bb78ea6)) (q (w 0x17dc4db4bb983fa 0xc2c2b249b78e8a 0x26de04689b69777 0x7ca318c63114bd) (w 0x10c4d641f384e2 0x232e46582b28087 0x5524d6c72d1396 0x6b4563447588ea))))) (q (q (q (q (w 0x11e24e5ca590fca 0x234c19f82ad0652 0x1cac2e186228653 0x1f940d68a588c47) (w 0x28061078a00958f 0x10602080390ac9 0x13ca5dec2110525 0x197a03fc07f0102)) (q (w 0xa540244081883e 0x2b0e4cb8ac28093 0xa74040c0810cad 0x206c4448a82977f) (w 0x197a5e0ca890566 0x107c3734bc38fee 0x108436a46e78d4e 0x27aa577caef0d46))) (q (q (w 0x2f1e5df8bc58186 0x2f2635284210dad 0x2f2e32b84210cb9 0x108436d4bc7978e) (w 0xa745e34bcd8d52 0x1244598819a978f 0x106c3304bcf899e 0x106c3574bd18cae)) (q (w 0x1eb43944bd38df2 0x25364a686888e53 0x2f563ae83751635 0xff402687290f05) (w 0x2f542b283eb07f6 0x1aa400481d3061a 0x1b9c32f841f154e 0x1b9e21d8bb9178e)))) (q (q (q (w 0x1b9a394cbc70011 0x182373c77b053a 0x1b9c5e38bbb053a 0x107c4368aa697ab) (w 0x12543c1865f0ff6 0xf9c24883eb07f6 0x2f5402e80410076 0x1b9c5e38bbb0616)) (q (w 0x25ec2d589ee8077 0xee01d877a8dcf 0x20ec1fd8535115d 0x27be1bd880707ca) (w 0x13cc5eac235077d 0x10843704bd786f6 0x1eb44c24bd98d5e 0x2a9443f494d929a))) (q (q (w 0x8d4118849109da 0xf841fd83f70566 0xefc004831115b6 0x2f5c21d88a71376) (w 0xee5e3803b06f6 0x8c637a841b0d51 0x2ed243fc781067d 0xf41a248a78a16)) (q (w 0xdc41dc887e95b7 0x2ed622c857690ff 0x1e041dc8adb10fd 0x154c5da4bd786e2) (w 0x2f6e2838822976b 0x109201dc03b17a1 0x106c3634bdd8ee6 0x2f861b883be97bf))))))))) (q (q (q (q (q (q (q (q (w 0xa7401d4be38f02 0xa945ad865a8077 0x184c31b852696b7 0x10c422c855308fe) (w 0x1c0848a3c8c27 0x200c1b983be947b 0x222c4878a2c86e7 0x10c431f86070c56)) (q (w 0x7760ee83e08c0f 0x2eb4394490f86de 0x299429347298102 0x1bcc20d86a6975b) (w 0x1ca63948bd08837 0xdbc01c87810685 0xc345f2c75d07ce 0x6dc2584be787f6))) (q (q (w 0xdbc31284b502a6 0x241a258c3fb10a2 0xfec21284b10562 0x3f41488046896b) (w 0x9040a5808902aa 0x52a023c0070a62 0x23ec18483e701fa 0x1094214804705da)) (q (w 0xfec05c84b5134a 0xec040872917ce 0x12c44448624808f 0x10945db83c08113) (w 0x2f1c1fd8be7008e 0x202023c7290102 0xa46394830d17ca 0x2043c0880f0565)))) (q (q (q (w 0x33630380cc8963 0xfe4394830d0961 0xf82148c29107ee 0x108436e43098612) (w 0x11fc1cd84310963 0x125c25f86210c1e 0x108436c439b8aa6 0x12c435544218d4e)) (q (w 0x18ac1af8a2c8963 0x12fc17a862107c2 0x154c22c84f70736 0xe6e2588421092e) (w 0x206c25ac36f1105 0xd241cd87af12fe 0x2f645e68bc9084a 0xa4401d80470102))) (q (q (w 0x33627b80cc8737 0x28d421680b90295 0xacc1fe896f12fe 0x3343d783f707f2) (w 0xec258839b07d6 0x2f340238bd90842 0x11e14880811792 0x2f9c4d7834f11e9)) (q (w 0x1ca45e5803b087a 0xee5e88081008e 0x11e22c85531759 0x196a1cbc39701a9) (w 0x4042d1439b84ee 0x108608185928203 0x12fe376841d0dbd 0xea2d1c55316b5))))) (q (q (q (q (w 0x1b9c342403b853a 0x1e0c32f841f154e 0xfec1fe8495039a 0x24643f7813b07d6) (w 0x291c3ad87f5055e 0x241868829110a 0xec1ab8bc70aa6 0x278c01d441f8d42)) (q (w 0x1843f546078d42 0x18962538b548c1f 0x1fd41fb860f0565 0x183e3508357118e) (w 0x2f1c30780611775 0xec303841f000e 0x2f5c00440618d42 0xb144d580bd0776))) (q (q (w 0xec1ab8bdd1006 0x2a9a20fcbc700c2 0x18f2303c29917be 0xca41628479065e) (w 0xe6447c83be8653 0x7342b9460f8726 0x22241a184cf009a 0xca430789c5131e)) (q (w 0xd5c2a9841b031e 0x9dc3ad813b0fea 0xa4420f8bd30c0e 0x21e220dc03b00c2) (w 0x2f640189c7017a 0x11e424a87c30a89 0x4ec1ab8553017a 0x9dc3fa83eb0eb6)))) (q (q (q (w 0x2f1c20f8bd30c0e 0x106c01d80610522 0xa4616287aa817b 0x263c58687230685) (w 0x2f430782910566 0xd5c5e387f50836 0x18614e80610076 0x40c46240bd8ef6)) (q (w 0x13b427a894c8523 0xa641bd83bf046a 0x1845ec8aef017a 0x1ebc27b894c8837) (w 0x4ec20d84b112e6 0xfe4159803b085a 0x2f641f583fd07ee 0x184577842507f6))) (q (q (w 0x1d6220dc29d0532 0x2f40308aef096a 0x107e01d841b06b6 0xb6c20f80c10781) (w 0x18405e841b06b6 0x72201dcbc70076 0x1744dc406183a6 0xd1401e8adc817b)) (q (w 0x2f1c3b782d10837 0x107e5e58bbf0076 0x107a184c30910a1 0xd5c5e5441f853a) (w 0xdbc3c044b1883e 0x1e041b788c0896b 0x23622b9c03b083e 0x74c09d845308ae)))))) (q (q (q (q (q (w 0xf0421486070472 0xb442b9823117a6 0x2f2c01d84b10692 0x1e3a11cc081083e) (w 0xec4e888c10ee2 0x1dc43504607883e 0x181e5e5841f0c0e 0x219a2b9c5731795)) (q (w 0x15340e9849504de 0x1db4489813b0a92 0xec2a985730462 0x107c5e584b10692) (w 0x8c604086070472 0x1e0411cc3711181 0x107c5e5803b0963 0xee14e80810462))) (q (q (w 0x8c62a987c30a81 0x124220fc8e510a1 0xc944448261030e 0x15ce046822284c3) (w 0xacc31688c90ea5 0x13dc0f582610c4e 0x2263ac808884c3 0x1ae203cc07907c9)) (q (w 0x181e01d86bd176a 0x12d45e581dd0849 0x28f225acbcb084a 0x12d4040460f861a) (w 0x20943c044b597a2 0x107a313c357069e 0x7761bd842503ba 0x1dbc468830515b9)))) (q (q (q (w 0x18f639c8b8e8c5b 0xbcc3d8801902dd 0x2b7a350c46908a6 0xfdc5e582b3058a) (w 0xaca355c4b507f2 0x1dc45e546e793be 0x20604086ab096a 0x85406981810491)) (q (w 0x11b417985350a5e 0x34e216803b058e 0xca43b7832711a1 0x2060408bd085e7) (w 0x23ca194c5530f9d 0x12d641c88af139a 0x29ba2dfc5bf1045 0x1aae0a480d10f2e))) (q (q (w 0x1962391c1310101 0x172436747298076 0x1b22389c7130d2e 0x4ec37f86910b92) (w 0x8823c1c081028a 0x2994392478f82c2 0x1c1a3d7c13b050a 0x179c24b8433124e)) (q (w 0x11642c482310b22 0x298c29345238a46 0x78c11045898aa6 0x179e09683e48b23) (w 0x8c2383c80d0849 0xefa118c13b14ca 0x20b22f3c0810bce 0xdd442847b18e0e))))) (q (q (q (q (w 0x107437047c38562 0x2b8c11047cf8cbe 0x14fc24b8b509007 0x5142a98543153a) (w 0x200c32c48298102 0x20a427a84eb03be 0x171c2d387950c6e 0x1fec15485c30b8a)) (q (w 0xc9c179876f0876 0x4ec1f587b10aa6 0x10ec53e48038076 0x51440188d1082a) (w 0x1952401c7b10102 0x200c21648298286 0x4ec42a48038cda 0x10943b9880290cf))) (q (q (w 0x125c22c83289007 0xa145a886930d22 0x7c43368a65130a 0x4ec21f83eb05e6) (w 0x1ec42128081028a 0x2f74335842d1006 0xca605d89c885e7 0x21e600488038102)) (q (w 0x2043d880bd0e72 0x19b449886548f63 0x4ec1f5888594ca 0x1094040842d028a) (w 0x19ac5ee82f30f62 0x20405d837285e7 0x2f0c38382f286e7 0x202179c425101a)))) (q (q (q (w 0x1c8c1f2461f8c3e 0x20ec0828a168e0f 0x1ec6040803b06ea 0x20416581350781) (w 0x231e09b8344918b 0x20441682c5085a 0x23263fb865f05e6 0xec35f8af51425)) (q (w 0x2366442866a91a3 0x204472c1351469 0x19ac4f7888491f3 0x2040a2813b0262) (w 0x51c1268b9f0876 0x23141f5803b0102 0x93617988c9084a 0x2040a2813b1109))) (q (q (w 0x1b3a483c3eb110b 0x734483871710da 0x1234479849509a2 0xefc41b83db087a) (w 0x2e7c47c829b026a 0x109446283eb0102 0x936464824d05e6 0x24ca1dec2cd0779)) (q (w 0x93421644d18206 0x1a3420e868a849b 0x21b6126877a8d1b 0x171a483cabb0b89) (w 0x13fc28085c514e6 0xf240a1872510aa 0x107436e41438aa6 0x1fe432f46dd8dd6))))))) (q (q (q (q (q (q (w 0x154c15285c70c6e 0x2040a386530276 0x934422845711d6 0x20446483fb028a) (w 0x4bc3bc83e88dd7 0xc2c54d80bd025f 0x20443682c91192 0x1bac33642c985e6)) (q (w 0xb2646483fb0592 0xbcc04082c7118d 0x26432f46eb90da 0x1c9609d81df0f0e) (w 0x13c41c083db0c3d 0x261427a87fb0e4a 0xb2432983eb0276 0x21b412686eb0876))) (q (q (w 0x13c604081471192 0x1ad434381430d79 0xec0a2824d09e2 0x2040a3865307d6) (w 0x51447541438592 0x21ec09742c98102 0x2041858a9b017a 0x50a097c8c910da)) (q (w 0xfec336812f0592 0x5843c4412f9192 0x1a5c3808099050a 0x4bc37686bf0e2e) (w 0x4ec12683fb0ca6 0xec0408147028a 0x4be21286eb1192 0x1faa0a1c2850ff9)))) (q (q (q (w 0x21b41798081026e 0x2a6a126c8c907f6 0x241c43342c9826e 0x1a5c384870f050a) (w 0xb2412688850e2e 0x21b446483eb07f6 0x10940978081028a 0x5943ec412f885a)) (q (w 0x4d441b877a82cb 0x1dda126c82d0102 0x107435942f39452 0x19da278c03b0d6a) (w 0x13ba30fc675083a 0x141c1b885330eaa 0x10544c7877e8cef 0x2040a2803b0cee))) (q (q (w 0x1ce4316843b1006 0x20233bc12f049a 0x2f400446b58536 0x20439c86b50cee) (w 0x1a4a05ec803049a 0xa145a88795121a 0x154c15489850b8a 0x19de04081450276)) (q (w 0xb4e04082d312c1 0x10943fb80bd0cbd 0xfdc1fc86e6817b 0x13d433b86c08dcf) (w 0xf6c27984e90e4a 0x34c38c87fb0876 0xec40689c5026e 0xfdc1fc83eb0592))))) (q (q (q (q (w 0x4bc04081470ca6 0x2f612680bd0dce 0x14cc41f882109d5 0x2f605e8424849b) (w 0x14bc36988f90ee5 0x4bc212850507f6 0x121c19f4677817a 0x1dcc06982eb0876)) (q (w 0x14bc51b824d0a96 0x141401d8081028e 0x109433b80bd025e 0x25bc472880c817b) (w 0x1dec040882d07f6 0x1b0a069c0bd025e 0x197c20e8099141e 0x34c212448789e2))) (q (q (w 0x54c3e084ce81a7 0x14cc2a28249092a 0x26142e284f50f2a 0xec2a9828510aa) (w 0x2040a3813b025e 0x51432a866d07d6 0x4bc040896f08e6 0x2f44d58bdd017a)) (q (w 0x18f4316467781a6 0x26ac5ee86770b7e 0x4bc06980bd05a6 0x231a2dfc7f70cbe) (w 0x2f44b7880d05d6 0x34c2df83fb0102 0x191a05ec425025e 0x2bac233845102ee)))) (q (q (q (w 0x2f605e842c81a7 0x10a2097c95f0101 0x18b604085bf828e 0x170c2f4862b06d9) (w 0x39c07282a50ade 0x172413a808f012e 0x1fdc2a981eb141e 0x23541b88882811f)) (q (w 0x14541248534812f 0x39644e888f08ce 0xdb62828a371639 0x144451b886f0aa1) (w 0x145605e803b0eb2 0x2b7441a89cd10fd 0xd4c04082d11182 0x17a605e82d30846))) (q (q (w 0x23427782851421 0xe4c1cc88290caa 0x19b43c089f917c6 0x2f41a9803b0cb2) (w 0x13be41685e90876 0x2f441683570ccd 0x18f641488d88bd3 0xfac1a984ef13f2)) (q (w 0x242a277c82d017a 0x20427786531056 0x108c3b6882d017a 0x2f2277c82d017a) (w 0x207c5f144b18962 0x19de05e80810c8f 0x184a373c82d09de 0x299433180cd079e)))))) (q (q (q (q (q (w 0x1994330866d0cd2 0x1b9c21f81f10cd6 0x17a405e882d06ae 0xf3e31380bc819b) (w 0x1e0a047c431011d 0x1bc434886c901ce 0x196a2f4c081028a 0x19943348655011e)) (q (w 0x2040a2813b0bd2 0x1722047c03b0cb2 0x19c433f866f01ce 0x1ad404786730cf2) (w 0xf3c21f81f10712 0x334316882d06ae 0x51409d803b09de 0x2f43c080bd0102))) (q (q (w 0x197c2778429105a 0x27e4214408f8fee 0x7c605e8353019b 0xe4c1cc88c11045) (w 0x12c421f8a2a89df 0x172641682d30076 0x204277881f077d 0xd4c2e48823072a)) (q (w 0x20b4047878106ae 0x107a047cbc3017a 0x199c277c75906de 0x172604780bd0846) (w 0x2be41bd880d083d 0x10a2309c08f017a 0x2f41ad8627901a 0xd6e2e4808f0cce)))) (q (q (q (w 0x148a2e4c2e90775 0x26cc230849b07e6 0xf342c487af0462 0x1954142813b011e) (w 0x19a43358081028a 0x17143ca85c30c56 0x195443385c70c6e 0xd6c1d08081028a)) (q (w 0x1e541cd85408463 0x154c27b85290c6a 0x194a1adc66b092e 0x2034174891d0c7a) (w 0x2f404083eb07fa 0x8c42148613011e 0x222118c66d0c26 0xfec20f837b06de))) (q (q (w 0x22604780bd0462 0xaca118c7710179 0x2f41a9834f121e 0x23c04482318462) (w 0x203457c897e8113 0xaca1cdc0bd07f6 0xf8c4c7835d01ca 0xec44183bf025a)) (q (w 0x10a43168231017a 0x22072c0810736 0xacc1be80810522 0xdbc3ac881b025e) (w 0x10fc05e897f01ca 0x224047839b03ba 0x196c13b87e681cb 0xe6c40f8080825b))))) (q (q (q (q (w 0x14d20eec08f0112 0x24124812f08ee 0x152410c8293029e 0xcb414881051506) (w 0x1d4c40a88fb07ce 0x107c459837d03ba 0x10a40a280e50a2a 0x224118839b0c5a)) (q (w 0x23c05e80810076 0x1da4072c77b0113 0x2f4195808f07ee 0x7763f186c2825f) (w 0x1854242842f0f61 0x9f40c7825f0b72 0x41407c86cd0d2a 0xf841f282f501be))) (q (q (w 0x1e9c080870506ea 0xd3c1a982b30662 0xd5c040808f025e 0x1b32080c0bd01ca) (w 0x40438687e30536 0x1ba419880810f4e 0xec35e870f0112 0x40605e80e506ae)) (q (w 0x28240f581050d99 0x1c3427a83950746 0xacc08083cf104e 0xec374870f0d7a) (w 0x4bc044808f0102 0x3941a98357069e 0x1f8c3654101817a 0x197c080866906b6)))) (q (q (q (w 0x63c2d942198112 0x3e432988290cb6 0x2041ba83e501be 0x2f41a9834f0566) (w 0x4bc04780e50cca 0x19a2118c12f0c5a 0x197c10c87310fc6 0xd6c35d42198112)) (q (w 0xec10c86690b1a 0x40611881010112 0x19ac080812f0c59 0x406040829b0cda) (w 0x19fc33983a915b1 0x154c40e85290ce2 0x1c4c35f42198076 0x171c2d386370432))) (q (q (w 0x4142d1865f0b86 0x4ec0a2814701be 0x13d41ca84291412 0x4044138781079e) (w 0x3941a7835706a6 0x2f4040803b025e 0x4b2080c089011e 0x22432f86530132)) (q (w 0xec33486590276 0x1a6404c8a0e820b 0x1b0434186d10e2a 0x197c0408145020a) (w 0x1f0a082c03b0112 0xdd4383412d901a 0x2f404784230f02 0x8663b88428825f)))))))) (q (q (q (q (q (q (q (w 0x41404780bd025e 0x864047410581ca 0x394082812f817a 0x39609780e4820b) (w 0x1b72082c6b50209 0x514346848706da 0xfec08080810076 0x22430f808f020a)) (q (w 0x23c08283fb0852 0xd5c1a988fa8113 0xfec08080bd069e 0x1ad4044408f811e) (w 0x392044c105011e 0x2260408089028e 0x2f44068af90ef5 0x1a3424386dc811f))) (q (q (w 0x194c1f5863c81cb 0x23e416808f07fa 0x12fc36e841d03b9 0x40627887cf0cbe) (w 0x23c416839b0ef5 0xc445658878811f 0x202082c0890e6e 0x4143bd412f9676)) (q (w 0x7760478105905a 0xec35e82610e19 0xee05e80890eb2 0x23143918a570565) (w 0x1bfa118c36f0112 0x18dc01d804704c2 0x154c13b82a50b8e 0x8c41b7835f0276)))) (q (q (q (w 0x19ac04480bd0bce 0x404047882d0e52 0x10a4336865b03ba 0xdbc5e0403b811e) (w 0x5142f38231052a 0x2f4040842912fe 0x10a40a280e4808f 0x11c30f8081008e)) (q (w 0x23c416803b03ba 0x181a01dc0810536 0x13b446881df0f0e 0x2f5c1cc808d1052) (w 0x1fec3c08be303e2 0x194c40182d30012 0x2f41ab83490846 0xec33b803b0962))) (q (q (w 0x11c5ed8780808f 0xec1a983570962 0xdd445d4047817a 0x1fdc1858871114a) (w 0xd3c04480470cbe 0x2f401d835306ae 0x12340cb87b8808f 0xcf421e886b0926)) (q (w 0x20409a83c105a2 0xec05e83570112 0x23e3fb865f008e 0x2304187843d11e5) (w 0x10a416983930012 0xd3c044878106e6 0x23c080c0bd06ae 0x1fdc32f80470076))))) (q (q (q (q (w 0x65e0b085e8811f 0x2402f82d50fbd 0x10f440684211406 0x11c047830b11ea) (w 0xd5c1a780890102 0xa6c05e803b06a6 0xe4c485403b8102 0x51c05e87590852)) (q (w 0x20cc15940478102 0x2f4485875306e2 0x20436980b3028e 0x23e419835c80bf) (w 0x1b4c023805f12ae 0x20401d8147017a 0x17e316803a808f 0x2cc02f87531019))) (q (q (w 0x1dec01d80bd0102 0x61c2cc4047808e 0x36c109808a80bf 0x2f8c08041dd81aa) (w 0xec0a3865f0166 0x40605e80470102 0x11c08082190fed 0x2f4040803b028e)) (q (w 0x11e196848c8077 0x179c1f3836f1029 0x2042148131026a 0x4ba080c03b07f6) (w 0x412097c03b07f6 0x41601d882d07f6 0xa6c08080e50c3d 0x414416812f0102)))) (q (q (q (w 0x4060a38b2e81cb 0xec040882d01ca 0xec3b580bc81cb 0x204323810581ca) (w 0x1fdc32f80bd01ca 0x65c137805e825f 0x10f4394854d0926 0x20141df8a33072a)) (q (w 0x1e043fd881f0276 0x154c082829b0eda 0xd3c044803b0102 0x4bc05e80e506ae) (w 0x10a202fc7f70cbe 0xc2c1fd83e70262 0x22401d80e500be 0x20a4329403b8102))) (q (q (w 0x1b2c318841880bf 0x1c42040c6c70d86 0x1be2044c55d0aae 0x2f638586e10832) (w 0xc4a072cba10df1 0x2e643794105864e 0x1e7c05e83d5025f 0xf0205ec03b0f2a)) (q (w 0x1c3a00fc01f0036 0x1952098c5570ab2 0x38c0404197827e 0x20634e86c70d12) (w 0x7c601d8b570cc1 0x1a8c34f87430d4d 0xec07883d48433 0x98639085f30463)))))) (q (q (q (q (q (w 0x1e42148c08d06be 0x1a9c35d86fb00b6 0x240405e42958076 0x9f43b140bd811a) (w 0x1ff2169c03b01ce 0x18fc241841904ae 0x1d1439586150bee 0xec24b855915ee)) (q (w 0x4be13b812e8627 0xcb64fc81450ebd 0xd6e01d8b5915a9 0x10e419788390829) (w 0xb4c32a436d9272 0x198433282f9031e 0x1d8a1b9c65d07d6 0x3945c382f90f5a))) (q (q (w 0xfac1b9870b0df2 0xcb401d82510cba 0x133c239898c81cb 0xc9c4bb84790922) (w 0x299c20a84231112 0x29bc1b688830726 0x1d92072c0e5065a 0xefc441808d0f4a)) (q (w 0x16ec2fb89e506be 0x1b6413e87bd031e 0x1b5434f868b16ba 0x21a21b9c03b0dc2) (w 0x1e7c16986970aae 0x266c17c8419031e 0x155c1ad42d38076 0xb4c349870904fa)))) (q (q (q (w 0x1ef434242d39336 0x1cf42bd8665166e 0x220c1af83d50bf2 0x1d6453388e30276) (w 0xdcc4cd82d3012e 0xec07283eb14de 0xa7a169c66d0cc2 0x6ac2998155047a)) (q (w 0x1244267847309c2 0xc9c4bb8479091a 0x299c20a84231112 0xb4c1b688830726) (w 0x8f6072825114de 0x2382169c0f10cad 0x2cdc2c185b50f16 0x9dc2ad865701e2))) (q (q (w 0x4ec1f586610076 0x197433689f90ebe 0x2272072c23d01ca 0xd7c3a1423d8a12) (w 0xdf617c876286e7 0xdce37083731105 0xec0b0859b0395 0xe8e19587508737)) (q (w 0xea6195832f08f1 0x2dfa120c4730481 0xbe418943cd84ee 0x1e541e686670cca) (w 0x394098831390d2 0x15f21e6c03b07d6 0xb7c4a943cf8076 0x190c09743e393f2))))) (q (q (q (q (w 0x39409883eb079a 0x39c1ad412f8076 0xf8c34543cd84fa 0x21a41e685cd0f2a) (w 0xec13b83eb0b1e 0xf8e09886db0dbe 0x127c18e83211221 0xb7c27f85c1034e)) (q (w 0x9dc4fc85450a86 0x4bc1f1847d0d2a 0x163c2e683eb079a 0x178c43487950f3e) (w 0xec07281310e8a 0x111c0b286868643 0x127428082b9053a 0x116407a80f31336))) (q (q (w 0xd6c2a2854312a6 0xdb413b894b0d22 0xfac1e6812f07c6 0x21a43ca858f0b9a) (w 0x394098864b0c12 0x186a079c03b0642 0x13fc4a589f905be 0xfac2a285430a02)) (q (w 0x21a43ca858f0b9a 0x39409882770076 0x198433580f30642 0x103454b852e81e7) (w 0xfac18940f58812 0xdb2097c03b01ca 0x3cc097899d13f2 0x208c13b88a8825f)))) (q (q (q (w 0x10b20b2c3eb14de 0xbb44bc82b98276 0x17342a184f50a5e 0xec43487950b1e) (w 0xfac0b289f904ee 0x4bc01d88690f2a 0x113a072c0e501e6 0x24b423682cb09c2)) (q (w 0x1932079c0f513f2 0x156c07240f580f6 0x14bc22584e881cb 0xe4c1cc812f8776) (w 0x19b4072866082cb 0x226044871681cb 0x1a4a189c2f908fd 0xc8601d874313ca))) (q (q (w 0xca41df80c1142d 0x21a43cf83208183 0xca633083218076 0x10ec060835b86be) (w 0x3041ad892c8183 0x1972060c2510cba 0x2472194c35f0652 0x3021adcb0505d2)) (q (w 0x103c203840b07d6 0x2a6435040c181ca 0xf3623482cb08a6 0x2d7434f89b703e1) (w 0x2e4a0f8c03b0daa 0xd7c35383bf011a 0x1e7c4cd83210832 0xec3a2857910d2))))))) (q (q (q (q (q (q (w 0xeea0f8c1f10cc2 0x4ec21682e90652 0x1dcc1f580c103e2 0x1b7a060c0e5081e) (w 0x9d41be41f18abe 0x1a5c384862901ce 0x39e01d82510abe 0x39a190c55f0ded)) (q (w 0x2a82073c40f07d6 0x1d22148ca350522 0x39c1904329859a 0x30607280c103e2) (w 0x492073c03b0e55 0x195a0f8c03b0f1a 0x3521bec08d16ae 0x264a1f1c085015a))) (q (q (w 0xa921f9c75f11ca 0x163c2e683ff0e8e 0x101c15983f30076 0x107607280c10816) (w 0x2bfc20383f30ee5 0xfce06080e5083a 0xf541af837d077d 0xec4cd88690f3e)) (q (w 0xa421bec3f307d6 0x101c4c9877308d2 0xfcc1be8aff0f42 0x30606080e507d6) (w 0x302148c4a31235 0x1752060c0e5081e 0xc84207868f0076 0x1dca060c0e50182)))) (q (q (q (w 0x279432a43218ebe 0xeec1af87450bee 0xec09d842d05d2 0x30407283eb0ee6) (w 0x2bfa1bec0e5081e 0xdf433043218642 0x394060813b0642 0xc860e982a28183)) (q (w 0x1aac275822d0499 0xbb451a843b085a 0x14bc3cb877308da 0x394060822d8a0a) (w 0xdf62828890849b 0x17e413a856111d9 0x9841ea86850d52 0x216a130c03b1336))) (q (q (w 0x1a8c13a856111e2 0x4d4130868f0dea 0x28d4216808d0276 0xfac3b9847105da) (w 0xd7c01d85050a5e 0x9341be8aa1081e 0x304282852f0f2e 0x1d641e640c181ca)) (q (w 0x288a072c4070ee6 0xb2c49b83c10042 0xaca130c439049b 0xdf62518941127a) (w 0x1c5a1e6c03b0c89 0x21a21f9c55b0abe 0x2a345b1441d95e6 0xfcc1d181cd079a))))) (q (q (q (q (w 0x1054533813b0076 0x108614d865a883f 0x6cc2664423818a 0x194022804b0372) (w 0x242c040826904ce 0x12dc11a83490846 0x22fc03d82b50896 0x13b41df83bb1106)) (q (w 0xe4c1cc8839102e 0x3041f5841f0562 0x1efa025c10514de 0x2dac5b140658076) (w 0x2df2040c03b16a2 0x1a6438586af105e 0x1d0c34941058dc2 0x12cc37041b98d16))) (q (q (w 0x1c2c20e86ae883f 0xf3220ec03b050a 0x12c3fd83f30102 0x21a405e88e88103) (w 0x190434940bd8076 0x2f45a980e30d32 0x50a05ec03b0cae 0x1abc35386a90c86)) (q (w 0x22b2211c03b027e 0x2e543a1861109ea 0x1a54223c2f910d2 0x108c34c868b0d26) (w 0x299a211c03b07e6 0x50a040c0810276 0x1a2436683130f8a 0x11e636186cb0da2)))) (q (q (q (w 0x107c20e85cf0d0d 0xec1f9829b017a 0x108c485805e817b 0x77c23c81fb017a) (w 0xefc276842f011a 0x2041c983991072 0x12e06083eb0096 0x196a040c3a912e9)) (q (w 0xe4c44140bd8182 0x107601d88de83f7 0xfcc09d84238ff6 0x29bc025836d0102) (w 0x29bc1b681fb14ce 0x111a025c6610096 0x240c0dc44478076 0xec10c88690f3e))) (q (q (w 0x22609880888373 0xf4c2fc85cd10a9 0x1b2c368868905f2 0x4c601d86c70d86) (w 0x6e41b9c3730e15 0x1984441835f0536 0x238c441835f0262 0x25c533813b0eb2)) (q (w 0x29bc02583eb0182 0x4c62ad866c812f 0x25a0dcc55b0df1 0x240c34f40978262) (w 0x240c35344798d16 0xf4c23c82f90d26 0x281434f44798076 0x29841e944878d16)))))) (q (q (q (q (q (w 0xa1415385c30ec2 0x1604243449d8076 0x107e2ad8b71083e 0xa9c09788870b89) (w 0x195424e828506be 0x156c3fd8a51083e 0x3041f58421020a 0x4be025813b012e)) (q (w 0xa140a185ab137d 0x1a3c37986f50372 0x25c1f5812f0df2 0x156c434412f8276) (w 0x15841b941438076 0x11e43cf81430e22 0xd7c09d8421020a 0xfac09786611106))) (q (q (w 0x41604b8a6f0182 0x299a097c16517b5 0x29bc04b812f020a 0x2cc40ec40978096) (w 0x27344bb83a308e6 0xdb40fd84151106 0x4160258a6f012e 0xcbc08287411045)) (q (w 0x220c0fd89cd082a 0x29bc025809706da 0x10242068ba88097 0x4165808a74812f) (w 0x12a097c0b71275 0xd7c4774097812e 0x50e01d83bf0782 0x59636187430d95)))) (q (q (q (w 0x162c0468a35096d 0x294409d803b07e6 0x1d64196875f0432 0xd7c025840d13f2) (w 0xfcc21d8839115e 0x270a0dcc3eb012e 0x6e420689f90eb2 0x25c21d88390096)) (q (w 0x1acc5298674812f 0x29720dcc03b0d3e 0x18fc189853f10c2 0x17d43b087b50c2a) (w 0xbe41e783d30506 0x24b2142c03b092e 0xd7c196c409081a 0x1b4436686cf050a))) (q (q (w 0x11041f586c30d96 0x29ec3e5428587e6 0x1b6436d81d316d6 0xcbe01d86e10dbe) (w 0x37c137818704d9 0x15e409582a3038e 0x16c0e985c30efa 0x1c1439585550e8a)) (q (w 0xa6c19787430d4e 0x139c1af83f307d6 0xb2c1e0808d0076 0x27e2196c9f9065a) (w 0xa1414c832d049a 0x936060804b012e 0x3ce204840d01e5 0x936330804b049a))))) (q (q (q (q (w 0x592142c0930ca5 0x1b5a0b2c08907d6 0x1b7c5b886db13e6 0x74c382432d8dc2) (w 0xcb43a18295852a 0xfac14c872b0c42 0xd7c0b2829b0112 0x93421d8839115e)) (q (w 0x59601d80c1012e 0x16c0e987910d6d 0x22414d86a30532 0x1b1c01d86f10dea) (w 0x25c06081650daa 0x15642234165849a 0x1b3436186cb07d6 0x15cc51a432d8da2))) (q (q (w 0x15d4275852f03be 0x1acc324864b09ea 0x2dc42ad82990076 0x2d02197c43b0dc2) (w 0x1784046833714f6 0x17e42fa81430e7a 0xec10c83d300b6 0x524174842c8287)) (q (w 0xd7c27981050776 0xa6c14a82f90286 0xcb44fc832f0876 0x25c12681650182) (w 0xa6437283eb0096 0x50e04b80c1065a 0xa6c3c8805b0d45 0x74c01d82990d6e)))) (q (q (q (w 0x1bc406086c70daa 0x50c37a86f90ab2 0xf4a04bc097049a 0x4141af84e7111a) (w 0x2952060c03b04da 0x72c32b86590cf6 0x1e7c3be80c1030e 0x294443485550372)) (q (w 0x4ec08c81490076 0x9843af811307e6 0xa644fc87590536 0x102405e809707d6) (w 0x12d2060c04b081a 0x14f2089c43904c2 0x1b5c4a981d308b2 0x21a43ca86e10db6))) (q (q (w 0x1cac31986210b86 0x1e4208cc03b0112 0x1af4354805b0ff6 0x2daa0a1c03b0dfa) (w 0xd2439d41658076 0x74c0b2813b085a 0xec04481190286 0x18602d80608233)) (q (w 0x1b7c356870f15ea 0x2242aa877d0232 0xfac16f829b0076 0x25c0608113017a) (w 0x2f414c804b13f2 0x292431285028113 0x1962060c75908e2 0x1fec52886630f22)))))))))) (q (q (q (q (w 0xa6c372803b01e6 0x2f420489f90182 0x12e02580970112 0x12e02582990179) (w 0x22637e81610d79 0x198204bc3991045 0xec325404b8096 0xf042a389188183)) (q (w 0x8940ef808d09d6 0x3040b085750442 0x2d02079c43b0cc6 0x1dca089c03b0f1a) (w 0x39602580e501e6 0x394079c55f0cd5 0x1d0c33040e58cb2 0x24b41af8aff0cca))) (q (q (w 0x1974203840b07d6 0x24fa08cc04b01ca 0xefc27985b1011a 0xfac3a1835f0b1e) (w 0x2bfc21d86650076 0x46432e80e50cc2 0x98415940e58cb2 0x12c21c89230816)) (q (w 0xa3423a89928233 0x102c040837d0512 0x1112040c04b080e 0x198c0b0866b08b2) (w 0x1fec15485c70cce 0x46405e808115fe 0x17a040c65901ca 0x1dcc0cb865706b6)))) (q (q (w 0x12c20780810096 0x39601d88488103 0x50e025822d0101 0x314244810d04d9) (w 0x1aac51b813514d2 0x28d41bf84e5085a 0x1dcc2978aa105da 0x292c08c8505017a)) (w 0x103c02580810286 0x12e05e82990096 0x2a3a040c1970cad 0x2f6025888303f6))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(15,14429577351),(17,14430126215),(20,114910240514182),(29,95),(32,8486466158036507517062),(33,114363102224523),(35,1058470171273437386),(36,41875550224947326862711508553375645834),(37,1094496220117393614),(47,10470228001),(48,1360149215174770719),(50,8590426144),(51,963870386419859607),(57,64079857652130375701569672),(58,121508115734677),(60,8117553798962190827654),(63,133605830647955),(64,10604478497),(65,950361788171845811),(68,1080990366620844071),(71,1080978823360086176),(75,9187559539076595622088),(85,100615582834826),(94,8486497689285240144072),(96,3440768),(100,13577366650333038239821),(102,13423083677),(105,76171514199766513923932342),(110,6789158511833712328838),(114,576511335945879578),(115,3383424),(121,2031745),(122,102266997989527),(123,27202970889757340920266758),(125,1094495670428213395),(128,139102919057561),(130,7933045807684426907800),(131,1094495119531794579),(133,837756402579759239),(137,2914833282518483197974),(139,8633787858466026315806),(141,119859249930267),(150,8966171582546465898696),(151,127008022667399),(152,2064513),(158,86871888822305),(166,222104838832168),(173,51512250251405556027141965318572883978),(174,13208413748962376736809),(190,1085495067505270953),(191,128105185681579),(203,10469253151),(204,1058470170803527819),(206,128655344099471),(216,1085497266528559277),(221,1135041812513841332),(234,224857711607857),(237,1966257),(238,64078972100324597892792456),(240,11585118260682304167978),(244,11437247068317056942099),(248,2029313002488157388822),(249,92487031332919954129707026),(250,34456525915544701768908806),(251,9335147005214604058805),(252,1139544311555645621),(280,12765561280206010277919),(284,1094501717474189519),(286,1121529914053157045),(288,136905372393641),(295,3449203),(306,9335147000265996673211),(316,13892845725),(320,224858516987944),(322,83566574952471),(323,37478951172067865624117276),(328,1139543212648112304),(331,38689869460746878073749542),(341,30830707804499984368852998),(347,27506272508047443628711954),(348,1703969),(353,4178636939805184104236677517795350),(356,8670956117324985540767),(361,86867525984283),(377,8966158071747718054092),(383,32039412254177976394006534),(388,8634067138824709456011),(393,109412398870107956041179215),(395,599233709292125307270466224332),(399,12322848430735546228806),(400,175930451304508),(404,118210990121095),(416,936862535235256395),(422,378346904155160648),(432,27506272503543844001349638),(454,61479310120983581885907971940762877992),(459,7859263322892843270280),(461,576517380843585550),(465,132505983885488),(468,9150670554528803823816),(470,1360145915297710094),(478,968389382095683719),(481,968389382498336903),(486,70372771102752),(494,133055739748507),(495,1058466873409667279),(497,7932820613957418115208),(511,21475762208),(512,121510733349021),(520,139103053611165),(521,37480832969660159670714408),(523,12618090910408166268950),(524,12765628834750780792858),(525,69823399119559065517736070),(526,8590327840),(529,16107175968),(548,1612345298024710199),(554,1094503917571063974),(575,13356005721448725102666),(576,1914089222441812010),(609,1657386792527921232),(616,1058466873409265803),(622,1035941176207327271),(625,134705611301043),(626,9187573052623585460403),(631,72846414698920232821072078),(636,8195009592078595304595239553302568),(638,13651153627726985224245),(641,136905372541104),(646,1139544311555596466),(651,1139545409590984885),(652,9335169527061367193780),(654,9150404784419448447030),(662,76473745654669618575777965),(664,1139547610493149365),(670,7627097173532180577970737516093488),(682,28455207006),(689,213856219643910),(690,8486466158039661658246),(691,100061396852759),(692,213308745809960),(693,34456525915544702910005266),(694,222652312666118),(695,224851335921670),(696,224853617901608),(698,3449143),(699,4722875446807511826464),(700,3514655),(701,3547451),(703,13208332681419566997559),(709,4722789838828884639758),(711,28992077918),(712,1396179110094872614),(713,990912328437547147),(714,164380478373928),(718,255044061059643080644877484046),(719,3547439),(720,34456378341592113233592338),(723,3383607),(724,936862532081139847),(726,9187577560622870315190),(727,4722848419710847377458),(728,3547447),(731,129204025663563),(734,129207784136843),(735,14765252761),(736,175930249535536),(740,118211594559689),(741,38689094431744367366684686),(742,3547457),(743,576512433041326102),(744,3099395317538511470598),(745,218258695880776),(747,10551929453568162258970),(748,224306009833544),(749,10551929453568162258958),(750,1139539913509396685),(752,3481935),(753,3514703),(754,27506272503542194532073478),(757,3449175),(758,3514711),(760,1121528813870252208),(761,2842911),(763,3514715),(766,4722762847470307696671),(767,986403780672577675),(768,1824024375511933004),(772,3449191),(773,3481959),(775,8929210537655454359691),(776,3416427),(778,3481963),(782,15053101672080754696236),(785,76472675234545006568734752),(787,14698479776),(791,9335174031210683621558),(795,3449209),(796,1040449725315760270),(797,623996742093032377856596467912),(804,4722929496601989464156),(807,38689869442725882091987023),(808,1441222253462421533),(866,9150548933144977547322),(887,164378196393990),(908,113813011112078),(909,3383583),(910,2629919),(911,13208413754460270542886),(915,1094503917638443206),(918,132505379938511),(919,576527280542302296),(921,1058466873409683663),(922,1117024664621293736),(923,1094495670428688586),(924,118211460325511),(926,3547423),(927,1360143716006101034),(930,28723642462),(931,1080949679992578107),(933,10551947470165694996494),(934,1360145915297792014),(935,1094477525801844870),(937,118211527385238),(938,837771247731761298),(939,1139543212648366288),(940,16174973137),(941,16174932128),(942,990912328639307915),(943,16174882976),(947,103916265373864),(950,16980238496),(951,1040449725382910154),(952,121510733422799),(953,16980353224),(954,76472638732920062094139546),(955,133605361377478),(958,3481903),(960,14228791503),(962,120407194820742),(967,170431214968882),(968,4722830405312002261006),(969,139103053766856),(970,3416445),(971,139104933011640),(972,120410952876179),(973,1139547611231699122),(974,1094504467595583658),(975,3416411),(977,1139547611366039785),(980,139104933011688),(981,936862535235387526),(985,9150670557827942449320),(986,3481969),(987,1139539913106604205),(989,1040445877024571527),(993,8966171583096624423118),(995,986406530055766216),(996,616564261504849560192244039702),(997,4612194984015461744688),(998,576527279736995928),(1000,98967926169768),(1001,1139544862318485724),(1002,9187582064219141841068),(1003,17833685210871661313736710),(1004,1918659564040838266886),(1005,3947837442596651810822),(1006,3416435),(1008,8670987648569691422859),(1010,1139543212648317098),(1012,851282596369686674),(1013,9298244509316563935374),(1014,1094503917638443174),(1015,132506722140336),(1016,9298248997517256466510),(1017,14698537120),(1018,16175038671),(1021,1966129),(1023,9298276039463032750258),(1024,116008879734918),(1027,1094502817254269082),(1028,13577366650333239574576),(1029,968390482010407062),(1030,14832853192),(1031,968388282987135177),(1032,120960239001757),(1033,116562259968199),(1036,8154429270512010625174),(1038,13872528070710125060121),(1039,14765252759),(1041,1121530463741853896),(1042,9335147007963584700620),(1043,9335151511563212128460),(1048,1139539913509134509),(1049,1679520),(1051,133605361377430),(1052,133605831188693),(1053,1094498968963555482),(1054,1058466322915647686),(1055,16712106153),(1056,120410617782426),(1057,10551929440923711389721),(1059,563016481593081944),(1061,563001634427633696),(1062,27506161805062804009533446),(1063,127007620407462),(1064,8634067138824709456076),(1065,28411786127989469291397134),(1066,175930249314333),(1067,131955691208861),(1068,995415378779332754),(1070,936862535235461278),(1071,114363102093451),(1073,623993417178057513059625566343),(1074,1085494518957400233),(1076,27918336094),(1077,1058470170803519626),(1080,76171292834334579537576138),(1081,102266125508755),(1082,4722789854223926706202),(1083,4722789853673566847002),(1085,114363102478471),(1086,1085496717511090311),(1088,1950088878576943126),(1089,1035946125889749192),(1092,1941709),(1093,13208413754460270772294),(1095,136904701657257),(1096,9187577560622870356153),(1097,1121529913046130869),(1098,65894353303314524758671559),(1099,73450914556265487358607560),(1100,8560329705974331457736),(1101,1040455772629557383),(1102,136905574195431),(1103,936862535235461255),(1104,1139547611231781084),(1105,11585037213481465954335),(1106,8671005660219757420744),(1107,1139544310817661106),(1109,12765561280205473407007),(1112,1121528814004240556),(1113,131955691233486),(1114,8707921672962785788108),(1115,91284894117785883143143462),(1116,139104530301141),(1117,1058466323251216591),(1118,139104597409992),(1119,98416425255046),(1120,127008023134415),(1121,1121528814205984976),(1125,76473708761179823500034248),(1126,133605831123122),(1127,1139543212782157992),(1129,8634058125577939419334),(1130,1121529914053157077),(1131,26297235985448724523532298),(1133,9003105606939157643476),(1134,4206335084793312657414),(1139,133605361377485),(1140,4722789838828884672534),(1141,10470006845),(1145,9298240006267967611082),(1146,76171182131347190535807180),(1147,76473450479738995181469900),(1150,120960977551387),(1151,9335174027361318961352),(1154,1139543212648267957),(1156,1062978719844114637),(1157,118211594150041),(1162,1085494518957662409),(1163,1121523315976626377),(1167,76171477315286115515269330),(1168,1094504467595583690),(1169,1139544311555875029),(1170,116008611299462),(1172,1085496717980950733),(1173,8892371099301170544844),(1175,213864339881990),(1178,134702188298408),(1179,127008761258150),(1180,73450951463264434129682638),(1181,127008022642823),(1183,170436315242518),(1185,118207768879242),(1186,8929215044004330766538),(1187,1090000317138518221),(1188,132505916833952),(1189,1441220607819079721),(1191,1845914700889494800027447644577810),(1192,136905506611381),(1193,940931148534689195368192213052),(1194,13208386729564038815782),(1195,1089990971021205705),(1196,1089998118048161993),(1197,1135039612953878729),(1198,116008611340426),(1199,127008022716551),(1201,1044962122311057576),(1202,127008023060630),(1203,1121529914053189863),(1204,12618090908207934595091),(1205,1085496717980852429),(1206,1121523315976560841),(1207,1135044011537268957),(1208,9298280542513911357661),(1209,1135044011537342665),(1211,1085496718383546573),(1212,1441222257891827744),(1213,1441220604195110944),(1214,1139539913106481325),(1216,4722888963654916227154),(1217,13208990287230585585702),(1219,1139540462862180509),(1220,1139547611097555113),(1221,1139547611365474472),(1222,11879669928),(1223,1679563),(1224,1085481323207401670),(1225,1139543212648366292),(1226,1121523866068074678),(1227,139104597278893),(1228,986403230916862106),(1229,711654509138894875),(1231,1040449725651320982),(1232,8929215044004330725581),(1233,1058462474557808840),(1234,1139547611030405333),(1235,1103511116020621519),(1236,986399382491603083),(1238,5132063720829772909830683879964879),(1239,1058470171206344843),(1240,1040445877025063113),(1241,14020088512500852293692),(1242,109415461452963107158966287),(1245,133605092679827),(1246,1121529913046376658),(1247,1441222257086529568),(1248,1058460275534569670),(1251,1085485721589465289),(1252,133605092409491),(1253,76473708765689471985008826),(1254,121510196502728),(1255,1044962121035997319),(1257,9335169527061703000269),(1258,136904701190297),(1259,130306356682952),(1260,936862535436583047),(1261,1441220608355901472),(1262,118211594543305),(1264,4722789854223926640666),(1265,139104395944143),(1267,74962367014719950362837190),(1268,116009685147786),(1269,118211392749703),(1270,1094503917571096746),(1272,37783396483989687744757812),(1274,26038665265),(1275,1824007878944710662),(1276,14832697501),(1277,13960282269),(1278,1441222253462593568),(1279,27112407089),(1280,139102986346675),(1283,7674777890847317901446),(1284,1139531116342476954),(1285,127008761233447),(1286,118210788909194),(1290,1094498968695120058),(1291,8966135548799832473746),(1292,130304208887976),(1293,1094498968963571890),(1294,1094498968963571893),(1295,747734221765796387574675292166),(1296,73450582456316567458594962),(1297,1040455772025569414),(1298,1040455773166624934),(1299,986402131404865678),(1301,8523413693780991590534),(1303,576512432571498534),(1304,1396179110363324454),(1305,127008023109782),(1306,128107534688406),(1308,127008760782983),(1309,138550948626493),(1311,113808983597131),(1312,1089992620221554834),(1313,995409880751382670),(1314,1139537714150498503),(1316,1121528814205796553),(1318,129207784546474),(1319,10603847695),(1320,13825720335),(1322,576504185160458262),(1323,129207314784410),(1324,9335137998015013798060),(1325,1085496717980573866),(1327,12322906976431257542726),(1331,1135026967093182620),(1332,1139547611231781052),(1333,8486321992267675230262),(1334,9335151511563211866284),(1335,1135028616763613340),(1336,1135026966354985116),(1339,1058466873409249419),(1340,1310801),(1342,133605831123152),(1343,1058466322848104590),(1344,1085494518957547689),(1345,139104060244156),(1346,1121528814205984944),(1347,7490215850328657715346),(1348,16175038676),(1349,1139544862318485692),(1350,66526762106912),(1352,1630362445917470779),(1353,8892398125847945208020),(1354,100616858067082),(1355,1121524415823773900),(1356,118210789040295),(1359,134704335896755),(1361,132505178193935),(1362,1121514518809747640),(1364,1139539913106628796),(1365,1121531011081502901),(1366,14698152093),(1367,927841589400092687),(1368,72544293924475519219761333),(1369,13208337187767973437495),(1370,224308023345251),(1371,981899631557959818),(1372,9298194954321929101383),(1374,9150666051479267508390),(1375,1062978719843827884),(1376,76171182140359338062487722),(1377,9335151500564874297500),(1378,8671005660219421343883),(1379,9335137998015013822650),(1380,1099011914909573335),(1382,990912328102273181),(1383,1058466323049701515),(1384,136903225057464),(1385,4612231017210527318076),(1387,8486430102296889712670),(1389,936862535571259531),(1392,136905372401833),(1393,15435489319),(1394,15436529703),(1395,981870484633411611),(1396,708167594684214036332414230542),(1397,9187564043226314096808),(1398,16980181152),(1400,7896044219949998620695),(1403,233104854622302),(1404,1094495120404390089),(1405,1396163716931960863),(1406,91282533493058972573630478),(1409,12322888959833724805134),(1410,13959946393),(1411,4722911480553876996184),(1412,1058466322915647623),(1413,17833574498879822037737478),(1414,1085496716705767594),(1415,1085496717511073962),(1416,623997044324487276566826049740),(1417,16174932061),(1418,8966135553199758000274),(1419,1035948325181448397),(1420,1751930493697449994),(1421,14765686991),(1422,1139547611231649980),(1423,1139547610829095133),(1424,1693419988130340967),(1425,175930249977915),(1426,170427993702441),(1427,16624648679264642234662918),(1428,16624648679265192862998538),(1429,222653185146895),(1430,1139543212648169648),(1431,16980336800),(1432,129206173704365),(1433,1139543212715114672),(1434,563012082136997920),(1436,1085495617529675945),(1437,14765252765),(1438,85768014127131),(1439,10552357313124948500506),(1441,10551929466762301792281),(1442,62128715694112),(1443,136905573703833),(1444,139104932503705),(1445,9335110971468507898056),(1446,32039965665507386935296006),(1447,38689869460746877604061239),(1451,38689094625413994817773590),(1455,4612109406824099479583),(1456,136905372786872),(1458,102260688543771),(1459,10552375329725635362847),(1460,2029376062228789387274),(1462,38689869402176441069002778),(1463,136905506594969),(1465,11544100917),(1466,1040430481513177223),(1467,13208386729564038815799),(1468,777502516148493539412584661112),(1469,85765866643483),(1472,9298140900131283918875),(1473,86446239720583333241151510),(1474,8117553796212875042955),(1476,1103514962096447634),(1477,8892371099301170503838),(1478,8043618171433854951451),(1480,126457193234599),(1483,1085484072322023566),(1485,1099011915513651410),(1486,136349643120727),(1489,8043618171438351753274),(1490,8486484144393913065499),(1491,138546049294443),(1493,981871590654828571),(1495,1058466873409659027),(1496,76171182131347190535807123),(1497,8670987648569691291786),(1500,1094498968963309715),(1502,851282596570955932),(1506,118211393020039),(1511,72846488553444473883279498),(1514,118211594346675),(1518,16980246728),(1520,133605092925590),(1521,1094492920978464918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x492062c7f10dbd 0xec094410d8076 0x49601d83b08233 0x4aa093c03b024d) (w 0xec1eb41298076 0x4d601d83d48257 0xed20a1c03b07a5 0xec1db41658076)) (q (w 0x7ee01d83b28373 0xcda10cc03b07b1 0xec19c422d8076 0x98601d8334849b) (w 0x162a146c03b0675 0xec2e542958076 0xcbe01d8852865b 0x173a19ac03b108d))) (q (q (w 0xec39743378076 0xcee01d858e8673 0x1d121adc03b10d1 0xec2aa436d8076) (w 0xdf601d887686e7 0xc7a1d8c03b11d1 0xec425431f8076 0xa5e01d82968767)) (q (w 0x19221dac03b1301 0xec57443b78076 0xf4e01d8ad2879f 0x2a321eac03b10e9) (w 0xec57b43d78076 0xfce01d85ae87b3 0x2cd220fc03b0f95 0xec51744218076)))) (q (q (q (w 0x111e01d8790888b 0x278223ac03b0b39 0xec5af44798076 0x122601d8b44890f) (w 0x2c1a24bc03b16d9 0xec5c1449d8076 0x12c601d87cc893f 0x2d5a161c03b0585)) (q (w 0xec31144b38076 0x2f640680bc8077 0x5520b2c5ed02c9 0x1f5429a423d847a) (w 0x292423881b50a5e 0x2cc426744b58a06 0x12d43b944b7894e 0x1b2225ac4070eb2))) (q (q (w 0x1fd213ec69104fa 0x132445a44bf901a 0x8540dd44cd86b2 0x922270c89d16c2) (w 0x12bc4614249842a 0x90428881550eb2 0x932120c531113a 0x28d423b44e780b6)) (q (w 0x13c6070812688ef 0x1be1c5806f0ba1 0x22720d8c4af0361 0x6d42f8438b8a22) (w 0x9c415141b59186 0x6240c6856d029a 0x7240e3815902be 0xcea281c5cd0b3e))))) (q (q (q (q (w 0x148e09485158e7a 0x1d6214807501a9 0x254a298c40f0851 0xcec07385cd0c7e) (w 0xd6a2a9c55b04ee 0x63c1be45558f2a 0x16142ba8afa8aaf 0x15ce3cf82188ab3)) (q (w 0x232a2bec36701c9 0xac41ac897708d6 0x2ce44c94581855a 0x9861a482608b07) (w 0x15322c4c3670431 0x144c299858b8422 0x163e2f982188b1b 0x234a2ccc5110a5d))) (q (q (w 0x11cc0be459b948a 0xd06026834082fb 0x14d22cec5610ccd 0x91429b45a382fa) (w 0x6a40d2825e848b 0x18e0318138834b 0x2cea045c08b01a9 0x1d7c57641a9881e)) (q (w 0x11c42648bdc8a6f 0x16be01685628b57 0x16742d58b1f1511 0x16742d585990262) (w 0x1d6426545ab8262 0x4c42ce85ab0b32 0x1e8c23888bc8b33 0x4c42ce85ab0b32)))) (q (q (q (w 0x12bc4c340f381e6 0x223c4c4843e8263 0x8b22ccc4730f52 0x5522cec4250692) (w 0x144c32e872d036a 0xe2e44e838b0b32 0x14bc257817d1315 0x233a0bec4cb0a6a)) (q (w 0x5f22d5c17d08e6 0x1d3433245b39162 0x9b43be865b0b6b 0xc14022804d06e6) (w 0x1444159885f008b 0x3cc101852d0a66 0x10f43f281b3039a 0x6c426781ab14d2))) (q (q (w 0x5f423885ab0b66 0xa6410280448407 0x3cc28882b310be 0x14b4299404594d2) (w 0x6cc0e68203008a 0x6ac534843d0fca 0x16cc0d88009099e 0x1160be84710b56)) (q (w 0xa740d9c327140d 0x152c2a785110566 0x1ac2101c00708e2 0xc1657e86c9088e) (w 0x153c2888a430565 0x1df4182804d0a96 0x73423880f306e6 0x1f940be80450406)))))) (q (q (q (q (q (w 0x6ac0d88a69087a 0x80e2d584cf0b66 0x144414d81b30565 0x1c101854b0a9e) (w 0x6c40be8471008a 0x21ea022c5ab0b66 0x144415981b3864e 0x5f4238854b0a9e)) (q (w 0x16ac2d981b1008a 0x6c61b38134808b 0x14cc10887730a99 0x5f402284710a26) (w 0x5f63c9854c808b 0x112101c3670371 0x144441f40458716 0x1161ab8044860b))) (q (q (w 0x22d21c5c4a31505 0x1972296c48d064a 0xba422745ab808a 0x1ed41b9444f9132) (w 0xf2404a81fa8b67 0x16e60a088428793 0xa322ddc5ed0371 0xebe2f18129075e)) (q (w 0x6e22e2c05b0251 0xcce10c81290666 0x22a2e3c75f0199 0x112c297408b855e) (w 0x14bc12485348897 0x172e30a83728493 0x173e0a9851314d9 0x8622e8c1490b8d)))) (q (q (q (w 0x15542a245d585f2 0xaf40b2836c8aab 0x155613b855482cb 0x179e1f08a8707c9) (w 0xd6a2f4c0bd0849 0x172c24245f181e6 0x1a3c4558688890b 0x3c436645cb8d0a)) (q (w 0x220419d45f58dea 0xdf60f5837c8bf3 0x123a303c1d30389 0x267a309c54f035a) (w 0x3cc20e461b86de 0x1e4c4d387d28c3f 0x1f82311c3550e5a 0x1dc06c46258616))) (q (q (w 0x18a602d828c80ef 0x80a315c1d31011 0x26943c04203857a 0x18c60e986a88c5b) (w 0x1c4231ac0f306d9 0x74c36d463d83a6 0x190e475866c8c83 0x1b4434c84f10d5d)) (q (w 0x145628a874a8c8b 0x2292323c2430a69 0x102324c78113b2 0xc941a240418006) (w 0x13c432a464b868e 0x5c45c8889e8c9b 0x19be5ce865e82e3 0x5f2338c4031341))))) (q (q (q (q (w 0x28220bec2af0a22 0x13a233bc2af06de 0x65452d467b8a0a 0x1a1615888248cff) (w 0x25e2201c40313a5 0x15844df46878ab6 0xc263ae83088d17 0x22a1d4c2ad0751)) (q (w 0xc3d5408b85de 0x15862b085768d1b 0xea29ec55d0a79 0x3cc153403b8abe) (w 0x15de38d85c30abf 0x155224ec55d0939 0xd5c26645558ab6 0xc961928424899b))) (q (q (w 0x28322adc92f0ad1 0x28ac51282d10006 0x1c644eb83428abb 0x98617a82608ad3) (w 0x1a3e31a8579093d 0x49a07ac0f509d9 0x22d209ac1350be6 0x5fc26545f38972)) (q (w 0x2934252852d099e 0x132e07885d482ff 0xf3e1e78b8d024d 0xdfe1bf81ff09e5) (w 0x23da2eac79f0995 0x15e4093469182fe 0x2c740db88a08d27 0x1aa402d86da836f)))) (q (q (q (w 0x49615e81248d2b 0xacc28582630a99 0x1a6621283bb05d2 0xfa61f38a4107d1) (w 0xc3c1c189e900ed 0x286424940778616 0xc344d4448d891a 0x142444985ac8927)) (q (w 0x8c18880788a13 0x123203cc73706f6 0x1fec1e646a18a12 0x1cb456d89c68d47) (w 0x90c29946ab858a 0x1ad6126865c8d63 0x1ade2058407152d 0x36e06d821301a9))) (q (q (w 0x1b1c071899b0d11 0x141441f421395ce 0xebe2bc83ae8d13 0x11e2365c5670761) (w 0x22e42c146d3831e 0x2cf408645838946 0x1bdc40e8678821b 0x15ca33cc0f30dc6)) (q (w 0xbe42f88635075e 0x74c26243af80b6 0x1ce420d876e8ae7 0x1b760a086528837) (w 0x25ca2c5c2150b15 0x14c1cd46e389a6 0x27c0f446e5831a 0x184e255861283d3))))))) (q (q (q (q (q (q (w 0x2c743cb86890ecd 0x1fe21c807e8dcf 0x10e41658a0d126d 0x5fe494817e8dd3) (w 0x1bae07385c30b81 0x2042376ca6b0d75 0x178c14646f393f2 0x165e2cb81928deb)) (q (w 0x23da0dbc1b70dcd 0x1fea373c4a31212 0x174432946ff86ae 0xa8429e41418282) (w 0x1884319863f12a6 0x1c1e22c80e70b86 0xb1c469885d08a9 0x55c3f647098f02))) (q (q (w 0x294418981c90cca 0x181421a87090cba 0x14f422b84630502 0x18cc3be86150546) (w 0x39c1b985c30c42 0xb7c383866303a6 0x3cc335866d13f2 0x10341f581410cce)) (q (w 0xff43308409081e 0x1cca189c4d30102 0x29fc1ba810b0802 0x16cc263410b855e) (w 0x10d60e6841c881b 0x6ca231c30310d5 0xe7415941b38656 0x192c06c8ad10a66)))) (q (q (q (w 0xec434e40d982e2 0x3cc211417195e2 0x17d42dc867c8657 0x2c2c421439d8d52) (w 0x1aa40e881cf13fa 0x173424483cd0cfa 0x119c4e744238676 0x14f62f681fa898f)) (q (w 0x14ca2d9c4c70ccd 0xdd428384ed0452 0x108433642298566 0xd3c43d45b98cb6) (w 0x273c23682290602 0xc0620686668453 0x20f41a4845701e6 0x273c16a84c70ff6))) (q (q (w 0x8a644d8229087e 0x6ce21281b311a5 0x10a409d85610b65 0x76c3fd80490812) (w 0x1a1418c8347033a 0x6cc1a48781069e 0x5b422a895102aa 0x273c22b846f05aa)) (q (w 0x131c11482990006 0x115c3fd83008093 0xd2426389cf01e6 0x6ce0e9841c833b) (w 0x27ec1cc86b10295 0x2704159842d084a 0x12421f829d033a 0xb544e7889b08da))))) (q (q (q (q (w 0x9400c80d88093 0x12411d801d02ce 0x105200cc243016a 0x10b42128149064e) (w 0x19ec4de878110f6 0x642718a9f1712 0x12400282430a66 0x1abc5c088428033)) (q (w 0x2c4c2aa401d8d06 0x73437f84cf092a 0x2c13b897b0846 0xcec2e686350af2) (w 0xcc402240b581e6 0xfac20785ca81b3 0x9d443d82f5084a 0x7406c84230c5a))) (q (q (w 0x18d42bc85f7016a 0x197c02480f30016 0x1a3c34e400b8032 0x2e00c800b15e2) (w 0x2c09d82790279 0x2e5e2829d0032 0xff451d8081054d 0xcec21285cd07f6)) (q (w 0x2c3fd829d01e6 0xecc33640198532 0xf940a480df02e2 0x208c1ca813b0bce) (w 0x2034159862d0852 0x2c5c3fd829d01e6 0x2f1414c800b0092 0x6600c8353000a)))) (q (q (q (w 0x1fd40228b171621 0xa64005801910fa 0x2e0248331178a 0xf0a00cc01b0b51) (w 0x10c248401b8186 0x61423d401d861e 0xe3c29f404385e2 0xa042ec84ff0672)) (q (w 0x39c31f85c30546 0x39c31084c108c2 0xa8c25e8540808b 0x2d6560848e8093) (w 0x30e51183b9142d 0x4f602582d10835 0x12c09e82390e59 0xefc07a8532827b))) (q (q (w 0x66a07ac3710a0e 0xd445868303096e 0x59e23985a28297 0x19b20b8c5c91105) (w 0x112c1dd41858d0e 0x13ec21983b4833b 0xbe42b6884d0c06 0x28cc32f41db85f6)) (q (w 0x189a114c08d014a 0x18945d942398ebe 0xa5430a89b4854f 0x9540fa42f186e6) (w 0x95603486ee83eb 0xcca180c2910715 0xc02181c369013a 0xb1c4c8431984de)))))) (q (q (q (q (q (w 0xcce0788128864f 0x174c0f3836509bd 0x104c30b86190ac6 0x69c0ba84bd0942) (w 0x111417180310022 0xcec2cf89550396 0xd6c3ee83730c16 0xc62188485063a)) (q (w 0x43e088810f1365 0x1094544837102e1 0xabc35541118fea 0xe641c984ec82eb) (w 0x4f61fd813c834f 0x1a6403d82350401 0x229c1b88a01077e 0x4f42128a8906b2))) (q (q (w 0x6dc35b87a8827b 0x12c57c880c83cf 0xb8e22a8668846b 0xc7623c82a10889) (w 0x7ac51881bd04b5 0xd4e50d8668869f 0x166a1adc0af0115 0x139c32e436587f6)) (q (w 0x1f6a1c7c5870bc2 0x29421ccc1ed03c6 0xaca1e1c04d068a 0x4ec21444099112) (w 0x7c607181f08827 0xd0a20dc3fb07c9 0x13cc334434386ae 0x4b60968668883b)))) (q (q (q (w 0xd7c21784d70839 0x112e176835c8847 0xcca22ac9390cd1 0x1a4c1b6433380b6) (w 0x11864e4866886db 0x8f21b2c40b06c9 0x3cc15141b5836a 0x7562ec81d5047b)) (q (w 0xa8e079805b06d9 0x1032190c0f30641 0x1b7432b436d81e6 0x10e42668896881b) (w 0xd9c27b83b488e7 0x9dc12e448f81e6 0x126c1db44a181e2 0x8621dbc0f307de))) (q (q (w 0xc0a077c0ef05f6 0xadc116430381d6 0x247c2878b9a856f 0xc342008b848937) (w 0x7ac0e185f88803 0x19a225bc0f306fa 0x10e428444bd8f3a 0xdee1bd86688983)) (q (w 0x19a2102c4d30409 0x13a433444c789d6 0x138e276866889af 0x146a21cc4390cd1) (w 0x1d3c33444e989a6 0x10fe269843e89d7 0xe1a154c0f30551 0x1414334438789a6))))) (q (q (q (q (w 0x13ce285866889db 0x14aa27dc0f30a51 0x3cc29244ff81e6 0x142607985268a0b) (w 0x19a21b8c3710cd1 0xde4334437586ea 0xe16269838486f3 0x13121c0c3810cd1)) (q (w 0x3cc2a244c581e6 0x143e07985408a17 0x19a228dc0f30a85 0x7fc33445078a0e) (w 0x7f60fe866883ff 0xa52152c0f30549 0x3cc196429581e6 0x10f6269843c865b))) (q (q (w 0xcda292c83b0cd1 0x2284334433781e6 0x14a645c86688a4f 0x19a2295c0f30bf9) (w 0x247c334453f91ce 0x150e46a86688a83 0x19a22a2c9230cd1 0x3cc07345558e4e)) (q (w 0xce6079833881cf 0x30219dc0f30675 0x3cc1b940c181e6 0x158641c866886e7) (w 0xec22cdc8cd0cd1 0x134c4b843b181e6 0x16a64b386688b47 0x25622d9c9210cd1)))) (q (q (q (w 0x1ddc33445c989a6 0xc5e26983168b97 0x255a2e9c4d31289 0x236c33445d989a6) (w 0x17e64dd86688beb 0x251a083c1070cd1 0x3cc32745fd89a6 0x18664f386688c2f)) (q (w 0x19a2313c0f313f9 0x3ec334426584ca 0x18b6510866881f7 0x19a2325ca1d0cd1) (w 0x21c433445ad8b5a 0x19f6269896e8c9f 0xa5a1eec4d307b9 0x2244334429781e6))) (q (q (w 0xed607983b48d07 0x19a2342ca7d0cd1 0x1ffc33446938f36 0x1aae44b86688d33) (w 0x19a2358cac90cd1 0x143433446dd942a 0x146626985188a1b 0xf52377ca170cd1)) (q (w 0x201c33443d581e6 0x1c2641b86688e0f 0xfca0fcc1f90cd1 0x3cc1e643f381e6) (w 0x1c363cb8668879b 0x19a20fbc1f70cd1 0x18bc3344713962a 0x1c564f686688c5f)))))))) (q (q (q (q (q (q (q (w 0x111a222c0f30889 0x3cc52a444781e6 0x11e607984788e37 0x125a390c0f3169d) (w 0x2e6c334449781e6 0x12c607984b08e47 0x19a2161c0f30585 0x229c33447259772)) (q (w 0x1ca626989ca8e4f 0x100a259c0f30965 0x2f8c334440389a6 0x183e269860e8e57) (w 0xe6a025c04b0cd1 0x1f0c334439b81e6 0xbce17986688e5f 0x19a2072c0f301c9))) (q (q (w 0x134c06244e589ca 0x138626984e0818b 0x140a2bec0f30af9 0x19ec334450381e6) (w 0x1cc63d486688cf7 0x6ea25ac4b50cd1 0x3cc1be41bb89a6 0x1946079865086fb)) (q (w 0x59239bc7ed0cd1 0x3cc242416581e6 0x148e0798522890b 0x19a2338c4d30ce1) (w 0x134c1f44739937a 0x134e07986ca87d3 0x19a203cc0790cd1 0x3cc35145838b06)))) (q (q (q (w 0x19607980648d47 0x14522abc0f30aad 0x1a24334451581e6 0xdfe1bf86688d13) (w 0x1b92350c6a10cd1 0x3cc21a46cb81e6 0x1b963748668886b 0x19a2369c0f30da5)) (q (w 0x3cc0d9407f80fe 0x30e06186688367 0x19a2024c0f30091 0x3d433441b7836e) (w 0x1ba65f0866881eb 0x1122b9c0f30ae5 0x3cc0ed404581e6 0x1bae07986ea83b7))) (q (q (w 0x19a2189c3130cd1 0x3cc178410b8216 0xc6079803085e3 0x19a2088c1110cd1) (w 0x4f433441a7834e 0x79e0f38668827b 0xc7211ac2350cd1 0x6d433440f381e6)) (q (w 0xc765b78668836b 0x19a2239c4730cd1 0x1304334449b8936 0x19a63a386cc8983) (w 0x153c2a684ad0a2d 0xdcc2188480895b 0x145e22c89548903 0x155a39dc1eb066d))))) (q (q (q (q (w 0x15c094474183d6 0x1d160a28aac8e87 0x1d1e20b85eb0181 0x12a125c2110495) (w 0xc1c566474987fa 0x1d3e13780648e97 0x14da3a8c40b0565 0x28c434e45378276)) (q (w 0x9bc599475d95f6 0x14dc257843500ca 0x12be0e683cc886b 0x38c15143a38746) (w 0x12dc29140e3827e 0x1d86150834e896f 0x223b1c40f00bd 0x4ec3a88b0506b6))) (q (q (w 0x13143664765880e 0x39c19b862103d6 0x152e2a584950ff6 0x1c2a5808d0115) (w 0x18a3b3c2930692 0x14031c0a900ea 0x196427487670eca 0xa6c3b6823f048e)) (q (w 0x2c143af802700e6 0x1d8c09d81550ea2 0x92c2a54027880e 0x85c2a5407382a2) (w 0x1ce0a8807301ba 0x54410a821b01b9 0xd243af807280eb 0x1d40588659011a)))) (q (q (q (w 0x2c1417780db015e 0x1d8c01384070ea2 0x2bc03a82450276 0xbb409d82ef01b6) (w 0x9c2038751160a 0x22013c29b0ec6 0xd6a031c15300c6 0x7b40ad4073800a)) (q (w 0xcdc2d881e303d6 0x19640b784530676 0xac045808d0162 0xa6c0398063000e) (w 0x1db417682e905de 0x53c0cf8751160a 0x1d8c09d802702a6 0x1c22013c081080e))) (q (q (w 0x18e316835300f6 0xed2039c5cd0549 0x110a03ac3630722 0x18d203dc2e50576) (w 0x173411e408b8b76 0xfc40d840a98676 0x2c61a484c2815f 0x131206dc349084d)) (q (w 0x13414a40dd8692 0x195c05c808d081a 0x3c42c7415b868e 0xa64330865b093e) (w 0xd7c17a8009061a 0x2f1405c815b081a 0x56e046807d0cae 0x7ea0b7c1b30d99)))))) (q (q (q (q (q (w 0x197c06085eb0cde 0xd7c04680c70016 0x2e055815b00fa 0x202055c2990d1d) (w 0x67e09d80c7955a 0x6c60cf88590825 0x2aa10ac5790c69 0x195c03e815b0362)) (q (w 0x1e0434640ab811a 0x85e00580ab06ea 0xe141c988fd0761 0x195c0d8808d042e) (w 0x1f400580ab061a 0xd7c045400b82b6 0xad4046865f0157 0x187a005c00b0772))) (q (q (w 0x56e214813b0dfe 0x1f406780190ee2 0x52408640cf8016 0x1cf404684290276) (w 0x216432b833b0cc2 0x2c03380cf00fa 0x19e21c8a228017 0x33e2d881610449)) (q (w 0x9bc351410d8676 0x85e27688228363 0x170c37f840d0551 0xd1449280b701ce) (w 0x86e00583b912ba 0x1a343c0839302b5 0x2e005821b0772 0x2c3c08393103d)))) (q (q (q (w 0x1f458280ca82b7 0x10b4099834480fb 0x32e0ad800b0772 0x2c065801900f9) (w 0x2e005829d02b6 0x216200cc30d144d 0x1324558407d87b6 0x8043f4815112c6)) (q (w 0x242cd89af0332 0x32e15784390b66 0x12a099c00b0775 0x148c32b415b870e) (w 0x25ac0bf421b94a2 0x8f604c822482ff 0x28ca11fc2b70499 0xc62122c8c10016))) (q (q (w 0x92e15482a5039a 0xa9a126c16b05c5 0xd9421242b78872 0x1f943e88b2c85cb) (w 0x7de21c886503ee 0x1cd218cc1531529 0xc543dd87810a0e 0x123425e8a4d094e)) (q (w 0x1bbc107826702aa 0x15540bd84d7083a 0x10e451c80050006 0x1862107c2e302da) (w 0x166c34284e5099a 0xd6e2aa8439055e 0xd64549898d099d 0x1b941598619149a))))) (q (q (q (q (w 0x5ec107835b0706 0xc00284390aaa 0xaca107c2e302da 0x11b43508507131e) (w 0x5ec21c820f0b5a 0x83e171816d0aaa 0xde439c406780ce 0x1e04266873506b3)) (q (w 0x5ec0048315068a 0x10e4119841c86b7 0x8cc2cd436385c6 0xd9603382e30872) (w 0xd8c1b28a990705 0xd8e003806705c6 0x161409a86370cf1 0x195c03b83cf0426))) (q (q (w 0x8bc09d83eb081e 0xd7c3b6854f053a 0x6b420e804d0d32 0xc541ad848b02a6) (w 0x21ac0cd84f503fa 0xab414c85f50012 0x10e423d8043141a 0x19c107855502f6)) (q (w 0xc92021c36305c6 0x8cc20e82b3139a 0x5ec21c846d0d42 0x7dc18c869880ef) (w 0x1dc02184cd0466 0x19c2aa82e30872 0x7f4004404386c6 0xa743d540778b36)))) (q (q (q (w 0x1c5452683150f02 0x19c1b180770086 0x1502021c439041e 0x8ac49a85350956) (w 0xacc49b84bd02d2 0x1092033c439149a 0x26542a040778a8e 0x1c4c1c1806700ee)) (q (w 0xb2c18a85f5000e 0xacc16382e905d6 0x10e45268715097a 0x1a0c29940678086) (w 0x1aaa09ac0670a0e 0x11ec0128009061e 0x10e425c814f157a 0x943fa8894804b))) (q (q (w 0x1c5425e837906e2 0x15841578043149a 0x5a609a843900ce 0x1784314832f0d65) (w 0x195c55181190b0e 0xa6c212808d0276 0xb6437783bf0852 0x1fd449a886310ca)) (q (w 0xbd425e82b514b6 0xabc0218a4d0e2a 0x19c2cd81df0ac2 0x5a424d843909ae) (w 0x8dc4b1417b826a 0x53c1df8abd08f6 0x12f40bd84b9004a 0xabc0218a4d0e2a))))))) (q (q (q (q (q (q (w 0x4d421c80670b36 0xcf4342413582d2 0x1c5409a8007062a 0x10e40338043149a) (w 0xcf442b8292826b 0x1534500842504c6 0x4d43f284ab09e6 0x1c54033859b0ac2)) (q (w 0x19e0218439097a 0x4d621282e906b9 0x15842a3804b0be9 0xdb41ce4135826a) (w 0x114437f84570aee 0xa4c119829d0292 0xd241bc826f0196 0x1a1450087230a9a))) (q (q (w 0x1dcc32f813b09e6 0xb1c168876d0566 0x10e4133813505aa 0x128c03381af0916) (w 0x1da065c0430952 0x32c263859b1026 0x1de02184390952 0x1092065c7810a59)) (q (w 0x14a4065813588aa 0x268a0b4c43900ee 0x16cc0b4817b858e 0x1de02180770a52) (w 0x10e4065817b0269 0x1092065c5b30086 0xac42b088b5067a 0x10c21c85b30196)))) (q (q (q (w 0x4d621c86848197 0x4d423982670db9 0x166c2b0864f0fea 0x1dc21c82af0562) (w 0x4d603380cb0916 0x5a609a84090195 0x258c389829910e5 0x1fbc2fa8177126a)) (q (w 0x24dc17582cb0c9e 0x1dc0218439055a 0x19c06581af0916 0x922021c169026a) (w 0x12c0db406788da 0x49c38e82a880ef 0x4d61fe84268197 0x23d418580471611))) (q (q (w 0x5a63e383be808f 0x1a620bbc5b115f5 0x1c24021417b8872 0x6b60d986da8337) (w 0x14e02c80530ac5 0x16615180331631 0x1b3402c829b0d51 0x27d402981cb04a6)) (q (w 0x8841eb80690412 0x1af4044870f044a 0x3042ba81ad0366 0x16603283730efa) (w 0x28ca0d7c7fb07ad 0x5da0fec65f011a 0xa5419d861f0382 0xb84282420f814a))))) (q (q (q (q (w 0x2412109c45d0886 0x16bc2f7422b8dce 0x21341e5828d0432 0x8ae1158690845f) (w 0x24ec01082d705c5 0x139c2f186348043 0xf8c0c080d68467 0x192042c0850292)) (q (w 0x183423240d78cd2 0x1343b085028303 0x492131c13b0272 0x178c11f426787a2) (w 0x2ec0cd428d8c6a 0xb5e0b0823c85a3 0x9e218cc2770e21 0x16c411243258292))) (q (q (w 0x56c42c432f8676 0xc4e08e831282b7 0x8ea161c11d0585 0x1cd40a88183040a) (w 0x3f4040832a8307 0xc3401c8b97053a 0x854278420586ea 0x20432b86550cb6)) (q (w 0x95e12b81c6842b 0x167c093833d8abe 0x18d419d85790b9a 0x1341fe821486b7) (w 0xf9c14e8299144e 0xc3438c4215861a 0x179c40682150072 0xa7410a80fd040a)))) (q (q (q (w 0x1002102c0070532 0x5c009865f0156 0x15b451289370caa 0x195c4ff815701c2) (w 0x13402e874d075a 0x289c19d859f0056 0x1b4c0f281ef01be 0x19b4332827707e6)) (q (w 0x196c1868205087e 0x4e10282450c1e 0x1c1d0804107d1 0x20200bc205061a) (w 0xe8c0b4402b8282 0x23424983e71476 0x15e432b802b0232 0x13401c805d0c6a))) (q (q (w 0x4c00b865f138e 0xc341a14013861a 0xd0a009c2990026 0x10f412283e90072) (w 0xc3400380130c4a 0x202009c6a3040a 0x4e51d8013053a 0x100200bc0e108f1)) (q (w 0x1d4c19f40ab93ba 0x2ac0058493058a 0xc3400383e9061a 0xa6400980fd040a) (w 0x2c3ba83c08027 0x183c08485ff0cee 0x2ae0098205061a 0x5061ee89dd0f25)))))) (q (q (q (q (q (w 0x15a439681b11505 0xdbc040885f0e32 0x814186814107c2 0xe407e8013053a) (w 0xd0c4134141842a 0x84411d844d054e 0x3f42a68ac3041a 0xd1c2e983950ce2)) (q (w 0x4c1f0800b0082 0xc3410280ab0282 0x1e4a020c2150072 0x85401c80410e32) (w 0x67a009c013061a 0xa52020c01900ba 0x4c32b865f0ace 0x6402e8041009a))) (q (q (w 0x164c4068771101e 0x29414a4019861a 0x15a41bd88ba8083 0x18942488ac5087a) (w 0x6401c803f061a 0x2b9414b8662807f 0x159415a80630cca 0x4c1868003068e)) (q (w 0x10ec00c81090072 0x1d0432d403f807e 0x89a02ec6590cca 0x3f404040ab83da) (w 0x195a07ec0190206 0x134a0a0c0190206 0xfc31c865f01be 0x4c00c8039061a)))) (q (q (q (w 0x22009c14101fa 0xf9200cc013175e 0xdfc031403986f6 0x129400e814a807f) (w 0x135429e401d86a2 0x26419c83370c6a 0x13ec26a822281fb 0x51e0a382388283)) (q (w 0x9720a5c1850cb5 0x142a0b4c25b0066 0x11da0d2c27b034a 0x1bba0d8c7310d12) (w 0xc424042058872 0xaf437a86348063 0x2ee05d87988423 0x85614784110959))) (q (q (w 0x1f5a111c5750181 0x97423c8189031a 0x258a0c6c33b0af6 0xe5c1df425d8872) (w 0x2dc4f541dd83ba 0xa3e22b836c84f7 0xca42df895f0179 0x17205ec0bf13d6)) (q (w 0x4e406f829b053a 0x17609d80bf003e 0xf0455b82cd0de5 0x17c05f800301f2) (w 0x21ac4f58139017a 0x257c21e800300ba 0x4ec05f801f0536 0x1cac11a84288007))))) (q (q (q (q (w 0x10b409d8003017e 0x7e20680038276 0xc09d80cd0101 0xef2001c2b905de) (w 0x10a41fe89f902b6 0xae400280870f02 0x4ec00f80b701aa 0x7c05b81dd0006)) (q (w 0xe00180050276 0xc3c2401f8012 0x7e05d801e80bb 0xf41e089990859) (w 0x7c02f80b30272 0x4ec02e8aad0276 0x4ec419401f833e 0x12c2ec89f8807b))) (q (q (w 0x242a02ec2790852 0x17402f80b31032 0xf4216813b0852 0x125a01ec01f0276) (w 0x21401440879756 0xc09d80ad07c6 0x1d4c09d808e8053 0x1cec0258428810b)) (q (w 0x4ec32d8085011a 0x103404085d1003e 0x175432b4085807a 0x199432d8a5f0bbe) (w 0xb6c1af83870086 0x1d4c1e083bf056a 0x22cc04286590172 0x198432e80290ba2)))) (q (q (q (w 0x7c001840d0102 0x138a001c349007a 0x20200fc3710a0e 0xf4014c40d064a) (w 0x1182001c2b90006 0x124284403d815a 0x204556805c8093 0xc14d813b085a)) (q (w 0x17607583b08007 0x21601980350909 0x108a029c05313e9 0x5842bf822703be) (w 0x8c43a18360815b 0x1bda059c0f11156 0x2ad403d40b7882e 0x7ea03dc3610ade))) (q (q (w 0x18dc2ba85eb0282 0x2ee1ba87388173 0x1b1a05ec1ed0fb1 0x2da05fc1eb06ce) (w 0x2ba05bc5eb0172 0xab416c40af821e 0x3362ac85da8173 0x2d9a06ac20903e9)) (q (w 0xaa075c6350af2 0x1984075810f823a 0x1b0c528851481d7 0x39c2e14141823a) (w 0x2745a6858882b7 0x154519865f0afa 0x14542fb808d009e 0x196c07886350966))))))))) (q (q (q (q (q (q (q (q (w 0x506075814108fa 0x77659589ff0c3d 0x15ec45181ef03ca 0x1b0c36c833b0a2a) (w 0xbd41a141e581d6 0x14543cf804d0b12 0x3c45c5865f0be2 0x50421f81e50cb6)) (q (w 0x3ac32e4141823a 0x796243866c81d7 0x7be1b88bd50e4d 0x10e41aa8ac70715) (w 0x50407582e503ee 0xa7a075c0eb06ae 0x196a075c0eb023a 0xac33080eb03ca))) (q (q (w 0x50619580eb823a 0xfd20f2c0a50e75 0x1814219848f00ea 0x28c2b1856f0bf6) (w 0xc0c26580ef0666 0x1cf4220865d0cd6 0x86418d85ed0676 0x15f41b386350bee)) (q (w 0x1d607880030cbe 0xb8400883c50555 0x171404587470252 0x86418d833b0e7a) (w 0x15f41b386350bee 0x196c09f80748023 0xbfa03ac6610282 0x2743a681c7006e)))) (q (q (q (w 0x74c00881210146 0x167c2fb82190636 0x110419d86350afa 0x19ac001865f06ce) (w 0x199c32d80f10662 0x46075814100ea 0x198201bc3250819 0xebc32e40118022)) (q (w 0x196c07880430cca 0x50400880030cbe 0x47401440118cc2 0x552008c0110282) (w 0x16f43834075842a 0xd4c11b88bf0e6e 0x3ae21c819b0042 0xc2c2518623179d))) (q (q (w 0x6cc38740f18026 0x28ec25787ee8283 0xfdc1fe83fb08d2 0xa8c32e41f5901a) (w 0x7d41f380df03ef 0x18d42f1859c83f7 0xbd40fa865d00b6 0x5bc0fac01103f6)) (q (w 0x16c3fd835a83f7 0x7d632e81fb03ea 0x1774212844b089d 0x7ee075843907f6) (w 0xfdc479807d0a81 0x53c55f407d8872 0xb8c49b8abd004a 0x21ac004830702da))))) (q (q (q (q (w 0x9621c872501d6 0x14941ba807f0409 0xbb4227407f8872 0xfec2ee82b3084a) (w 0xc9c25f40eb8872 0x20343b889b0842b 0x2ebc10a81828463 0x273c399800b07be)) (q (w 0xc2c118801902da 0xd1c02680ca8307 0xb5406f83570ff6 0x8c41ef801907ce) (w 0x6600881f50616 0x204065c13b0a61 0x85600c811d03eb 0xd74427815700c1))) (q (q (w 0x19b41ec84270efa 0x43c09d865d0cce 0x17f408e808107fa 0x85400880190006) (w 0x29425b865a80c3 0x60c1f3865901be 0xc32f80610616 0x6408e808107fa)) (q (w 0x7ec01240618022 0xad45058afa804b 0x10e4060808b0aea 0xc32f85670cb2) (w 0x43c012820506be 0x2041fe80fb14ee 0x184008811d0032 0xf7c1ba8780804b)))) (q (q (q (w 0x18401280fb8e66 0x4408e808107fa 0x16c32240198032 0x15ec5bc83d30dc2) (w 0x47431a833b0af2 0x73c2ad40259476 0xf340b6800903a2 0x23404e80a30476)) (q (w 0x81c2c58a0104de 0x197c561854d0586 0x441b78377072a 0x184495831680c3) (w 0x10fc008840310a2 0x245418b40618032 0x100c0988075055e 0x28ec0324075887e))) (q (q (w 0x15b4048871a8263 0x1c5c31383b313fe 0xff42e880750d02 0x38407680e90d2e) (w 0x170c36786df0546 0x24621f886501ce 0x441fd807500c1 0x18600c843f10ca)) (q (w 0x641f583fd0049 0x13bc21240258022 0xa541d586b480eb 0x47421283491546) (w 0x115c25886350bc6 0x9403a865f1132 0x10fc048806112b6 0x462012c0110032)))))) (q (q (q (q (q (w 0x18d42bc811d14a2 0xad4119865c80c3 0xfec21283490782 0x1b6a03ac061011a) (w 0xeac119809187fe 0x170c212834900c2 0x1d432f803b01ce 0x44012814107f6)) (q (w 0x16c21086e08077 0x18f203ac11d0d2a 0x1d4093833d0d0e 0x167c012816f0076) (w 0x18d419d85c30af2 0xfe4179402581ce 0x1cbc544403b87ee 0x44012801907f6))) (q (q (w 0x1fec528835a81c3 0x386070811d02de 0x256c096880d1511 0x18f413b807281d3) (w 0x3a40b7807506b6 0x9400c80e10676 0x47406340258022 0x96012813b0022)) (q (w 0x1ce01289e30021 0x12542b9834905c9 0xfec244826f0a9e 0x1cc33380e70c42) (w 0x1ce01280190022 0x1cc03ac95b097d 0x9600880250032 0x9433380730b71)))) (q (q (q (w 0x15cc5d38664804b 0xff4039c42b0692 0x2cbc0878667032e 0x9407386210276) (w 0x47414f80110032 0x4421e87288023 0x5e13a8016804b 0x1e3a063c2a30359)) (q (w 0x4c00440e183d6 0x19b2023cbb1008e 0x18742424025804a 0x10c40c785711522) (w 0x187c0e886650cc6 0x9425d827104e6 0x196c00885f10c22 0x524298402580ca))) (q (q (w 0x3b61ff866881d3 0x10942a884950161 0x198c22c8b2109ea 0x170c076840f0cce) (w 0x9bc07386330c42 0x44012866b00ca 0x1a1c32d40258cda 0x94058c0e70b86)) (q (w 0x3b62c08582804b 0x2dec55681490ca5 0x941bd865f0792 0x17b406f841b06be) (w 0x46c32d866b0c6a 0x15144d641498cda 0x5d4159416d8876 0x17e45e281ef0012))))) (q (q (q (q (w 0xf0a0bac16d003a 0x14a43ab88cb05d6 0x19520c1c4a306ae 0x194c2e8818f002e) (w 0x49c0c180178cca 0x18d41d88579012a 0x4740fb81750cbe 0x10ec2a28a8882eb)) (q (w 0x39c2e1804b0496 0x60c269865e8307 0x60e008802502ea 0x7416286e90565) (w 0x197a0b6c16d0782 0x60c0b68197967e 0x18d41d88579011a 0x5b6012801102ea))) (q (q (w 0x170c08e83ff0d29 0x5b4195417581ce 0x5b633681490cb6 0x4c1bd801b0011) (w 0x16940f9401b8e4a 0x60e59585570da6 0x197c1d88095002d 0x7dc078843b0036)) (q (w 0x6e1fd8078802f 0x1e61d8808d0e11 0x192204ac017018d 0x47418585650216) (w 0x60c38240c7809a 0x27404a80c70366 0x15e409380790cbe 0x87400b86350762)))) (q (q (q (w 0x94008865b0cda 0x65a00bc16d0292 0x234012816d0e12 0x5c1d886350af2) (w 0xd0a00bc0b10292 0x961ab87eb0c76 0x39c2e189db03b9 0x256374880a80f3)) (q (w 0x104a04ec0110cc5 0xc32f857d07d6 0x31e00b811b0cc2 0x142a078c10f0ccd) (w 0x1792085c12b0b6e 0x15c0288165078e 0x197c10c82110242 0xf1c4a740518006))) (q (q (w 0x1441e881250116 0x17b418183ef07da 0xaf431a85f70af2 0x13fa02bc0030cbe) (w 0x18cc09582f70c02 0x180c31a85f701ce 0x14430082668237 0x178c301811b063e)) (q (w 0xaf431a85f70bda 0x14208dc0030cbe 0xaf420c82f9063e 0x1c7a028c0030cbe) (w 0xe9409485e5001e 0x122007c3a7078e 0x1ec58140498a02 0x59417d81210146))))))) (q (q (q (q (q (q (w 0x18d42fb85e300a2 0x197c1b480c10c12 0x46c21b407b8006 0x18d42fb85e300a2) (w 0x32c3708ab91116 0xc32f866708b2 0x304304811d0102 0x28e078801680a3)) (q (w 0x32417d800f00f5 0x39c31080030cbe 0x30430484590af2 0x18d42fb812b01ca) (w 0x2d9408780510cba 0x5c063809d0cd6 0x752007c0a30022 0x1b0c1e382770092))) (q (q (w 0xfbc1f68057093a 0x18cc2e1865f001e 0x43c02880e70c7e 0x19ac05180c716ca) (w 0x4400b8003013a 0x204065866c801f 0x1682008c017023a 0x12415d83c70a56)) (q (w 0x252c2508553034a 0x3941b4865b04ee 0x39c31f86330b86 0x1422024c33b0af6) (w 0xf1c1a684c30a76 0x1241f783ed093a 0x39c31986210cbe 0x199c22c83310006)))) (q (q (q (w 0x2d94087800f0022 0x5c04e80c70cd6 0x9841f0400f8cc2 0xff40dc835f026a) (w 0x2c0c1a481348023 0x4ec15e80110242 0x17b42f180030cbe 0x20404e865d0c6a)) (q (w 0xdc0078017023a 0x3e00b811d0102 0xaa2008c1670369 0x128c293401783ae) (w 0x12647983e6806f 0x1f9452c81ab0601 0x6cc37e4051958e 0x1ee15a85ca80af))) (q (q (w 0x2340ab835f0f91 0xb2c4b284530776 0x4545de409d88da 0xdbc1cf84ab0a66) (w 0x23fc288817d0cee 0x245c051c7930566 0x1fc07540c78bba 0x32e30d83be8193)) (q (w 0xacc2348a8104b9 0x2bc32a40e59252 0x3f433940af8da2 0x3f608f825681e3) (w 0x10e403f89290565 0x45609d875a821f 0xa5411380550731 0x165a08dc0c10aea))))) (q (q (q (q (w 0x111c01981a10ada 0x26c05081230736 0xb14099880a8067 0x80c361411f8566) (w 0x19ca090c6c90d8e 0x86a092c161047a 0xc32f8659014a 0x97c0c3810a8253)) (q (w 0x1bc4364827d174a 0x29c056808a8217 0x15fc36581e911ba 0x16c423e8161057a) (w 0x2b606086090676 0x19ea095cb090011 0x1972041c6930106 0x30430484591566))) (q (q (w 0x1b3a099c6670cd6 0x3c632f86c501e2 0xc520a4c0030cbd 0x2e64358a230172) (w 0x92a0b2c00f0cad 0xc64032415b82b6 0x2c6058866c82cf 0x96409c804d0735)) (q (w 0x73c054413981be 0x894034856b0506 0x16c422f85010442 0xcec25883350672) (w 0x6320b6c6c902c2 0x89404680a70272 0xcec2d881610442 0x10320bec0a903a2)))) (q (q (q (w 0x19520c1c0810ba2 0x196c0b286510352 0x52c0c6c0e70b86 0x4ca0a5c0e70b86) (w 0x52c0a4813b0eda 0x14a44a441338cc6 0x1443af843d0ee6 0x52c09d81330946)) (q (w 0x2a412981c48267 0x8842cf87fb0cb6 0x65e19d85b102c2 0x1b2437e8b230e05) (w 0x4cc07385c3032e 0x6860a58115032f 0x1d140928a3b02f9 0x49619d85b1028e))) (q (q (w 0xe9c4268ba30285 0x1b1c2e883c5078e 0x1b44339816d0d86 0x94c0be416d814e) (w 0x4940b6813901e6 0x894034808d0342 0x16c42fb82d70442 0x5940b0833b0c6a)) (q (w 0x4cc0a581490276 0x3ce3358663032e 0x64a092c21d053d 0xbc00681a304aa) (w 0x1cfc5188221044a 0xe32017c161088e 0x9cc518827102b2 0xc8401786c903d6)))))) (q (q (q (q (q (w 0x14e423e813383a6 0x16c42cf80e70b86 0x1484060824f0676 0xc8209cc66701e6) (w 0x35a017c1d3005e 0xbb4216813b0366 0x6dc10b8731081e 0x59a06bc0f30272)) (q (w 0x5bc06b81398366 0x170c09987108297 0xcec2d8859f01ce 0x98a099c0c1049e) (w 0x16c40a4808d013e 0x79435741678af6 0xb4c330416d8292 0x67c0b68277092e))) (q (q (w 0x64e06b816d8cb6 0x52a0cbc14504f1 0xbc36641938326 0x167c07385c30d92) (w 0x89a0cfc33b0b62 0x125c06f816715c6 0x67c0f5813304ee 0xcec2d8814b0326)) (q (w 0x35c079852108fa 0x64e0d987108267 0x5f209cc13902dd 0x198c0bec1490276) (w 0x2b4370419f84ee 0x25c2df41a18e06 0x1fcc53888a500be 0x4ec06b8029032e)))) (q (q (q (w 0x17e079814b0006 0xb7c32b80a50165 0xfac1fe89f90cc2 0x20432d865d0852) (w 0xcec39e81490276 0x68204bc6350bee 0x17c04b865b033e 0x52c0a4813301ae)) (q (w 0x25e070870280bf 0x39c2e1865b0d0e 0x364059c33b0b62 0x25a06bc0f300be) (w 0x47a04bc33b0b62 0x45406b40e181ea 0x1d5429940d780be 0xb7428381a7000a))) (q (q (w 0x65c5378345082a 0xa7c3fa82c9026e 0x74070842d0b56 0x874198835701ae) (w 0x2ca00ec0f300be 0x2ce02f843d00a2 0x18c217807b0891 0x18e10e80c10c12)) (q (w 0x1ee364857f0d85 0x12a01bc4b5006d 0x18e331811100c6 0x197c32e80ad0cc5) (w 0x17c059865b00c6 0xe241174063803a 0x29c04f82e714ce 0x2acc30b83670132))))) (q (q (q (q (w 0x1b1c09085c7057a 0x178c29086c90d86 0x182431a85f70bda 0x58411340998182) (w 0x16c40438ba502ce 0x125c06f81eb0676 0x26404b82770b8e 0x52400e843d0456)) (q (w 0x17c031813b0472 0x13d42d6408781e6 0x1ec368842f0a36 0xfac01b8a3b0292) (w 0x1824073863f0852 0x4ec10e85c70182 0x74043805f00c6 0x5f4085407b81e6))) (q (q (w 0x15ec2fb807b0342 0x39c19d86350c7e 0x10a451d808107d6 0x8e404380370b8e) (w 0x74031813b0292 0x16fa00ec0f300be 0xb41be4027804e 0x140c0a681c30ada)) (q (w 0x9cc1388a31164a 0x2a42d880a7013e 0x7ac19d83370292 0x1aa434e81b303a6) (w 0x17e0d78140806f 0x140a013c1a9004d 0xf541be82a10386 0x27c518826301be)))) (q (q (q (w 0xcdc2d8857b011a 0x18e0f581490676 0x7400c80370cb6 0xd3c2e0403780be) (w 0x9dc2e685b10af6 0x170c125818480f7 0x21e01b865b01ce 0x25e053815f044d)) (q (w 0x15b43358b2509f1 0x96c0b48189012e 0xdac27a8a8b04de 0x15ec12784df09b6) (w 0x11f419d80c10b62 0x10bc0f581490882 0x2bc363405180a2 0x1744013863f0bee))) (q (q (w 0x3c40738635028e 0x1b3c0a48003006e 0x21c00e80190d3a 0xdc028801c804f) (w 0x1aba01bc027010e 0x14619d806300f6 0x21c00e8019006e 0xb440614027804e)) (q (w 0xde21c80210336 0xdc02182b70191 0x87400e80190cae 0x8040bd4063804e) (w 0x11a41c0896302a2 0x10e403f810f0a82 0x155439a842480f7 0xacc49b82cf02d6)))))))) (q (q (q (q (q (q (q (w 0x13444358009060e 0x1ec2a0838100fa 0x18c01b804300fe 0x7421c80190cae) (w 0x28a00cc027043a 0x9e00e8019013a 0x14444cb83930339 0xaca01bc5c90566)) (q (w 0x10bc0134063860a 0x9e00e8019018e 0xed2031c5c900c5 0x30412784db017e) (w 0x163435b852e80f7 0x1f644781550a26 0x53c30986b712c5 0x213c159407d80fa))) (q (q (w 0x20fc21281790a22 0xa4a043c46f0a6a 0x295c554812501f2 0xfec2c68155010e) (w 0x1d72043c019003a 0x213c08081570446 0x11b421282490cbe 0x144418382b3004e)) (q (w 0x21c0a789970f6e 0x87400e801907f6 0x1dcc5a48066804f 0x1ea033c1550b1a) (w 0x20fc32f808789ea 0x87403e842f00c6 0x18e00e8019004e 0x18c205874f1551)))) (q (q (q (w 0x87400e801900ce 0x10bc03d865e8133 0x12a42a484f5004e 0x1f403380630816) (w 0x18e10e801d0032 0x18e03180030131 0x197c2178087132d 0x1f40138063006e)) (q (w 0x19e10e801d0032 0x1dcc23680870a5d 0x10bc01b865f00ce 0x87400e801900fa) (w 0x1eda013c063004e 0x18c013840b131e 0xde25c8abe804f 0x196a031c0270271))) (q (q (w 0xefa033c11d00a2 0x514098407b89c2 0x119c33e8429024a 0x64013801d00c6) (w 0x19c013816d00c7 0x4e2013c063004e 0x87400e80190c5e 0x118c1594063804e)) (q (w 0xda033c00706b2 0x8041c181530562 0x25b403382050e26 0x19e21c862f008e) (w 0x12618881030091 0x11b412e814f006d 0x12443583070566 0xde21c862f00fe))))) (q (q (q (q (w 0x80415881530be5 0x10e410287130706 0x1400380b88093 0xa7a002c4390092) (w 0xc0338005006e 0x7400c862f00c6 0x42001c027043a 0x5fc28382b305d2)) (q (w 0x119c26085ad0aaa 0x6401384390006 0x1c12001c21d003a 0x27c593400587fe) (w 0x1cec303827104e6 0x63c3a083f3005a 0x25c2cf86650b6a 0xc19d85b103d6))) (q (q (w 0x1aa2003c1d30292 0x37c15080fd02ce 0x1c143a083f30e76 0x167c32d81eb000e) (w 0x1e19580030676 0x1a4c041820d0b9d 0x660038003043a 0x7638887fb0dd5)) (q (w 0x1c00c81e70875 0x23a003c00300be 0x1c09c401995a2 0x9d42988654800f) (w 0x170c09d865b0642 0x1e333800701ce 0x74c013c6eb0cd9 0x1c00e80070cb6)))) (q (q (q (w 0x2b9451840078cb6 0x7619d85b1043a 0xb600385370319 0x1a4c041820b0e19) (w 0x62c0e7873e806f 0x18e2cc8aea8093 0x10ec01b801d0cb5 0x760168003043a)) (q (w 0x119c031843f0e61 0x1c001821d003a 0xb6336801d805a 0x196c07385c30d0e) (w 0x1b4c0be8ba4806f 0x8e451d865b0cca 0xc00e80070b8e 0x19e01b813b024a))) (q (q (w 0x8fa03ec2810301 0x19840f0806d00a6 0x4b40c786d307e6 0x1d64332865d0712) (w 0x1704216875b0692 0x196c028802d04ee 0x15ec07385c3001e 0x4ec31a85e30676)) (q (w 0x19c4ad80370292 0x3e0038003003a 0x125454281cd004d 0x17c4308865b1522) (w 0x874069842f0cca 0x19c001801d000e 0x1e32c8003801e 0x592005c00b0361)))))) (q (q (q (q (q (w 0x1a007c007053a 0xa4195401d853a 0xb642c81b6804f 0x3c01380d90161) (w 0x1974013c01d0052 0x5bc1ad8656806f 0x14601387fb14a2 0xdec029c1710849)) (q (w 0x1c14e805080cf 0x1fe5a1865280a3 0x103421682430031 0x1964007813b004e) (w 0xe00e800300a2 0x1932007c04b0221 0x1cf432d803700b6 0x6600185d10676))) (q (q (w 0x103c028c4710cf9 0x9c21285e90e92 0xfec02840838006 0xdbc3ac8a890bd2) (w 0x20a028c003004e 0x16c11983cf0692 0xad431a8579006e 0x9c030808d0782)) (q (w 0x1441bd403782ca 0x18404683bf006e 0x1fa01bc02702ca 0x9c32e86350af2) (w 0xdc32f801900a3 0x119c12040198cae 0xad41c78118806f 0x2a8c1df83bb011a)))) (q (q (q (w 0x168c21284e10692 0x640038037004e 0x197a013c00302ca 0x1c323802700a2) (w 0xc00c816508ce 0x150c3ac8010800f 0xc00c8165000e 0x60c00140078cae)) (q (w 0x19ea001c01d000e 0x9440014007805a 0x6614480028023 0xa00ec1950005) (w 0x424001402789d6 0xde07f8002805b 0xa028c26d0005 0xa6c00140618532))) (q (q (w 0x20e134800280ff 0xa043c26b0005 0xa2c001408f83fe 0x2660838002812f) (w 0xa04ec97d0005 0x2b3c001409f84ca 0x29e00888b68147 0xa1a054c1f90005)) (q (w 0x4407b40ad8022 0x2c65668002815f 0xa059c1990005 0x442b540b99062) (w 0x30e33f8002817f 0xa000c0110001 0x4401940038e96 0x1ac37684de8023))))) (q (q (q (q (w 0x22019c09b00d2 0x8e1bd803f0046 0x8c28f85610611 0x8e32586b106f6) (w 0x1bb4360851d09b1 0xfdc1ba83e4807f 0xdec552888280d3 0x10b4068810480d7)) (q (w 0x1c241a9806b046a 0x22033c06706f6 0x341d84009805a 0x3631a8579024e) (w 0xb6354808915f5 0x4614a8011024d 0x15d432c802f0cc5 0xdcc06085c30efa))) (q (q (w 0x2d4028402f81ce 0x29e2ca80a680d7 0x181c0ef818700d5 0x10f40528ae5044e) (w 0xdcc3be86590292 0x199c32b80c10aea 0x5245728afa80d7 0x2d606085750cb2)) (q (w 0xad456b83490681 0x18ac0e9847f0392 0x1abc08b8161052e 0x1ac05a86a50d4e) (w 0x1844310877d03ea 0x5242f880e706e6 0x1ae19586670cb2 0x1ac251874f0a31)))) (q (q (q (w 0x8840f68b2a818f 0xc414b40c993fe 0xe6c064873e81a3 0x15d42c883730efa) (w 0x7443ed40c98182 0x111c00880330142 0x93c31a8579052a 0x35e06085750b22)) (q (w 0x35e06b81bf0c3d 0x2cac0e540c98192 0x7b44ff80a10fb6 0x8841eb8173044a) (w 0x32438086fb02aa 0x1df421a8ae30b22 0x1964060857506e6 0x31e03580c70cae))) (q (q (w 0x23fc30f81cd0521 0x3640bf84a30456 0x584068866481b3 0x2b82068c16101ae) (w 0x34433140d7848e 0x36432b86590a72 0x31e035843d018e 0x1644112804f16d1)) (q (w 0x15e438b83d70022 0x58406085750c6a 0x18d42bc801081a3 0x89404d80788023) (w 0x15d40b0847d0022 0x2c6411240d98182 0x15d42c883d713ea 0x342070c04f0182))))))) (q (q (q (q (q (w 0x19ac23e80c701b2 0x1f6173807c81b3 0xa940b983350a12 0x1c04381815509ee) (w 0x39c2e1863301b2 0x1ac06180c70976 0x1f427d40c3887a 0x170c31982a50a12)) (q (w 0x1964061865680fb 0x62c594811a8187 0xa5c0ae80310322 0xdcc305870b0862) (w 0x3042ba81610b22 0x15b40ae814c8063 0x2840c8818b0862 0xa541cd80110066))) (q (q (w 0x164412783730c16 0x366060857502c2 0x304127803300f1 0x15d4018822501b2) (w 0xc633581610182 0x13dc1eb81d100f9 0x12ec01887010e06 0x1ba018c65701ce)) (q (w 0x8241e9850f0646 0xa5a000c0710002 0x2140008163002a 0x18d42bc8295024e) (w 0x30412784db0c7e 0x18cc1b9860b0426 0x94557400181ce 0x147435d8001009a)))) (q (q (q (w 0xfc36086ed0d7e 0x93c01886b90d36 0x31c03580c30182 0x3042ba878e8003) (w 0x6ec15a8982802b 0x29432f83bf0782 0xd12012c161011a 0x892018c04d1546)) (q (w 0x15d41b9860b004a 0x31c33181610182 0xac32c86570002 0x1112000c65700d6) (w 0x1df40e3403382c2 0x1b8c555403f86e6 0x9bc2af406b968e 0x61c00a81df00a2))) (q (q (w 0xce07385c30066 0x410380bd0029 0x73c0e8804f00aa 0x198c019847d0022) (w 0xce14180a6802b 0x195a037c09b0155 0x195a00ac659002a 0x1c633181610192)) (q (w 0x60c00ac659002a 0x2140178666810b 0x2d400a40a788fa 0x18ac51f869e8157) (w 0x45c357872108fe 0x188433380ab0d4e 0x2141b9861501ce 0x198c223804d0292))))) (q (q (q (q (w 0x2ae00a8659014e 0x15d432c8afb0291 0x58405586310182 0x21400a86590cc6) (w 0x1ab4037856c8157 0x145c22d814d0582 0x2ddc02482970322 0x584016802f0c0e)) (q (w 0x2ac00c86630b9e 0x3043be860b0aea 0x196404280a706e6 0x410380150292) (w 0x5627b807c8003 0x664f58801077d 0x344016c0790cd5 0x2342de8018805f))) (q (q (w 0x1be06f80198762 0x1b7c03580871499 0x1bc370867500f2 0x24c23e80110546) (w 0x1ae06f83b10136 0x11f40088025005d 0xec404d83730c16 0xec4052865f00d6)) (q (w 0x10f400080df0cc6 0x197a012c6590cae 0x18d42bc85d70032 0x5c50f401981be) (w 0x1a542c8868b03a6 0x26c02b81610032 0x10f41d8800d024e 0x18d42bc800101be)))) (q (w 0xdcc3be80e70b86 0x3601280c10aea 0x1a2c0e980170065 0x1abc35481610b22) (w 0x170c23e800d0d4a 0x15d41b9877d01ce 0x3632c80250182 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1035927980457803891),(1,1058466873409642653),(2,1441283837858234400),(3,76473745587107379572523122),(4,120406926311558),(5,626472924366146531271623958642),(6,76170997641364261953232928),(7,8892366591303496614002),(8,3911173644626761605134),(9,14698537099),(10,1020100375767646345052943613984),(13,1139539913039601778),(14,15772000427),(15,1121514519010885746),(16,1058472920454586482),(17,623996741834741925980799418482),(19,98415552807026),(20,13892829217),(21,132501754617887),(22,9150148028107625480207),(24,1085481322938613775),(27,14698127515),(28,990912328974418034),(29,1040453024656056434),(30,118207768846450),(31,3221569550),(32,391843406298734606),(33,129208120197234),(34,37783396483989136042491944),(35,9298240006267967594703),(36,1360145918250639405),(37,995415378846400626),(40,103366039781530),(41,1035948875004395726),(44,9150666050928169631776),(46,409845160357314579),(47,16644964384),(48,183),(49,9335174030110903517366),(50,491552),(51,5050889512039726661007334119293042),(52,120410818691186),(56,70730646769471714432049184),(57,13577938674013953065073),(58,9298244509318174695631),(59,9335174017465445892210),(61,76171514199764863582126195),(63,159),(64,10604478497),(65,1466523),(67,1400987),(68,1080990366620844071),(69,47834259308566),(71,12013690994),(72,1441283835978956832),(74,968387733029568626),(75,12684992669),(76,120410080436338),(78,139103993299117),(79,1139534965237260402),(81,129207314825355),(84,139103388999794),(86,4575067278447493840924),(87,3320540048901900681222),(88,120960977551517),(89,129207784521867),(91,1042420474522404676952757035030),(92,139103993348269),(93,1121520566727778418),(95,4206091864026900660242),(96,420),(98,9298276019114752237646),(101,1040451924875903126),(102,3209981187697836023822),(103,238051180077078),(105,76171514199766513923932342),(106,4206132396422405898246),(107,136905372278937),(109,14765260881),(110,1657439569421631536),(112,36574249042198358105776143),(113,50033080918045),(114,596758131850869347945742254194),(115,413),(116,16979828889),(117,626468692793686946597150769266),(118,9335169526511544115314),(119,12765556771658379026443),(125,1058466873409658994),(134,6912663574),(136,1085493968799195250),(137,2914833282518483197974),(143,118211728761036),(147,1288047087694594062),(148,7600878300364150136858),(149,8670956117324985417866),(151,127008022667399),(154,120410483196061),(158,1139543212379791474),(161,1558296054712647754),(164,704545),(173,139104396075040),(186,1080977162414317583),(187,1950106471098531871),(201,138554572242976),(214,131955220398112),(219,139104932823154),(220,1540278906820018198),(237,20771520163811004558456401839370944518),(248,27505091709235301881978902),(250,16979836961),(254,127007485247511),(263,47832447057951),(276,1040445317067300887),(278,1504246261309063182),(290,15503909071),(294,8671010155020405497970),(295,3449203),(317,118211392774279),(322,83566574952471),(326,27506272508047993652527118),(327,128100688592944),(330,17594266599438),(338,21475328032),(340,21475229728),(376,515045622238861879591110434838),(385,856757880895007686586643243027),(393,1117014211273433119),(398,136901345615986),(402,13892821145),(405,1966112),(406,216190376380383246),(407,3691298838),(411,3691397142),(413,432),(425,1017933926738837618),(441,424),(442,120410819158130),(445,120410953375858),(468,1117025214175879373),(472,17594266632214),(475,563013732679770189),(491,8120565792),(511,21475762208),(518,10604445729),(527,563012083009585200),(538,16980517037),(540,129208120270962),(542,15436898419),(543,15705333875),(547,56628540211214),(570,31133049948876931300982798),(602,1139547611097440370),(622,1035941176207327271),(636,8195009592078595304595239553302568),(638,13651153627726985224245),(644,206716307144808),(646,1139534962686836850),(657,17044175241230),(658,1017933926604423282),(664,16979853469),(671,120410953326706),(674,1139534964968824946),(682,1058473471284658290),(686,1040455773166624950),(698,3449143),(700,3514655),(712,1396179110094872614),(717,124259109585010),(719,3547439),(723,3383607),(724,1121528814138876018),(728,3547447),(742,3547457),(744,16174522521),(747,10551929453568162258970),(749,10551929453568162258958),(753,3514703),(758,3514711),(760,416),(763,3514715),(776,3416427),(783,393248),(788,1504245711217672223),(794,428),(800,131955220398129),(801,16912711741),(829,1139547610090717298),(830,1135044010866090099),(841,1139547610090455154),(884,118211795402866),(900,120410952876146),(909,43432857034774),(926,3547423),(931,517963990832963606),(958,3481903),(960,14228791503),(985,9150670557827942449320),(1004,1918659564040838266886),(1005,3947837442596651810822),(1010,1139543212648317098),(1018,16175038671),(1021,1966129),(1056,120410617782426),(1066,175930249314333),(1117,1058466323251216591),(1131,26297235985448724523532298),(1172,1085496717980950733),(1179,127008761258150),(1183,170436315242518),(1185,118207768879242),(1204,12618090908207934595091),(1258,136904701190297),(1272,37783396483989687744757812),(1275,1824007878944710662),(1279,27112407089),(1297,1040455772025569414),(1305,127008023109782),(1319,10603847695),(1320,13825720335),(1340,1310801),(1343,1058466322848104590),(1348,16175038676),(1366,14698152093),(1394,15436529703),(1405,1396163716931960863),(1414,1085496716705767594),(1415,1085496717511073962),(1421,14765686991),(1433,1139543212715114672),(1445,9335110971468507898056),(1465,11544100917),(1466,1040430481513177223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0xcac21e80870fc9 0x19640388001001a 0x197c5198090801b 0x16c1d885d7011a) (w 0xcec39e80e70b86 0x188406e82f0802f 0x78c19b401981ce 0x48c02a804f0fb2)) (q (w 0x1b419b402582b2 0x70c00c8499004a 0x199c091832f0382 0x5d4002800d002e) (w 0x7f2002c0e70b86 0xcec39e83b10bae 0x3840e083d6802f 0x89200cc05b0dbe))) (q (q (w 0x5c09182a90382 0x16c400280630032 0x34073833b0b86 0x2dcc3ec4005887e) (w 0x2ccc24a8483006a 0x1144152846b04de 0x73421a8157037a 0x1f6a00cc1d1039e)) (q (w 0x74400c81cb0b22 0x170c21f832b0c3e 0x17c430885b101ce 0x49c2cf80a10136) (w 0x199414a833b0e7a 0x196432b800d000a 0x197a002c32b02b6 0x10cc27e40198082)))) (q (q (q (w 0x964fb860313fe 0x234052807b0cbd 0x87c26f402f852a 0x10bc0c3835f0396) (w 0x167c4948b0f1082 0x32c060824f0676 0x78c27c4033811a 0x38c4fb82a5015a)) (q (w 0x1bda01ac6f90e2e 0x960e88015004a 0xcc01280350dc1 0x187c06f81cf03a2) (w 0x15e42e6824f024e 0xcec07380c10142 0x11f422082950c6a 0x3401780190976))) (q (q (w 0x294432b832b000a 0x9642a80ae8033 0xad431482fd05f2 0x187c0e987050782) (w 0x178c050809b011a 0x197c0c981270b9a 0xa5431a85790bb6 0x6b400280190676)) (q (w 0x54335402f94a2 0x39c220861f03a2 0x10fc06984bb0cda 0x64002800d005e) (w 0x8a414a40158cae 0x3412280148033 0x3400c8014805f 0xd9c01286f88033))))) (q (q (q (q (w 0xad432f89690372 0x48c0188a7f005e 0x5c2f685cd01be 0x5419586350676) (w 0x13c026800d000a 0xb200bc01900aa 0x1d4336866100ba 0x1419580d3052a)) (q (w 0x10fc2ae865f014a 0x195c0068015002e 0xa92002c0610cb2 0xc3c059400d84fe) (w 0x19f41a4828e802b 0x74c0fa8429085a 0x5e002813b0cce 0xf1446b834b0519))) (q (q (w 0xc0c02d808b01de 0x1c5c37083670e8e 0x17b42bc86f90e22 0x195200cc6350bee) (w 0x1409f813b155a 0x8b41f580da804b 0xb8415f81db0286 0x19841b383030116)) (q (w 0x178c2bc813b00b6 0x2dc31a85f70bda 0xb60a480a50182 0x78c0ac89f10089) (w 0x2bec1db8509078a 0x31436a86df066e 0x6401686410db6 0x16c431980b703ea)))) (q (q (q (w 0x9419d80e70182 0x52432c80a5002e 0x140158441000a 0x37c0948004802f) (w 0xa403080170002 0x603f8657000a 0x3aa002c64300c9 0x10e4021809f0036)) (q (w 0x1c6c0d640178002 0x12d40db40198cae 0xec01c40258002 0x4007402b8002) (w 0x24dc5ba8a22801f 0x166c05c8b4b058e 0x403084390a1a 0x55416a824c805b))) (q (q (w 0x2a400a80b9004e 0x560008439005a 0x11a016c20f0cb1 0x13c06a402f8872) (w 0xa541d8833700aa 0xc6142800100ca 0xce19d80cf0cc5 0x195c03080310cb1)) (q (w 0xb6016865e8063 0xc603f840d0061 0xcec38d80cf0dad 0x840518026806b) (w 0x421c837b06a6 0x1494041859a8043 0xe6000843901ca 0xdec38480a31285)))))) (q (q (q (q (q (w 0x44a01dc0010062 0x1aa436d8089014a 0xe20280028083 0xd632f80a50069) (w 0x197a022c0a50219 0x29400c4047841e 0x169c26e82248033 0xffc19685c300b6)) (q (w 0x42d4404d83a6 0x11f40088662809f 0x1964195804f14a2 0xc3c013801e8023) (w 0x2c34248827b023e 0xc740aa801d094e 0xcac000803101ae 0x7e0528032803b))) (q (q (w 0x13c008801d0cbe 0x5a008c6590656 0x7643d94015802a 0x5400084a301da) (w 0x2940268040802f 0xfec00080fa803b 0x9c00e8658804f 0x197c04e8015002e)) (q (w 0x44000801b07f6 0xbc00c8658802b 0x4010865f0072 0xdd445d4015802a) (w 0x198c0b080cc802f 0x4aa00cc65914a2 0x4c04c80170f02 0xec32f80190616)))) (q (q (q (w 0x162009c001002a 0xd4000804b0222 0x4400080130086 0x7c432a40158cb2) (w 0xc200bc66115ca 0xca00cc001007a 0x1fd41d48095011a 0x54000804300be)) (q (w 0x17a00ac0110026 0x174400b40118022 0x5432f80a50022 0x400980430062) (w 0x4603086570cb2 0x293c3fd84750cc5 0xba41a485550cba 0xc2c159813505da))) (q (q (w 0xdc00180b100d2 0x19640a4813b07fa 0x20401880610ba2 0x198a001c0010022) (w 0xc02280010086 0x4403081490cb2 0x2c03b40038cae 0x1a4c33d808f000e)) (q (w 0x3a401840078002 0xdec58d80528017 0x40db40118002 0x409e832a8027) (w 0x1a00ac659008e 0x1e012801307f6 0x2fa008c3fb0021 0x12404d822103a2))))) (q (q (q (q (w 0x199432a83d7001a 0x19ac331801715ca 0x15d407385c30002 0x361b9877d0182) (w 0xb42a280110cb2 0x400a843b000e 0x1e32b800b0006 0x4bc00c80090055)) (q (w 0x2a22004c02d0062 0xa54195808d0dd2 0x294400080090096 0x19a004c02d048a) (w 0x405d853f023e 0x197c00f86588017 0xc004843b0016 0x3e007832a8017))) (q (q (w 0x3c01883250009 0x16004800b000e 0x197c32c8ae502ed 0x16004833b000a) (w 0x1c00080230059 0x2400280030876 0xcac2e8800c800f 0x1400180070062)) (q (w 0x1632b86590012 0x61c2ba893f00a1 0xfc06080df012e 0x27543fd852302aa) (w 0x1744014831d14a2 0x196405280310102 0x1e00080050292 0x1884333831300e5)))) (q (q (w 0x4ec298800701ce 0xc400080810ba2 0x111a000c0050006 0xa452886630ff6) (w 0x1404085d10cb2 0x107a000c0010062 0x1abc35481d314f2 0x174429880010d4e)) (q (w 0xc4002813b0102 0x3f80610006 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h8 h23 h28 h32 h55 h59 h61 h72 h95 h108 h112
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1282 u81 81),Z2362,Z3765⟩,⟨(R u65 Z450 65),(R u32 Z1513 32),(R (R Z2722 u55 55) u61 61),Z3938⟩,⟨Z657,Z1880,Z2978,Z4156⟩,⟨(R u82 Z1010 82),Z2109,Z3460,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1363 u28 28) u31 31) u59 59),(R u63 Z2402 63),Z3826⟩,⟨Z529,(R u32 Z1620 32),(R Z2779 u50 50),Z3970⟩,⟨Z729,(R u34 Z1917 34),Z3071,Z729⟩,⟨(R u18 Z1077 18),Z2170,Z3553,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1429,Z2594,Z3874⟩,⟨Z557,Z1766,(R Z2881 u55 55),Z4049⟩,⟨(R u32 Z783 32),(R Z2006 u111 111),(R Z3199 u61 61),(R u32 Z783 32)⟩,⟨(R u23 Z1135 23),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3613,(R u23 Z1135 23)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z1473 u31 31) u61 61),Z2664,(R (R Z3908 u8 8) u72 72)⟩,⟨Z621,(R u34 Z1801 34),Z2946,Z4113⟩,⟨(R u23 Z935 23),Z2065,(R u63 (R u32 Z3273 32) 63),(R u23 Z935 23)⟩,⟨Z1236,(R (R Z2323 u111 111) u125 125),Z3684,Z1236⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1293 18),(R u112 Z2368 112),Z3787⟩,⟨(R Z509 u66 66),Z1533,Z2733,Z3945⟩,⟨Z664,Z1887,Z2995,Z4160⟩,⟨(R u23 Z1025 23),Z2117,Z3465,(R u23 Z1025 23)⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R u95 Z1368 95),(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128),Z3835⟩,⟨Z539,(R u32 (R (R Z1631 u28 28) u31 31) 32),Z2787,Z3977⟩,⟨(R Z749 u31 31),(R u98 Z1937 98),(R (R Z3094 u28 28) u59 59),(R Z749 u31 31)⟩,⟨(R u18 Z1094 18),Z2177,Z3574,(R u18 Z1094 18)⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),(R Z1441 u96 96),(R (R Z2620 u55 55) u59 59),Z3882⟩,⟨Z561,Z1779,Z2897,Z4059⟩,⟨(R u112 Z816 112),Z2011,(R (R Z3224 u125 125) u128 128),(R u112 Z816 112)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2233,Z3617,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z420 1),(R u95 Z1485 95),Z2679,(R (R Z3915 u8 8) u72 72)⟩,⟨Z630,(R u98 Z1826 98),(R (R Z2959 u123 123) u125 125),Z4120⟩,⟨Z952,Z2077,Z3323,Z952⟩,⟨Z1247,(R (R Z2328 u111 111) u125 125),Z3706,Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1325 82),Z2374,Z3803⟩,⟨Z517,Z1546,(R (R Z2750 u119 119) u125 125),Z3955⟩,⟨Z675,Z1898,Z3003,Z4164⟩,⟨(R u23 Z1039 23),(R u34 Z2134 34),Z3495,(R u23 Z1039 23)⟩⟩,⟨⟨(R u1 Z207 1),(R u95 Z1373 95),Z2499,Z3854⟩,⟨Z544,(R u98 Z1739 98),Z2799,Z4034⟩,⟨(R u95 Z753 95),Z1958,(R (R Z3119 u123 123) u128 128),(R u95 Z753 95)⟩,⟨(R u82 Z1113 82),(R Z2191 u59 59),Z3579,(R u82 Z1113 82)⟩⟩,⟨⟨Z315,Z1447,(R (R Z2642 u119 119) u123 123),Z3886⟩,⟨Z597,Z1789,(R (R Z2910 u119 119) u128 128),Z4064⟩,⟨(R u82 Z907 82),Z2040,(R Z3229 u128 128),(R u82 Z907 82)⟩,⟨(R u32 (R u23 Z1187 23) 32),Z2281,Z3632,(R u32 (R u23 Z1187 23) 32)⟩⟩,⟨⟨(R u1 Z426 1),(R u32 Z1501 32),Z2690,Z3923⟩,⟨Z634,(R u98 Z1841 98),(R Z2963 u125 125),Z4127⟩,⟨(R (R Z966 u81 81) u87 87),Z2093,Z3328,(R (R Z966 u81 81) u87 87)⟩,⟨(R Z1256 u17 17),Z2339,Z3733,(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1332 82),(R u63 Z2396 63),Z3813⟩,⟨Z522,(R u127 (R u95 Z1592 95) 127),Z2757,Z3960⟩,⟨Z713,(R Z1903 u97 97),(R Z3013 u114 114),Z713⟩,⟨Z1069,(R u98 Z2160 98),Z3536,Z1069⟩⟩,⟨⟨(R u65 Z231 65),(R u95 Z1384 95),Z2525,Z3861⟩,⟨Z548,Z1752,(R Z2805 u114 114),Z4044⟩,⟨(R Z772 u111 111),(R Z1983 u55 55),Z3177,(R Z772 u111 111)⟩,⟨(R u82 Z1121 82),Z2211,Z3594,(R u82 Z1121 82)⟩⟩,⟨⟨(R u23 Z319 23),Z1464,Z2652,(R (R Z3901 u8 8) u72 72)⟩,⟨(R Z615 u108 108),(R Z1794 u97 97),(R (R Z2933 u59 59) u61 61),Z4109⟩,⟨(R u23 Z922 23),(R u112 Z2051 112),(R u63 Z3266 63),(R u23 Z922 23)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),(R Z2302 u61 61),Z3641,(R (R (R Z1229 u72 72) u87 87) u96 96)⟩⟩,⟨⟨(R u65 Z443 65),Z1507,(R Z2697 u114 114),Z3930⟩,⟨Z648,Z1866,Z2969,Z4132⟩,⟨(R u82 Z998 82),Z2100,Z3337,(R u82 Z998 82)⟩,⟨Z1268,(R u112 Z2357 112),Z3741,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1285 u81 81),Z2363,Z3773⟩,⟨(R u65 Z452 65),(R u32 Z1515 32),(R (R Z2724 u55 55) u61 61),Z3939⟩,⟨Z659,Z1881,(R Z2991 u50 50),Z4157⟩,⟨(R u82 Z1011 82),(R Z2112 u97 97),Z3462,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1364 u28 28) u31 31) u59 59),(R u112 Z2476 112),Z3829⟩,⟨Z530,(R u32 (R (R Z1628 u28 28) u31 31) 32),Z2781,Z3971⟩,⟨Z735,(R u34 Z1922 34),Z3085,Z735⟩,⟨(R u18 Z1081 18),Z2171,Z3559,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1430,(R (R Z2615 u55 55) u59 59),Z3875⟩,⟨Z558,(R Z1769 u33 33),(R Z2882 u55 55),Z4053⟩,⟨(R u32 Z789 32),(R (R Z2008 u111 111) u119 119),(R Z3200 u61 61),(R u32 Z789 32)⟩,⟨(R u23 Z1141 23),(R (R Z2222 u111 111) u123 123),Z3614,(R u23 Z1141 23)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R u95 Z1474 95),Z2665,(R (R Z3912 u8 8) u72 72)⟩,⟨Z622,(R u34 Z1802 34),Z2947,Z4114⟩,⟨(R u23 Z936 23),Z2067,Z3317,(R u23 Z936 23)⟩,⟨Z1239,(R Z2324 u111 111),Z3686,Z1239⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1316 82),(R u112 Z2369 112),Z3789⟩,⟨(R Z510 u66 66),Z1534,Z2736,Z3949⟩,⟨Z665,Z1892,Z2997,Z4161⟩,⟨(R u23 Z1027 23),(R u34 Z2122 34),Z3467,(R u23 Z1027 23)⟩⟩,⟨⟨Z194,Z1369,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3837⟩,⟨Z541,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2788,Z3978⟩,⟨(R Z750 u31 31),(R u98 Z1942 98),(R (R Z3096 u28 28) u59 59),(R Z750 u31 31)⟩,⟨(R u82 Z1103 82),Z2179,Z3575,(R u82 Z1103 82)⟩⟩,⟨⟨(R (R Z299 u66 66) u72 72),(R Z1442 u96 96),Z2623,Z3883⟩,⟨Z562,Z1780,(R (R Z2906 u119 119) u128 128),Z4060⟩,⟨(R (R Z824 u72 72) u96 96),Z2014,(R (R Z3225 u125 125) u128 128),(R (R Z824 u72 72) u96 96)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R Z2249 u48 48),Z3618,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z421 1),(R u95 Z1487 95),Z2680,(R (R Z3916 u8 8) u72 72)⟩,⟨Z631,(R u98 Z1828 98),(R (R Z2960 u123 123) u125 125),Z4121⟩,⟨Z953,Z2080,Z3324,Z953⟩,⟨Z1248,Z2329,Z3719,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1328 82),Z2375,Z3805⟩,⟨Z518,(R Z1547 u96 96),(R (R Z2752 u119 119) u125 125),Z3956⟩,⟨Z701,(R Z1899 u97 97),Z3004,Z4165⟩,⟨(R Z1048 u17 17),(R u98 Z2148 98),Z3496,(R Z1048 u17 17)⟩⟩,⟨⟨(R u1 Z211 1),(R u95 Z1378 95),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3858⟩,⟨Z545,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2800 u114 114),Z4038⟩,⟨Z755,Z1971,(R (R (R Z3120 u108 108) u123 123) u128 128),Z755⟩,⟨(R u82 Z1114 82),(R Z2193 u59 59),Z3589,(R u82 Z1114 82)⟩⟩,⟨⟨(R u23 Z316 23),Z1452,(R (R Z2645 u119 119) u123 123),(R (R Z3895 u8 8) u72 72)⟩,⟨Z608,Z1790,Z2912,Z4103⟩,⟨(R u82 Z910 82),(R u112 Z2042 112),(R u63 Z3235 63),(R u82 Z910 82)⟩,⟨(R u32 (R u23 Z1191 23) 32),(R Z2297 u61 61),Z3633,(R u32 (R u23 Z1191 23) 32)⟩⟩,⟨⟨(R u65 Z434 65),(R u32 Z1502 32),Z2691,Z3924⟩,⟨Z637,(R Z1850 u108 108),(R (R Z2964 u123 123) u125 125),Z4128⟩,⟨Z970,Z2094,Z3331,Z970⟩,⟨(R Z1259 u17 17),Z2348,Z3735,(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1334 82),(R u63 Z2398 63),Z3816⟩,⟨Z524,(R u127 (R u95 Z1595 95) 127),Z2767,Z3964⟩,⟨Z722,(R u34 Z1910 34),(R Z3015 u114 114),Z722⟩,⟨(R (R Z1070 u81 81) u87 87),(R u98 Z2161 98),Z3540,(R (R Z1070 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1391 u123 123),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3866⟩,⟨Z551,Z1754,Z2859,Z4045⟩,⟨Z777,(R Z1984 u55 55),Z3194,Z777⟩,⟨Z1126,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3595,Z1126⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z1469 u31 31) u61 61),Z2654,(R (R Z3902 u8 8) u72 72)⟩,⟨(R Z616 u108 108),(R Z1795 u97 97),(R (R Z2934 u59 59) u61 61),Z4110⟩,⟨(R u23 Z924 23),(R u112 Z2054 112),(R u63 (R u32 Z3268 32) 63),(R u23 Z924 23)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z2307,Z3644,(R (R (R Z1232 u72 72) u87 87) u96 96)⟩⟩,⟨⟨(R u65 Z446 65),Z1509,(R Z2699 u114 114),Z3934⟩,⟨Z651,Z1867,Z2971,Z4153⟩,⟨(R u82 Z1000 82),Z2102,Z3339,(R u82 Z1000 82)⟩,⟨Z1274,(R u112 Z2358 112),Z3742,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1286 u81 81),Z2364,Z3774⟩,⟨Z486,(R u32 Z1516 32),(R (R Z2726 u55 55) u61 61),Z3940⟩,⟨Z660,Z1882,Z2992,Z4158⟩,⟨(R u82 Z1012 82),(R Z2114 u97 97),Z3463,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),Z3830⟩,⟨Z531,(R u32 (R (R Z1629 u28 28) u31 31) 32),Z2782,Z3975⟩,⟨(R Z747 u31 31),(R u98 Z1932 98),(R Z3092 u59 59),(R Z747 u31 31)⟩,⟨(R u18 Z1083 18),Z2172,Z3560,(R u18 Z1083 18)⟩⟩,⟨⟨Z244,Z1436,(R (R Z2616 u55 55) u59 59),Z3880⟩,⟨Z559,Z1777,(R Z2883 u55 55),Z4054⟩,⟨(R u112 Z807 112),(R (R Z2009 u111 111) u119 119),(R Z3201 u61 61),(R u112 Z807 112)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2226,Z3615,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z1479,(R Z2670 u50 50),(R (R Z3913 u8 8) u72 72)⟩,⟨Z626,(R u34 Z1811 34),Z2948,Z4118⟩,⟨Z937,Z2074,Z3318,Z937⟩,⟨Z1242,(R (R Z2325 u111 111) u125 125),Z3691,Z1242⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1319 82),(R u112 Z2370 112),Z3800⟩,⟨Z512,Z1535,(R (R Z2747 u119 119) u125 125),Z3950⟩,⟨Z666,Z1893,Z2998,Z4162⟩,⟨(R u23 Z1037 23),(R u34 Z2125 34),Z3488,(R u23 Z1037 23)⟩⟩,⟨⟨(R u1 Z205 1),Z1370,(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3841⟩,⟨Z542,(R u98 Z1735 98),Z2793,Z3979⟩,⟨Z751,(R u98 Z1943 98),Z3112,Z751⟩,⟨(R u82 Z1107 82),Z2183,Z3577,(R u82 Z1107 82)⟩⟩,⟨⟨Z300,(R Z1443 u96 96),Z2636,Z3884⟩,⟨Z563,Z1781,(R (R Z2907 u119 119) u128 128),Z4061⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2033 u8 8) u48 48),(R (R Z3226 u125 125) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1182,Z2276,Z3619,Z1182⟩⟩,⟨⟨(R u1 Z423 1),(R Z1498 u125 125),Z2681,(R (R Z3917 u8 8) u72 72)⟩,⟨Z632,(R u98 Z1837 98),(R (R Z2961 u123 123) u125 125),Z4122⟩,⟨Z963,(R Z2086 u33 33),Z3325,Z963⟩,⟨Z1251,Z2335,Z3722,Z1251⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1329 82),Z2380,Z3806⟩,⟨Z519,(R Z1549 u96 96),Z2753,Z3957⟩,⟨Z703,(R Z1900 u97 97),Z3007,Z4166⟩,⟨Z1058,(R u98 Z2151 98),Z3517,Z1058⟩⟩,⟨⟨(R u1 Z212 1),(R u95 Z1379 95),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3859⟩,⟨Z546,Z1746,(R Z2802 u114 114),Z4039⟩,⟨(R u95 Z756 95),(R Z1979 u55 55),(R (R (R Z3122 u108 108) u123 123) u128 128),(R u95 Z756 95)⟩,⟨(R u82 Z1115 82),(R Z2195 u59 59),Z3591,(R u82 Z1115 82)⟩⟩,⟨⟨(R u23 Z317 23),Z1453,(R (R Z2646 u119 119) u123 123),(R (R Z3896 u8 8) u72 72)⟩,⟨(R Z613 u108 108),Z1791,Z2922,Z4104⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2043,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 Z1197 32),(R Z2299 u61 61),Z3635,(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z437 65),(R u32 Z1503 32),Z2692,Z3928⟩,⟨Z638,Z1852,Z2965,Z4129⟩,⟨(R u18 Z983 18),Z2096,Z3333,(R u18 Z983 18)⟩,⟨(R Z1260 u17 17),(R Z2355 u48 48),Z3738,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1341,(R u63 Z2399 63),Z3817⟩,⟨Z525,(R u127 (R u95 Z1598 95) 127),Z2768,Z3965⟩,⟨Z724,(R u34 Z1911 34),(R Z3016 u114 114),Z724⟩,⟨(R (R Z1075 u81 81) u87 87),(R u98 Z2163 98),Z3542,(R (R Z1075 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z233 65),Z1424,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3868⟩,⟨Z554,Z1763,Z2872,Z4046⟩,⟨Z778,Z1985,Z3195,Z778⟩,⟨(R u23 Z1130 23),(R (R Z2218 u108 108) u111 111),Z3596,(R u23 Z1130 23)⟩⟩,⟨⟨Z341,(R (R Z1470 u31 31) u61 61),Z2655,(R (R Z3906 u8 8) u72 72)⟩,⟨(R Z617 u108 108),(R Z1796 u97 97),(R (R Z2935 u59 59) u61 61),Z4111⟩,⟨Z926,(R Z2060 u72 72),(R u63 Z3269 63),Z926⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),Z2309,Z3670,(R (R (R Z1233 u72 72) u87 87) u96 96)⟩⟩,⟨⟨(R u65 Z447 65),Z1510,Z2700,Z3936⟩,⟨Z653,Z1868,Z2972,Z4154⟩,⟨(R u82 Z1007 82),Z2103,Z3341,(R u82 Z1007 82)⟩,⟨Z1277,(R u112 Z2359 112),Z3756,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1288,(R u112 Z2367 112),Z3784⟩,⟨Z498,Z1525,Z2732,Z3944⟩,⟨Z663,Z1886,Z2994,Z4159⟩,⟨Z1023,(R Z2115 u97 97),Z3464,Z1023⟩⟩,⟨⟨Z187,(R (R Z1367 u31 31) u59 59),(R u112 (R (R Z2483 u108 108) u111 111) 112),Z3833⟩,⟨Z532,(R u32 (R Z1630 u31 31) 32),Z2783,Z3976⟩,⟨(R Z748 u31 31),(R u98 Z1936 98),(R (R Z3093 u28 28) u59 59),(R Z748 u31 31)⟩,⟨(R u18 Z1089 18),Z2174,Z3572,(R u18 Z1089 18)⟩⟩,⟨⟨Z281,Z1440,(R (R Z2619 u55 55) u59 59),Z3881⟩,⟨Z560,Z1778,(R Z2884 u55 55),Z4055⟩,⟨(R u112 Z810 112),(R (R Z2010 u111 111) u119 119),Z3220,(R u112 Z810 112)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2231,Z3616,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R u95 Z1484 95),Z2678,(R (R Z3914 u8 8) u72 72)⟩,⟨Z628,(R u34 Z1813 34),Z2958,Z4119⟩,⟨Z951,Z2076,Z3321,Z951⟩,⟨Z1245,(R (R Z2326 u111 111) u125 125),Z3697,Z1245⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1323 82),(R u112 Z2371 112),Z3801⟩,⟨Z515,Z1545,(R (R Z2748 u119 119) u125 125),Z3951⟩,⟨Z674,Z1894,Z3001,Z4163⟩,⟨(R u23 Z1038 23),(R u34 Z2128 34),Z3493,(R u23 Z1038 23)⟩⟩,⟨⟨(R u1 Z206 1),(R u95 Z1372 95),Z2488,Z3849⟩,⟨Z543,(R u98 Z1736 98),Z2794,Z3980⟩,⟨Z752,(R u98 Z1948 98),(R (R (R Z3118 u108 108) u123 123) u128 128),Z752⟩,⟨(R u82 Z1109 82),Z2185,Z3578,(R u82 Z1109 82)⟩⟩,⟨⟨(R u23 Z314 23),(R Z1445 u96 96),(R (R Z2641 u119 119) u123 123),Z3885⟩,⟨Z564,Z1782,(R (R Z2909 u119 119) u128 128),Z4063⟩,⟨(R u82 Z906 82),(R u112 Z2039 112),(R (R Z3227 u125 125) u128 128),(R u82 Z906 82)⟩,⟨(R u32 (R u23 Z1184 23) 32),Z2278,Z3620,(R u32 (R u23 Z1184 23) 32)⟩⟩,⟨⟨(R u1 Z424 1),Z1500,Z2682,Z3918⟩,⟨Z633,(R u98 Z1838 98),(R Z2962 u123 123),Z4123⟩,⟨(R (R Z964 u81 81) u87 87),Z2091,Z3327,(R (R Z964 u81 81) u87 87)⟩,⟨Z1254,Z2337,Z3725,Z1254⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1331 82),(R u63 Z2394 63),Z3810⟩,⟨Z520,(R Z1550 u96 96),Z2755,Z3959⟩,⟨Z704,(R Z1901 u97 97),Z3010,Z4167⟩,⟨Z1059,(R u98 Z2152 98),Z3524,Z1059⟩⟩,⟨⟨(R u1 Z213 1),Z1381,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3860⟩,⟨Z547,Z1751,(R Z2804 u114 114),Z4040⟩,⟨(R u95 Z758 95),(R Z1982 u55 55),(R (R Z3123 u108 108) u128 128),(R u95 Z758 95)⟩,⟨(R u82 Z1120 82),(R Z2196 u59 59),Z3593,(R u82 Z1120 82)⟩⟩,⟨⟨Z318,Z1455,Z2647,(R (R Z3897 u8 8) u72 72)⟩,⟨(R Z614 u108 108),Z1792,Z2932,Z4108⟩,⟨Z917,(R u112 Z2045 112),(R u63 Z3265 63),Z917⟩,⟨(R u32 Z1200 32),(R Z2300 u61 61),Z3639,(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z441 65),(R u32 Z1504 32),(R Z2696 u114 114),Z3929⟩,⟨Z643,Z1854,Z2966,Z4131⟩,⟨(R u82 Z997 82),Z2097,Z3335,(R u82 Z997 82)⟩,⟨Z1265,(R u112 Z2356 112),Z3739,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1355,(R u63 Z2401 63),Z3823⟩,⟨Z528,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R Z2776 u50 50),Z3969⟩,⟨Z726,(R u34 Z1916 34),(R Z3017 u114 114),Z726⟩,⟨Z1076,(R Z2166 u108 108),Z3543,Z1076⟩⟩,⟨⟨(R u65 Z237 65),Z1428,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3873⟩,⟨Z556,Z1764,(R Z2880 u55 55),Z4048⟩,⟨(R u32 Z780 32),(R (R Z2005 u111 111) u119 119),(R Z3198 u61 61),(R u32 Z780 32)⟩,⟨(R u23 Z1132 23),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3602,(R u23 Z1132 23)⟩⟩,⟨⟨Z344,(R (R Z1471 u31 31) u61 61),Z2656,(R (R Z3907 u8 8) u72 72)⟩,⟨Z618,Z1799,(R (R Z2938 u59 59) u61 61),Z4112⟩,⟨(R u23 Z934 23),Z2064,(R u63 (R u32 Z3271 32) 63),(R u23 Z934 23)⟩,⟨Z1235,Z2320,Z3682,Z1235⟩⟩,⟨⟨(R u65 Z449 65),(R u32 Z1512 32),(R (R Z2721 u55 55) u61 61),Z3937⟩,⟨Z654,(R Z1875 u33 33),Z2977,Z4155⟩,⟨(R u82 Z1009 82),Z2106,Z3445,(R u82 Z1009 82)⟩,⟨Z1280,Z2361,Z3763,Z1280⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
