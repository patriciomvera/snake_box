import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2539868 : Store4 := (node (node (node (node (node (lf 17314234374) (lf 16443154611) (lf 1666395641519816786) (lf 17314234374)) (node (lf 17044108140563) (lf 11732412989545260630046) (lf 3359035) (lf 17044108140563)) (node (lf 86441664369572614550798350) (lf 936862535504150670) (lf 86871082516496) (lf 86441664369572614550798350)) (node (lf 1342130966160048171) (lf 6241869853) (lf 1342130966160048171) (lf 1342130966160048171))) (node (node (lf 1663119) (lf 100617327796375) (lf 206715971502168) (lf 1663119)) (node (lf 101715094462601) (lf 15503794375) (lf 3162451) (lf 101715094462601)) (node (lf 2214830105) (lf 16309199059) (lf 1245208) (lf 2214830105)) (node (lf 15906218155) (lf 6375989279) (lf 15906218155) (lf 15906218155))) (node (node (lf 43433863553039) (lf 101717107875993) (lf 3326211) (lf 43433863553039)) (node (lf 50029859676187) (lf 14564270217) (lf 3424615) (lf 50029859676187)) (node (lf 12081004712) (lf 16443482325) (lf 1294366) (lf 12081004712)) (node (lf 96768768655502) (lf 1612345298024710182) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 6493974569610265067656) (lf 4094124077) (lf 3162407) (lf 6493974569610265067656)) (node (lf 981886983952629915) (lf 5436448781) (lf 3424633) (lf 981886983952629915)) (node (lf 1384489) (lf 119311240331416) (lf 119860592590926) (lf 1384489)) (node (lf 63225610002451) (lf 59930564976683) (lf 63225610002451) (lf 63225610002451)))) (node (node (node (lf 22541666230281) (lf 16443220149) (lf 133605898215603) (lf 22541666230281)) (node (lf 30238650327047) (lf 1515697) (lf 3277119) (lf 30238650327047)) (node (lf 88521357615247) (lf 1712209) (lf 119856431841296) (lf 88521357615247)) (node (lf 129204361732267) (lf 121510733455517) (lf 129204361732267) (lf 129204361732267))) (node (node (lf 909820593553129612) (lf 100617260679318) (lf 208914994790492) (lf 909820593553129612)) (node (lf 101715094446217) (lf 5973286983) (lf 3391835) (lf 101715094446217)) (node (lf 88521357631633) (lf 5973385299) (lf 113260167282716) (lf 88521357631633)) (node (lf 1433647) (lf 1585318751787155488) (lf 1433647) (lf 1433647))) (node (node (lf 10671497359) (lf 32439015923739) (lf 3547567) (lf 10671497359)) (node (lf 50029859659795) (lf 129206509478091) (lf 3391851) (lf 50029859659795)) (node (lf 30239724199943) (lf 14564253847) (lf 102266795671606) (lf 30239724199943)) (node (lf 97318524526737) (lf 127558852821158) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 7674638256168252833928) (lf 12685107381) (lf 3408175) (lf 7674638256168252833928)) (node (lf 103914386137229) (lf 13758980237) (lf 3375485) (lf 103914386137229)) (node (lf 11879653543) (lf 12765570287955624935450) (lf 133054732320846) (lf 11879653543)) (node (lf 133603213615283) (lf 129758144512170) (lf 133603213615283) (lf 133603213615283)))) (node (node (node (lf 109962438246537) (lf 31339772698647) (lf 133605831098546) (lf 109962438246537)) (node (lf 12282224791) (lf 178126521466952) (lf 3195205) (lf 12282224791)) (node (lf 87971601760398) (lf 114912858316945) (lf 85772107743256) (lf 87971601760398)) (node (lf 129205167055019) (lf 121510666338460) (lf 129205167055019) (lf 129205167055019))) (node (node (lf 13758603405) (lf 31339772715033) (lf 778303) (lf 13758603405)) (node (lf 6789122479188201341064) (lf 14027399367) (lf 3375457) (lf 6789122479188201341064)) (node (lf 88521223381137) (lf 7852433429) (lf 1277980) (lf 88521223381137)) (node (lf 11142112670088899641358) (lf 194621209395299) (lf 11142112670088899641358) (lf 11142112670088899641358))) (node (node (lf 11745353871) (lf 11584834533905444192282) (lf 3490077) (lf 11745353871)) (node (lf 102815008792731) (lf 15772262603) (lf 3285391) (lf 102815008792731)) (node (lf 100617059377319) (lf 14497136790) (lf 128655075131446) (lf 100617059377319)) (node (lf 11879653521) (lf 1908841) (lf 11879653521) (lf 11879653521))) (node (node (lf 3422773267) (lf 12684992669) (lf 3309875) (lf 3422773267)) (node (lf 8117288054694580748428) (lf 8707854109071898132620) (lf 3383707) (lf 8117288054694580748428)) (node (lf 11879653513) (lf 120960977617050) (lf 133055537627226) (lf 11879653513)) (node (lf 133053390684339) (lf 7315742797) (lf 133053390684339) (lf 133053390684339)))) (node (node (node (lf 1400973) (lf 11437260579666835849238) (lf 958517) (lf 1400973)) (node (lf 84628054252200188107210760) (lf 14228750536) (lf 3342663) (lf 84628054252200188107210760)) (node (lf 2214846493) (lf 114912656949392) (lf 113259898847256) (lf 2214846493)) (node (lf 3288703019) (lf 778319) (lf 3288703019) (lf 3288703019))) (node (node (lf 17043571204103) (lf 12416639157) (lf 3195139) (lf 17043571204103)) (node (lf 7969822190145161576584) (lf 14564335817) (lf 3514795) (lf 7969822190145161576584)) (node (lf 160532187676712) (lf 14295916693) (lf 113260301500446) (lf 160532187676712)) (node (lf 792729753094504590) (lf 16242262243) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 927837191354318991) (lf 846779546229620890) (lf 3522847) (lf 927837191354318991)) (node (lf 120409073885339) (lf 15772377291) (lf 3539315) (lf 120409073885339)) (node (lf 100067236446375) (lf 729161) (lf 126456320278586) (lf 100067236446375)) (node (lf 63225610018867) (lf 128108608430249) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 117108525703317) (lf 4228341791) (lf 3473719) (lf 117108525703317)) (node (lf 8117414157133615890572) (lf 12322848423588720623630) (lf 3506559) (lf 8117414157133615890572)) (node (lf 1400875) (lf 6241869909) (lf 1982578) (lf 1400875)) (node (lf 4094107701) (lf 15906717868) (lf 4094107701) (lf 4094107701))))) (node (node (node (node (lf 1543626759) (lf 12685090997) (lf 1666395641519816754) (lf 1543626759)) (node (lf 17044108140551) (lf 1548473) (lf 3391803) (lf 17044108140551)) (node (lf 86441664369572614550765582) (lf 114363102478478) (lf 100065222246416) (lf 86441664369572614550765582)) (node (lf 1342130966965354539) (lf 761941) (lf 1342130966965354539) (lf 1342130966965354539))) (node (node (lf 1400987) (lf 101167352135846) (lf 206715971502136) (lf 1400987)) (node (lf 119307280507017) (lf 15503843527) (lf 3277139) (lf 119307280507017)) (node (lf 2214830097) (lf 133605361361107) (lf 86871887822876) (lf 2214830097)) (node (lf 15906250925) (lf 1585318752055656528) (lf 15906250925) (lf 15906250925))) (node (node (lf 25840603750407) (lf 12416622745) (lf 3449251) (lf 25840603750407)) (node (lf 50029725442067) (lf 8560262142083443769480) (lf 3457383) (lf 50029725442067)) (node (lf 1368103) (lf 14832803989) (lf 100067235512366) (lf 1368103)) (node (lf 96218677297294) (lf 128108608643271) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 7674566190327676371080) (lf 4094124061) (lf 3211559) (lf 7674566190327676371080)) (node (lf 85837127663781805736280084) (lf 14027432139) (lf 3449251) (lf 85837127663781805736280084)) (node (lf 3825606697) (lf 1794139) (lf 126457662455886) (lf 3825606697)) (node (lf 11289920815357093109778) (lf 1630362445917470762) (lf 11289920815357093109778) (lf 11289920815357093109778)))) (node (node (node (lf 92919001391241) (lf 9002857885867424759956) (lf 134156727894226) (lf 92919001391241)) (node (lf 100615985504407) (lf 1515681) (lf 3350935) (lf 100615985504407)) (node (lf 720663361889681550) (lf 5436465229) (lf 126453501706256) (lf 720663361889681550)) (node (lf 12550774955) (lf 121510733389981) (lf 12550774955) (lf 12550774955))) (node (node (lf 10537279629) (lf 1515577) (lf 208914994790460) (lf 10537279629)) (node (lf 119307280490633) (lf 7047028807) (lf 3490139) (lf 119307280490633)) (node (lf 10805829789) (lf 6241820755) (lf 119857237147676) (lf 10805829789)) (node (lf 25841409253391) (lf 1859683) (lf 25841409253391) (lf 25841409253391))) (node (node (lf 11745239183) (lf 11584834534455804051498) (lf 3383707) (lf 11745239183)) (node (lf 50031738740763) (lf 13893214411) (lf 3441003) (lf 50031738740763)) (node (lf 56628540203047) (lf 14161600663) (lf 113261912113206) (lf 56628540203047)) (node (lf 11879702697) (lf 1044962122311188646) (lf 11879702697) (lf 11879702697))) (node (node (lf 1543675923) (lf 12685107373) (lf 3457327) (lf 1543675923)) (node (lf 121506572181645) (lf 14832771277) (lf 3391869) (lf 121506572181645)) (node (lf 12416524455) (lf 12765570287405265141786) (lf 126458467762266) (lf 12416524455)) (node (lf 133603213631667) (lf 129758144315562) (lf 133603213631667) (lf 133603213631667)))) (node (node (node (lf 109962438312073) (lf 30239992635415) (lf 2007157) (lf 109962438312073)) (node (lf 100066162573463) (lf 1679561) (lf 3293509) (lf 100066162573463)) (node (lf 87421510402190) (lf 114912858284177) (lf 86871619387416) (lf 87421510402190)) (node (lf 15772016811) (lf 121510666272924) (lf 15772016811) (lf 15772016811))) (node (node (lf 95118293082253) (lf 3825655849) (lf 25636356158) (lf 95118293082253)) (node (lf 7969714099905612644488) (lf 14564270279) (lf 3408225) (lf 7969714099905612644488)) (node (lf 10805813401) (lf 14564368595) (lf 95668115193886) (lf 10805813401)) (node (lf 11142112669538808283150) (lf 133606435250403) (lf 11142112669538808283150) (lf 11142112669538808283150))) (node (node (lf 13892837519) (lf 103366643826858) (lf 3359007) (lf 13892837519)) (node (lf 120407194837147) (lf 129207314800843) (lf 3482023) (lf 120407194837147)) (node (lf 127005338443943) (lf 14094483606) (lf 1490998) (lf 127005338443943)) (node (lf 797232803100295312) (lf 7047274569) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 5570256915) (lf 851282596235411612) (lf 3359031) (lf 5570256915)) (node (lf 8117414157133615939732) (lf 1695823) (lf 3408255) (lf 8117414157133615939732)) (node (lf 15637815465) (lf 120960977551514) (lf 128658296356966) (lf 15637815465)) (node (lf 133053390700723) (lf 7315742765) (lf 133053390700723) (lf 133053390700723)))) (node (node (node (lf 1663117) (lf 11437260579116744491030) (lf 16443654356) (lf 1663117)) (node (lf 84122774184073) (lf 1630279) (lf 3359055) (lf 84122774184073)) (node (lf 18144022437905) (lf 1728595) (lf 119856968712216) (lf 18144022437905)) (node (lf 4094009387) (lf 778271) (lf 4094009387) (lf 4094009387))) (node (node (lf 43431850270727) (lf 101717107974297) (lf 3227907) (lf 43431850270727)) (node (lf 7969822190145161560200) (lf 15638077641) (lf 3539297) (lf 7969822190145161560200)) (node (lf 1417385) (lf 14832836821) (lf 119857371365406) (lf 1417385)) (node (lf 96768768688294) (lf 1892455) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 44533509398543) (lf 102816283967642) (lf 3178789) (lf 44533509398543)) (node (lf 12550660251) (lf 1053962173398221003) (lf 3252619) (lf 12550660251)) (node (lf 126455515512999) (lf 729113) (lf 128655343566906) (lf 126455515512999)) (node (lf 63225878454323) (lf 15638249672) (lf 63225878454323) (lf 63225878454323))) (node (node (lf 116560313385109) (lf 4228309039) (lf 3522871) (lf 116560313385109)) (node (lf 1302559) (lf 12322848423588720590862) (lf 3539327) (lf 1302559)) (node (lf 32438747504683) (lf 6241869901) (lf 32438747504683) (lf 32438747504683)) (node (lf 12416622771) (lf 15906472108) (lf 12416622771) (lf 12416622771))))) (node (node (node (node (lf 2617368583) (lf 16443187381) (lf 1666395641519685682) (lf 2617368583)) (node (lf 30238650343447) (lf 1548465) (lf 3506491) (lf 30238650343447)) (node (lf 86441664369572064459407374) (lf 114363102445710) (lf 102264245534736) (lf 86441664369572064459407374)) (node (lf 102816082665643) (lf 761933) (lf 102816082665643) (lf 102816082665643))) (node (node (lf 1663131) (lf 101167352135830) (lf 206715971371064) (lf 1663131)) (node (lf 119309428007063) (lf 126457663258823) (lf 3342675) (lf 119309428007063)) (node (lf 2214797329) (lf 16309248211) (lf 100066027552796) (lf 2214797329)) (node (lf 15906349229) (lf 1585318752055656480) (lf 15906349229) (lf 15906349229))) (node (node (lf 43432789794823) (lf 12416524441) (lf 3482023) (lf 43432789794823)) (node (lf 50031738724379) (lf 1663051) (lf 3178857) (lf 50031738724379)) (node (lf 30239724216359) (lf 14564352199) (lf 113261375242286) (lf 30239724216359)) (node (lf 1450033) (lf 127008828350631) (lf 1450033) (lf 1450033))) (node (node (lf 7674638247921714299016) (lf 4094074909) (lf 3309863) (lf 7674638247921714299016)) (node (lf 85837127663781805736280076) (lf 14832738507) (lf 3187075) (lf 85837127663781805736280076)) (node (lf 7046832169) (lf 12765570287955625001034) (lf 128656685744206) (lf 7046832169)) (node (lf 102816619602099) (lf 1630361895557480490) (lf 102816619602099) (lf 102816619602099)))) (node (node (node (lf 110511187435657) (lf 1499191) (lf 134156727894194) (lf 110511187435657)) (node (lf 10671562903) (lf 1450145) (lf 3547567) (lf 10671562903)) (node (lf 87971601793174) (lf 5436465225) (lf 1179664) (lf 87971601793174)) (node (lf 129205167038635) (lf 121510666338508) (lf 129205167038635) (lf 129205167038635))) (node (node (lf 11611021453) (lf 31339772813337) (lf 208914994659388) (lf 11611021453)) (node (lf 119309428007061) (lf 5973352521) (lf 3539291) (lf 119309428007061)) (node (lf 10805829785) (lf 7852433491) (lf 126454307012636) (lf 10805829785)) (node (lf 11142112670088899674150) (lf 63229100089443) (lf 11142112670088899674150) (lf 11142112670088899674150))) (node (node (lf 13892722831) (lf 11584834534455804051482) (lf 3522841) (lf 13892722831)) (node (lf 10404224882845128286226) (lf 129207314784459) (lf 3457387) (lf 10404224882845128286226)) (node (lf 10847144907794660253702) (lf 14497235142) (lf 119858981978166) (lf 10847144907794660253702)) (node (lf 11879702673) (lf 127558852591782) (lf 11879702673) (lf 11879702673))) (node (node (lf 3422740499) (lf 12685107357) (lf 3506479) (lf 3422740499)) (node (lf 121508719730837) (lf 15906513101) (lf 3416479) (lf 121508719730837)) (node (lf 11342766217) (lf 120960977617098) (lf 128657491050586) (lf 11342766217)) (node (lf 102266796671155) (lf 129207784521898) (lf 102266796671155) (lf 102266796671155)))) (node (node (node (lf 1171597) (lf 11437260579666835947558) (lf 958579) (lf 1171597)) (node (lf 1253401) (lf 1745097) (lf 3342661) (lf 1253401)) (node (lf 1318945) (lf 114912791199888) (lf 95667712540696) (lf 1318945)) (node (lf 15772115115) (lf 121510263619740) (lf 15772115115) (lf 15772115115))) (node (node (lf 112710479126669) (lf 3825655833) (lf 3162371) (lf 112710479126669)) (node (lf 7969822190145161576596) (lf 15638012103) (lf 3440993) (lf 7969822190145161576596)) (node (lf 10805813393) (lf 14832804051) (lf 100066161770526) (lf 10805813393)) (node (lf 97318524510375) (lf 15705358563) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 13892968591) (lf 103366643826842) (lf 3473695) (lf 13892968591)) (node (lf 12550643867) (lf 14698537163) (lf 3391859) (lf 12550643867)) (node (lf 127005875314855) (lf 1777753) (lf 113262180548666) (lf 127005875314855)) (node (lf 1466419) (lf 7047274537) (lf 1466419) (lf 1466419))) (node (node (lf 29139004497941) (lf 4228341815) (lf 3408183) (lf 29139004497941)) (node (lf 8117414157133615939724) (lf 44535523139599) (lf 3441023) (lf 8117414157133615939724)) (node (lf 15637749897) (lf 120410617757850) (lf 1884262) (lf 15637749897)) (node (lf 1482805) (lf 130307900154029) (lf 1482805) (lf 1482805)))) (node (node (node (lf 1269903) (lf 101717107957927) (lf 16443408564) (lf 1269903)) (node (lf 101715094462613) (lf 1468216364308684806) (lf 3457359) (lf 101715094462613)) (node (lf 2214846489) (lf 1522266157712302098) (lf 126454038577176) (lf 2214846489)) (node (lf 11879686315) (lf 6376087631) (lf 11879686315) (lf 11879686315))) (node (node (lf 25840603766799) (lf 12416639145) (lf 3260675) (lf 25840603766799)) (node (lf 1269787) (lf 14027399305) (lf 3342691) (lf 1269787)) (node (lf 1482921) (lf 16443449557) (lf 126454441230366) (lf 1482921)) (node (lf 792729753094504590) (lf 1612345848116297798) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 97316510998665) (lf 1548349) (lf 3260709) (lf 97316510998665)) (node (lf 14698143899) (lf 5436448843) (lf 3375481) (lf 14698143899)) (node (lf 126456052383911) (lf 14564368537) (lf 1523770) (lf 126456052383911)) (node (lf 32439284424723) (lf 15638003880) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 116560313417877) (lf 4228309023) (lf 3178809) (lf 116560313417877)) (node (lf 17044242358287) (lf 12322848423038629232654) (lf 83572547584016) (lf 17044242358287)) (node (lf 58827026571307) (lf 761947) (lf 58827026571307) (lf 58827026571307)) (node (lf 12685058227) (lf 1990771) (lf 12685058227) (lf 12685058227))))) (node (node (node (node (lf 4764852231) (lf 12685058197) (lf 1666395090623021106) (lf 4764852231)) (node (lf 30238650327059) (lf 1548449) (lf 3522875) (lf 30238650327059)) (node (lf 88521357615255) (lf 113813011087502) (lf 113259361976336) (lf 88521357615255)) (node (lf 11745468587) (lf 761885) (lf 11745468587) (lf 11745468587))) (node (node (lf 1663147) (lf 101167352037526) (lf 206715166064696) (lf 1663147)) (node (lf 119307817394325) (lf 1646665) (lf 3359067) (lf 119307817394325)) (node (lf 88521357631641) (lf 133055538430163) (lf 102265050841116) (lf 88521357631641)) (node (lf 8707709976289488486540) (lf 1585318752055590944) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 43433863667727) (lf 1531963) (lf 3514795) (lf 43433863667727)) (node (lf 32437673615379) (lf 58829979639883) (lf 3309929) (lf 32437673615379)) (node (lf 56628540153895) (lf 14564352151) (lf 1425454) (lf 56628540153895)) (node (lf 11879702701) (lf 127558852821190) (lf 11879702701) (lf 11879702701))) (node (node (lf 7674638256168252850316) (lf 4094009373) (lf 3309867) (lf 7674638256168252850316)) (node (lf 103914386186389) (lf 15906480331) (lf 3219847) (lf 103914386186389)) (node (lf 7046897705) (lf 12765570287955625000986) (lf 1687630) (lf 7046897705)) (node (lf 133602945179827) (lf 129758144512202) (lf 133602945179827) (lf 133602945179827)))) (node (node (node (lf 110512261243017) (lf 34638441930791) (lf 134156727763122) (lf 110512261243017)) (node (lf 12282175639) (lf 103366442483872) (lf 3178821) (lf 12282175639)) (node (lf 87971601793166) (lf 5436465169) (lf 133050571571216) (lf 87971601793166)) (node (lf 12550791339) (lf 995415378645057692) (lf 12550791339) (lf 12550791339))) (node (node (lf 11611119757) (lf 3825655861) (lf 208914457788476) (lf 11611119757)) (node (lf 119309428007049) (lf 7047159881) (lf 3318163) (lf 119309428007049)) (node (lf 10805829777) (lf 6241853525) (lf 128653330300956) (lf 10805829777)) (node (lf 11142112670088899674126) (lf 194620672491619) (lf 11142112670088899674126) (lf 11142112670088899674126))) (node (node (lf 113810124972175) (lf 11584834534455803985946) (lf 3244315) (lf 113810124972175)) (node (lf 10671595675) (lf 14698520779) (lf 3539307) (lf 10671595675)) (node (lf 10847144912192706764806) (lf 14497235094) (lf 126456051843126) (lf 10847144912192706764806)) (node (lf 11879686289) (lf 127008761233574) (lf 11879686289) (lf 11879686289))) (node (node (lf 5570224147) (lf 12685058205) (lf 3522863) (lf 5570224147)) (node (lf 6936696433977169445004) (lf 15906611405) (lf 3359103) (lf 6936696433977169445004)) (node (lf 15637749927) (lf 990912328639266970) (lf 1785946) (lf 15637749927)) (node (lf 133053122248883) (lf 1941613) (lf 133053122248883) (lf 133053122248883)))) (node (node (node (lf 1269901) (lf 11437260579666835947542) (lf 958549) (lf 1269901)) (node (lf 84628054252200188107210772) (lf 1745101) (lf 3211591) (lf 84628054252200188107210772)) (node (lf 18144022470681) (lf 114912791167120) (lf 102264782405656) (lf 18144022470681)) (node (lf 1053944579064430763) (lf 778331) (lf 1053944579064430763) (lf 1053944579064430763))) (node (node (lf 1171471) (lf 11511025036863824265240) (lf 3187075) (lf 1171471)) (node (lf 7969822186296669536392) (lf 13490512009) (lf 3490145) (lf 7969822186296669536392)) (node (lf 10805780625) (lf 16443416787) (lf 102265185058846) (lf 10805780625)) (node (lf 97318524477583) (lf 16242229475) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 113811198828687) (lf 103366643761306) (lf 3490079) (lf 113811198828687)) (node (lf 14698127515) (lf 15772278987) (lf 3424627) (lf 14698127515)) (node (lf 127005875364007) (lf 729173) (lf 119859250413626) (lf 127005875364007)) (node (lf 32439284441139) (lf 1621353597059530792) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 99516339658901) (lf 4228341807) (lf 3424567) (lf 99516339658901)) (node (lf 8117414155484147122316) (lf 12322848423588720623686) (lf 3473791) (lf 8117414155484147122316)) (node (lf 8560118009301034123400) (lf 1810525) (lf 1917034) (lf 8560118009301034123400)) (node (lf 3825639475) (lf 15906717900) (lf 3825639475) (lf 3825639475)))) (node (node (node (lf 1400975) (lf 101717107957911) (lf 7852597305) (lf 1400975)) (node (lf 119307280507029) (lf 13893181639) (lf 3490127) (lf 119307280507029)) (node (lf 2214846481) (lf 14698586323) (lf 128653061865496) (lf 2214846481)) (node (lf 12684992683) (lf 6376087583) (lf 12684992683) (lf 12684992683))) (node (node (lf 43432789811215) (lf 12416639129) (lf 3293443) (lf 43432789811215)) (node (lf 32437673631771) (lf 15638143177) (lf 3359079) (lf 32437673631771)) (node (lf 1482925) (lf 14564368533) (lf 128653464518686) (lf 1482925)) (node (lf 96768768688270) (lf 1612345848116297766) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 114910844559497) (lf 4094124085) (lf 3309861) (lf 114910844559497)) (node (lf 14698373275) (lf 6241787981) (lf 3408249) (lf 14698373275)) (node (lf 126456052433063) (lf 14564270233) (lf 133053390143546) (lf 126456052433063)) (node (lf 63225878470707) (lf 1925227) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 1237015) (lf 4228243487) (lf 3277113) (lf 1237015)) (node (lf 86441664369572614550798358) (lf 114363102478534) (lf 85771570872336) (lf 86441664369572614550798358)) (node (lf 58827831894059) (lf 6241869853) (lf 58827831894059) (lf 58827831894059)) (node (lf 12148170901) (lf 63228563054643) (lf 12148170901) (lf 12148170901))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa622bdc3250699 0xac4181457d8572 0x13c425f457f860e 0x114e2788452897f) (w 0xc0a2c0c35b0a41 0x138c27045838622 0x161e15c83608b0b 0x12d22c4c35f0531)) (q (w 0x12c225ac4e109c6 0x1386081845388a6 0x111c27cc4f90865 0x1636081858b88ae) (w 0x112e22584ef0865 0x13c426e458f89ba 0x12c427884ee8b23 0xea42c9c43309df))) (q (q (w 0x120627884808b2b 0x4e424984af08bd 0x163c21244938522 0x165e22284c28b1f) (w 0x164423945998782 0x166e169836c8b23 0xdb22cec16f07b9 0xb8c2be459f864a)) (q (w 0xa622d1c3050b43 0xa62188c3110626 0x112422c45a585e2 0x169e0c881c288b3) (w 0x14c22d4c1eb04a5 0x4022d5c56f06fe 0x168c18345ad8196 0x16be0bf81ae8b47)))) (q (q (q (w 0x44a2d8c2a30ad5 0xcf420545b38122 0x10722dac321069e 0xae41a84205840a) (w 0x841f542b98562 0x16e60fd81ec8b6f 0x5022ddc1570791 0x13b425945bd8486)) (q (w 0x23408644b389d6 0x170604681108b7f 0x12da2e1c057021d 0x134c24e44b78972) (w 0x171609685be893b 0x11b424fc4b9093d 0x110e221847688db 0x14da23bc453074d))) (q (q (w 0x13c425345c784ea 0x120a2e4c4b1094f 0x49c2df45cb89da 0x173615182fe8b7f) (w 0x16f227ac4f50865 0xd742c445bd848a 0x173e222846a8b13 0x932239c4f108e5)) (q (w 0x134c27b45d183aa 0x6c4235c43308d6 0x11be224846e8ba7 0x13aa2eac187037d) (w 0x111c22b45d789da 0x115e02b8112888f 0xa422ecc1c70281 0x1540e145db891e))))) (q (q (q (q (w 0x177e16a83728bbb 0xc1a2f0c051021d 0x17961ba85e38696 0x179e12a802304a5) (w 0xfaa2f4c593074d 0xecc1f445eb8322 0x126e278849a8bdb 0x13b425444f18962)) (q (w 0x17be14f83048953 0x1f222ac49d08a9 0x81e103834301da 0x1276182802105fd) (w 0x1f22f8c2d506d9 0xe2c078407d83fe 0x1540c781be8be7 0x67c0d283ea8beb))) (q (q (w 0x17de17683fa833f 0x17e614a82970631 0x93a2fdc4150849 0x135a2fec26302fe) (w 0x7c03044d789c6 0x112426c45ff8032 0x15340a5856a89b3 0x109e26e84268c03)) (q (w 0x952301c3090609 0x137a302c1fb0406 0x139421a44df8bae 0x4e4000845b0c0f) (w 0x1092305c17d0c13 0x13b426a460d86b6 0x183e0bf81b289ab 0x2308c12d0a31)))) (q (q (q (w 0x43a21ac437086a 0x105420244378256 0x120c27684688c27 0x18561cc856888d3) (w 0x158230bc3990a95 0x86230cc3970732 0x1124243461b8296 0x121e11a860c8893)) (q (w 0xf02306c07f0225 0xe1c214461d8296 0x111622284788853 0x11e6011802507d9) (w 0xfb230fc2d3060d 0x14e2310c01f0042 0x43a311c3990736 0x1332312c023003e))) (q (q (w 0x5a40df44cd89a6 0x111622284c289a7 0x92a261c4ed0991 0xe642aa44c98892) (w 0x18a61cc85628c4f 0x184611a83990c21 0xdd2250c4e50941 0x138c260462b864a)) (q (w 0x138e15183068983 0x43a316c01d0605 0xa62317c1bf0046 0xae41a786318676) (w 0x15c181463385d6 0x11ec26c84068c6b 0xdc226cc21b075a 0xb0414c463785ca)))))) (q (q (q (q (q (w 0xcd414c42c1867a 0x178e02985e28c73 0xc1a31dc1930385 0x181c247463d80ae) (w 0x1822247c2910002 0x10720eec1d703ba 0x9c407746078412 0x124087463f805e)) (q (w 0x190e0f5825a8c83 0x1592322c26b04ad 0xe642a246478732 0xe4414b83928a8b) (w 0xe4e01283068723 0x102a324c325069d 0xc8c1b8864b8682 0x193616982fe8647))) (q (q (w 0x193e2a1803d0a05 0x3fc328c4530749 0x18de31b83748ca7 0x163a32ac3c5076d) (w 0x164c1d24657882a 0x196e25484f28cb3 0xdf432ec43306ca 0xac41e6465f872e)) (q (w 0x941b646618576 0xadc009466386e2 0x32c13c80fe8ccb 0xb1c06083688ccf) (w 0x80410482528cd3 0x19ae22983a88413 0x19b613c80bf01fd 0xda2337c2a306a5)))) (q (q (q (w 0x134c0e1467186fa 0x18b6012862c89a7 0x19ce1b385c90749 0x43a33ac1eb0819) (w 0x19ac07f467781a6 0x190e0ca86428cd7 0xe9233cc30d0751 0x4bc085467b86b6)) (q (w 0x13cc219410b8092 0x19fe1c386588cfb 0x13ca340c37d0cb1 0x13ae21984eb09da) (w 0x150a24ac4950521 0x13dc21944f384fa 0x94422484fa89ef 0x123423d46838866))) (q (q (w 0x10cc10b84fb08f7 0xfea343c2350d0b 0x11ec10d41a18342 0x1a2e152834c8d13) (w 0x102c20882010839 0x1a3e0ad82228d1b 0x1a46111813d02b5 0xe9a349c3b30d19)) (q (w 0x8f411145c98b92 0xf1c2ce83ce8d2b 0x120c276867c8b3b 0xda2276c24f0907) (w 0xb341b646978196 0x1a661cf8432859b 0xfc17c84f1074d 0x12ae25c84aa89e3))))) (q (q (q (q (w 0xdd234dc33b06d9 0x9c1f3469d81be 0x932350c3e90d3f 0x13cc29944838906) (w 0x1a6427783a689e7 0x196c1b344ef86fa 0x9b412a45338866 0x1a66151834c8cb7)) (q (w 0x17b62f683b30d3d 0x1a7e086801d0221 0xbea351c03f0201 0xd0430346a58536) (w 0x199e1cf86668d4f 0x19c2354c0510c75 0x18443114671872e 0x188e1cb86808c23))) (q (q (w 0x19ca335c39b0cd5 0xe6c2774673872e 0x46e08d866689df 0x221fc43f0001) (w 0x10e400044418882 0x10ee21d80008873 0x4e2000c43d0001 0x117409c443d88b6)) (q (w 0x4e622f813888b7 0xa42140c4890501 0x13ec21942918922 0x114625c84508867) (w 0x1182226c48d0899 0x139c21c445d89ca 0xa4627382908873 0x221dc4db0875)))) (q (q (q (w 0x134422d400189a2 0x10fe257843e88b7 0x17f2220c48b0881 0xf54249445f84ee) (w 0x10fc238446187a6 0x122619a864a88e3 0x122e20683370821 0x103a246c3810cd1)) (q (w 0xc6c2074491883a 0x13e422380fe895f 0x134618d834e8973 0x136e060838106cd) (w 0xd3a272c2c70cb9 0xc9c1a644e7811a 0x2f418d836689f7 0xcf4190840a8bfb))) (q (q (w 0x197606b83728c97 0x1972334c26f0281 0xb641b9465d85b2 0x1aae03e80b68d03) (w 0x1ab61e782b50791 0x1a4620e82050d21 0x7ba357c07f06a5 0x1ac612d825703fa)) (q (w 0x95a23bc47701fd 0x1ad60ca86b381aa 0x1ade135818d04ad 0x1ae614a82a109f5) (w 0x88a35dc07f09a1 0xe2414c46bd83d6 0xbbc0d043898716 0x10ba0d0c3e707da))))))) (q (q (q (q (q (q (w 0x7ec0f843e78966 0x1a92114c229044e 0x12ce0898351006e 0xfb22d0c3330b41) (w 0xbac2be46a58046 0x7bc129457d8676 0x13d426b84008d7f 0x1b0e00580b88d83)) (q (w 0x6360f5818d04a5 0xa62362c08501fd 0xcc03046c785d6 0x1b2e0f5868e8d93) (w 0x43a366c2a3078d 0x13418346cf809e 0xd0419b859a8da3 0x17340108304866f))) (q (q (w 0xdca36ac2a30da7 0xb542e646d78712 0x1b6e20a842c8db3 0xe9236ec2bf0b39) (w 0xa4424b44b5896a 0xf540a383be8523 0xf561628302828f 0xc0a36fc2e50c61)) (q (w 0xb242c146e185ae 0x160e012810e8593 0x7f40f646e3860e 0x1b9e16283068dcb) (w 0xc9a31cc2e50c71 0x1b741e346e98666 0xbb617682988dbb 0xe92375c29f0699)))) (q (q (q (w 0x4421f3c38707ce 0x179408946ed809e 0x64412d45e585aa 0x1bc61d983ec8ddf) (w 0x10fa379c0c70881 0x7f412d46f58192 0x36412b46f784ae 0x19ce1bf86728df3)) (q (w 0x70a37dc055060d 0x195237ec4d302ba 0x54c1e446ff87fa 0x1c0e0f482528e03) (w 0x6ea382c2710cd1 0xe7c080470782a6 0x48c29147098182 0x1c3602683028e17))) (q (q (w 0xc1c2be801d06dd 0xc62387c2d505fe 0x1c3c34c471185d6 0xe6c2a0470f8546) (w 0x17c624485f08e27 0x1c4a222c4450781 0x37430c471580a2 0xa340df47178e26)) (q (w 0x1ba637483508e33 0x1b1a38dc0db021d 0x1b1e1ba8373066a 0x8040f642b18562) (w 0x1bf238ec4110816 0x8c38c471f8046 0x1c4c08987198222 0x16841a847158e2a))))) (q (q (q (q (w 0x33c21b45a1860a 0x18f415186fc886f 0x1c8608780250046 0xa92391c0dd021d) (w 0x1c961a9834f0566 0x1042393c3250821 0x806192840b0402 0xc9410081ed0821)) (q (w 0xd6c30885fa8e53 0x1cae1cc85668bf7 0x63c396c28704ad 0x1cc602885b28e5f) (w 0xdd2399c157044d 0x15c08987358696 0x1c4c39582d50c7a 0x86a39bc71301ba))) (q (q (w 0x15c40ef83ad088a 0xed409e81ed0822 0x16c4151834b02ba 0x9c2b6863d0536) (w 0x6fc2ab81430326 0x10c414685f50382 0x2442a6807f00ae 0x1cac1cb87370e2a)) (q (w 0x1c5404887210e26 0x1116389872b00ae 0x5622b6c0530dc5 0xf1e1e383cf02de) (w 0x15b22b8c28900c1 0xe5c2b745b18546 0x1b8e1d583e48beb 0x17d2234c4690495)))) (q (q (q (w 0xf3a38ac7130e46 0x14c39547218546 0xf0239bc7130e57 0xac418147398536) (w 0xa8414c42b1860e 0x1c5639b87148e77 0x89239bc2a3078d 0x4f40b5873d83e2)) (q (w 0x17d20b5c22902b6 0xa72114c71301ba 0xa7c38842918522 0x1012388c3070606) (w 0x11bc0d6440589aa 0x1d060ef82148e7f 0xa8c27185a10cdd 0xccc1a285a28b43))) (q (q (w 0x8a42f285f4868b 0x1c5c08942298e26 0x15ea089c2290e26 0x109414c83550542) (w 0x75420784130682 0x1fc2188611042e 0x18dc1b880910c2e 0x44c08382290c32)) (q (w 0x11ec2c287150e26 0xed41f284cf0996 0xb1404887290756 0x11142a2817f048e) (w 0x41c1ba82d90c8e 0x186438981130e2a 0xe6428c44cb8452 0x13742fd8714899f)))))) (q (q (q (q (q (w 0x77c308821708e6 0x1fc21884cb0c2a 0x23426780910c2e 0x8a438981130e2a) (w 0x11cc396862688e7 0x41c30c8375004e 0x8a438981130e2a 0x10c40a584d888e7)) (q (w 0x132c1e386288997 0x95c0ca86470772 0x15140ea81ef03fa 0x1c54083807f088a) (w 0xc6c38980910c2e 0xc9430a81130696 0x132e114861908e6 0x97423a85d70db5))) (q (q (w 0x1b6c26f8422899f 0x50c1e583d1082a 0x10c430884cf0432 0xf2e1bb825d0e2a) (w 0xf2c267861b0c51 0x151438a84310c22 0xee41b98377088a 0x96c12a8195004e)) (q (w 0x1c54083807f0996 0xd2c38980910c2e 0x11cc19286150226 0x184a1e5c2290c32) (w 0x184410b847509aa 0xc6c03f87150862 0x18541e5862703be 0x44c0488617064a)))) (q (q (q (w 0x8a430c84730e26 0x8a60d283fa8227 0xd3a1e5c4690365 0x1cac08943d186c2) (w 0xc241ea41138e26 0x684352837287ab 0x75c12f824a888b 0xeb420141d784ea)) (q (w 0xfa417383ec88d3 0x104023850085cf 0x14e401e85068083 0x9ec29a40418082) (w 0x11c2c6447384fe 0x132e01a806888eb 0x14a2267c3250815 0x13662aa8539017e))) (q (q (w 0x15742a080bf0a61 0x15161c383a489bf 0xb9c1f4822904ad 0x132626484328453) (w 0x10c41bf85c906d1 0x17660e585d88b93 0x6fa2e3c5c70a69 0x9e42a445e5803a)) (q (w 0x11cc27945f584fa 0x13ce06d810c88e7 0x171a2fdc18f04ad 0x179412b45c78bea) (w 0x109625a84248beb 0x7ee0fd820304a5 0x149a101c30f0acd 0x144225ac5170242))))) (q (q (q (q (w 0xd6c28d461186b6 0x55c31a87248c2b 0xdfc29346178122 0xbde16382f68c33) (w 0xf4230dc1ef04a9 0xf461498297064e 0x15a2302c6050c35 0x10542874569882a)) (q (w 0x109621884248a1f 0x36c087801f04ad 0x189e13d85468c37 0xeb42a746298aa6) (w 0x1a96010862a8c8f 0x1c4e2a0827d0aa5 0x1c5638980510c51 0x1c5638a871b0e25))) (q (q (w 0x1502257c413095d 0x24c1a7471784fa 0x63c02581be8e37 0xc5414983168e57) (w 0x2ce00680b2862b 0xf7218bc2c706d1 0xdf429d4743857e 0x1034245841c8e8b)) (q (w 0x1d1e16983028917 0x16661d6859909ed 0x154a3a4c2bb07b9 0xd6c289474b84ea) (w 0xd3415a868a8e9b 0x1d4600f81ba8e9f 0x1c623a9c1f10445 0x1d34048873100a2)))) (q (q (q (w 0x145238cc74b04f2 0x145613b871906b6 0x1c66096808b0d3d 0x14408845438a86) (w 0x150c2a9808b025a 0x150413b82750a2a 0x23c113408b84f2 0x70228ac16904eb)) (q (w 0x36c2d945438ea2 0x45e08b86c48e9b 0x1b161bb83710b55 0xd4405c82b70021) (w 0xba617480f48ea3 0x1d560e781d10281 0xd823abc0770175 0x1a5a3acc33f00ee))) (q (q (w 0xe7c26d4697873e 0x1a8e1d086a289b7 0x16b2246c39d0919 0x13921cfc279073e) (w 0xb4c15844e5873a 0xf9e21883e68b5b 0x502218c0230b65 0x17923adc23d0472)) (q (w 0x1ab41ee475d8046 0x9c18143dd8792 0x144067810e8d5b 0x18be028862e8ebf) (w 0x172418d82c50c2d 0x1d2c04580c50ce6 0x1d2c21881be8117 0x151c13c854100a2)))))))) (q (q (q (q (q (q (q (w 0x9dc2a3443184ee 0xfa417383fa84ef 0xd3c2fc858685cf 0x185e16383e48b93) (w 0x15c048828d0221 0x19ce3a5843104ee 0x1cc613b87310e95 0xc5418781230115)) (q (w 0x19cc2b381cd0a1a 0x15bc02880230386 0x1cc4067853101ba 0x9e42a0843104ee) (w 0x22e0c885f480a3 0x89213bc2690bcd 0x5541da4279811e 0x7ac35e84318916))) (q (q (w 0xd6c1c384248ce7 0x1b2c0b486bc884b 0x1cc60f281408d97 0x95a3a5c4150af1) (w 0x138c37e4761804a 0x1d9614685f48ec7 0xd3c1a982b30c61 0xb9c0d183e88567)) (q (w 0x1ab600f86ac8c63 0x89411381550e61 0x13ae27586da8ecf 0x12be1b384af0859) (w 0x13e422584ab09d2 0x1c1a3b4c1130db7 0x77c10b476b8396 0x8c013862a842f)))) (q (q (q (w 0x1dbe01083748edb 0x158e2b1814b0a95 0x15223b8c0bf0a55 0x1dc23b9c05104f6) (w 0xd6c32c47718196 0x13f23bac1130a2e 0x1d023bbc1230242 0x32c291474180a2)) (q (w 0x3042934779818a 0x44604881108ef7 0xdc239fc73f0865 0xace19286370566) (w 0xad615a82bf0af5 0x15ec1e182d50e9d 0xad414c86df0912 0xc941b886370c56))) (q (q (w 0xafe0288482856b 0xe321e1c33d0835 0x120e07980ef006a 0x15ca36fc27f0a81) (w 0x6c42d785510296 0x94c10e81ba8b5f 0x9ac0c585a8843b 0x32c01e81008b53)) (q (w 0xe141c184948e9f 0x122c0ca82088efb 0x19e2104c67503d6 0x140a7435986b2) (w 0x150a0a7c1ad035e 0x16ec0ab83dd02e6 0x16ee0c985dc835b 0x17763108193037d))))) (q (q (q (q (w 0xa3a2eac04b0ba9 0x13341f1467984ba 0x1dfe02a81be87c7 0x1d923c0c0cf0c81) (w 0x4841f34765850e 0x1e0e23083be87cf 0xf8621783e106d1 0x10be2eb84a9095d)) (q (w 0x123a257c0890869 0xcc40358003055a 0xe941d3842d05c2 0x394071810101fe) (w 0x114422384b709d2 0xe1c12684850902 0xe6c0288263017e 0x32c1be847680d7))) (q (q (w 0x17a2071c39b00a2 0x1822072c05106fe 0xab604380890466 0xb8611981450429) (w 0xcc60d980fd0435 0x10f41cdc0c70869 0xcc41308149028a 0x11bc341824b03ae)) (q (w 0x144219844908f6 0x75e04384ae8293 0x1146028817f0991 0x17441be80cb085d) (w 0x1a5a217c0510196 0x68c1f54481858e 0x55c2a14485833a 0x50c03f8226891f)))) (q (q (q (w 0x1d3a257c1b30206 0x1326028837d0ca2 0xea20f1c47103c5 0x63c359447189c2) (w 0x1c603881e289c3 0xfaa0f1c37d0859 0x80c28643f587ea 0x10b606086528407)) (q (w 0x15822e8c03f0b19 0xe941d4837d061e 0x174e0a585d28ca7 0x1422216c37f0859) (w 0x3042b746b386fa 0x1164384474f8a62 0x1e160ea82be8e13 0xda23c3c1550ea5))) (q (q (w 0x19f42f484a905ba 0xc2423b478986f6 0x1e360b682268f17 0x9e2120c2410d85) (w 0xafa11dc23b03ce 0x113c06642bf83be 0x952039c0730876 0x1e3405c40cd83d2)) (q (w 0x113e0ce81408877 0x123408c87090959 0x5cc0b483c8895b 0x46408f84fe8d87) (w 0x116408085408e13 0x1e3e08f85048f1b 0x1e462ae817f0aed 0x1aae04786ab04f1)))))) (q (q (q (q (q (w 0x1e4e09e813f03a5 0x1c26384870b0a01 0x1c2e2aa80470a6d 0x151a1e5c17f0795) (w 0x13223b9c7150ee6 0x47c07144c9823e 0x47408c851081c7 0x144c09085228f2b)) (q (w 0xd6c28c47958f2a 0xc3c1ad84fc8f2f 0x1e5e1d283a70f2e 0x1ddc288812509fd) (w 0x1e661c385308eef 0x5023cdc37d0f2d 0x16041d2479d839e 0x47c09285128f3f))) (q (q (w 0x140408e84fc8f43 0x48429845018f42 0xd0c03d47a38a42 0xa3a3d2c0ef01ea) (w 0x1ea609a87a7839e 0x11c20a7c17b029d 0x11c636f80410406 0x8223d5c37d0add)) (q (w 0x9ac0c642098766 0xdd420481a0831b 0x88439341a186e6 0xecc1ee86930b6a) (w 0x114c3cf45b5864a 0xdb405e837701fe 0x1fc16c81a106db 0xc942da868f0e4a)))) (q (q (q (w 0x6a404a811d0dbe 0xdb61b6837488a7 0x11c409a833b0729 0x11c42c3806306aa) (w 0xd5419e86630582 0x15ec16780210036 0x103c03f83c506da 0x1b7c11282230822)) (q (w 0x11c26c42c1864a 0xe2422c810301fe 0xf343cf82a10976 0xacc15a83770442) (w 0x1b7c1b680250cc6 0x192c34642b5864a 0x89c3248353078a 0xc9416082b500fe))) (q (q (w 0xa5419e868a856b 0xed4267868d0583 0x4742298325056a 0xb041024375812a) (w 0x103c10f87248583 0x198a160c3250582 0xdb2229c2050682 0x1a3403f8323004a)) (q (w 0xb062da82c08647 0xa84012869b06c1 0x87c1598353069e 0x114c205840f076a) (w 0x2541ba83250582 0xecc3b682e68583 0xb641b643758276 0xc941ba872500fe))))) (q (q (q (q (w 0xed4191872486db 0x8f4192836d056a 0x47404a86df0582 0x1fc3c5862c856b) (w 0xb0605e815b044e 0x18b2102c3370409 0x814207821f0c66 0x18ac2da83770582)) (q (w 0x81619282d30b36 0xb061da85f10d19 0x81619282050e1e 0x18b4191c5f707d5) (w 0xb04169862b0eda 0xc94102813b0e1e 0x47436f81a9056a 0x1acc30a8652840b))) (q (q (w 0xa215ac7970f36 0x1c1414742c185ca 0xdb613887a8866f 0xdd611383c506a5) (w 0xf3a1e2c0cb0ab9 0x16da1e7c4090696 0xac03480610bee 0x16d63d583a488a7)) (q (w 0xc84207833d0d31 0xc1417183130532 0xc4e151804d09c6 0xf3c1e687430d31) (w 0xc4e15183130442 0x102419ec6dd06a1 0x16d21e7c66f0546 0x1b7c2c985b586b6)))) (q (q (q (w 0x155a102c205023a 0x32c28245b786fa 0x40c07f803d0a12 0x17e41a584908be3) (w 0x124616b86e1060e 0x10c609e84310d29 0x11dc03084910405 0x37c00b801d0b56)) (q (w 0x5b4143826d017a 0x1b2c2f38643027a 0x89403f82090d1e 0x7ac0c6875b0d7a) (w 0x9dc2d48140831b 0x8f4339447783d6 0x63423bc27708ee 0x1b7c0d4820503d6))) (q (q (w 0x35c1b7418d823a 0x15741cf856e840b 0xdbe1d286b3007a 0xcf21cfc6570af1) (w 0x11d42b3433d8546 0x16a602683048923 0x124230ac2d70da1 0x1b6435c44918dbe)) (q (w 0x1b3436e859d0e92 0xb4c222459d8546 0xd2c1b885b4888b 0xdc05e84b7060a) (w 0x12e427c830906ee 0x12442ca86590b1a 0x1b7c08e807f06b6 0x10d418685da8b6b))))))) (q (q (q (q (q (q (w 0xea416f85670706 0x2040418593074a 0xd6c040c11d0922 0x193419340838dbe) (w 0xa8c1a883330b0e 0x63404a80830cde 0x1b7c04042df8b6a 0xee419e80828103)) (q (w 0x20e2da818d05be 0x16d40c681a902d5 0x4f43c340838106 0x9de0f2827685bf) (w 0x1942199c18b04ad 0x2f406f80ff0b56 0x1fc0a0836d0d6e 0x9ac2f3438384ee))) (q (q (w 0x9dc1ee82210282 0x11c436f83830772 0x87c2f3438380fe 0x50210fc3830506) (w 0x1ba41ba43838d6e 0x37c01283ed0caa 0x89c0f281950706 0x19143b34375844a)) (q (w 0x1e340d980bd02f2 0x80c1d484bb08de 0x89c0a186df0082 0x37c1e883f688e3) (w 0x62c0168645034e 0x11c40a0826b039e 0xb611281e506ea 0xb40d3c22b073d)))) (q (q (q (w 0x63404186df043e 0xe0a016c095023a 0x9dc16b84e3003a 0x634016859d0772) (w 0x2f425c402d8106 0x56c11340958666 0x9ac03f809482b7 0x69c347873102b6)) (q (w 0x47436f81a9005a 0x16aa016c083031a 0x4d414740958bbe 0xd2c0e886c504da) (w 0xdc01e83050a1a 0x12e42c68309017a 0x8f403f85950cb2 0x143400d8064831b))) (q (q (w 0xc2401b803d0606 0x95c1368094834f 0x18b40d381b302f2 0x10cc184837708de) (w 0x5b40b485950cb2 0x2040c682270286 0x47436f802d047a 0xa8c1a8402d8106)) (q (w 0xb61ad802c8103 0x109a041c0470795 0x18642ab40958896 0xb60168540831b) (w 0x69e18983cf0449 0x148210fc15504e9 0x4cc19b4275805a 0xcce11d81408627))))) (q (q (q (q (w 0x13242b780d70565 0xcde286808f0aba 0x1574035c06b0a61 0xf2e047822503aa) (w 0x9d219bc275066e 0x75403543cf8666 0xcdc1e7836d04f2 0xa3a035c55d04ea)) (q (w 0x1a8419981a50346 0x47c28643378766 0xf461b68332879f 0x75429481430105) (w 0x23c13c81a7044e 0x5040e7828f04ba 0xf4429785270476 0x45408c8337079e))) (q (q (w 0x1ae13a86df00d6 0x1aa041c273051d 0x9e2035c275043e 0x19341b741a783fa) (w 0x12c422383090406 0x195422584f90b2a 0x1e4c0ce87530c62 0x12e20e9c1a903a6)) (q (w 0x17405e80b100fe 0x50202ec0f901e6 0x19641bb805d00ee 0xb7c14781d306da) (w 0x148416f87050266 0x17636f802d00d6 0x11fc22e814f08b5 0x10840b3823708fa)))) (q (q (q (w 0x11bc2ae839f0e96 0x7d422584dd0866 0x1c1414781c5029f 0xb41dd85210266) (w 0x1ac16f820d0dbe 0xb7c286836d0282 0x17602e811f00d6 0x53a0b3c7090795)) (q (w 0x1b7c1dd802d041a 0x73c0e282df0282 0x1740b38137051e 0x53e035802d0a42) (w 0x16aa0e9c1190a61 0x9cc0cf865905b2 0x53c0e986df034e 0x17602e802d0a42))) (q (q (w 0x7140a7c7910e7d 0xee41ee8143051e 0xb7c382813305be 0x1b7c016806b0a42) (w 0x23c39e41d380ba 0x71414781a7834e 0xee41ee8143029e 0x74c0b3813705be)) (q (w 0xb4035852100ba 0x23c3a8405d8dbe 0x47c01e84ae80d7 0x2d403b81f0829f) (w 0x2da0e9c08f04f2 0xa840f8801103fe 0x87e047827906a2 0xd3c05a833900f9)))))) (q (q (q (q (q (w 0x1aaa03ec08f04f2 0x1ac15081330022 0x89c1a8832102aa 0xd54290808f069e) (w 0xf440478240846f 0x4dc03e813706aa 0xd54016823704ea 0x87c290423780ba)) (q (w 0x74a10fc2df06aa 0x4dc03e813706aa 0xd5411b821f0a42 0x5aa02ec02d00ba) (w 0x23c0ad407d811e 0x12c4169836e82b7 0x162c2ca844b0406 0x74e0d4815a82d7))) (q (q (w 0xddc316837306dd 0x196418482030962 0x162c0b585950896 0x10ea0b5c6df079e) (w 0x5ac1aa81d3011e 0x59c02e82750266 0x79c0a0416b84ea 0x114a11bc68f043f)) (q (w 0x8dc00581d10bfe 0x9060d4836d026e 0x4f409d81d10105 0x6a4120815b0107) (w 0x5ac13a813700ba 0x7c60f8868e8483 0xb9c00c802301dd 0xb9a139c26f00ee)))) (q (q (q (w 0x7c400581d10bfe 0xedc09b836d04e6 0x1c2c26c825084e7 0x11240d786e1008e) (w 0x5e400f85f708de 0x71431886a10866 0x75409f81fd051e 0x9cc041868f03e2)) (q (w 0x9d409b8241076e 0x5ac02e86df0352 0x14343c8814e82d7 0x13e4219844708de) (w 0x7c60d48236829f 0x9742ae84510aed 0x744218828f03aa 0x4cc0a7836d03e2))) (q (q (w 0x9d40b5805d0dbe 0x53c0b38274829f 0x4dc04181d282cf 0x1740a7827502ce) (w 0x15dc3a584688107 0x6a403e414f8af2 0x1504041827500ba 0x17411f852080bb)) (q (w 0x199c295402d805a 0x1e6432c405d8cda 0x20e0f585e680fb 0x59e0f5820908ed) (w 0x62c0b5c0d50c89 0x5540b983c883a7 0x5040ce816a82ab 0x55413b826d051e))))) (q (q (q (q (w 0x4cc14786b50772 0xdd20aac23f04da 0xe0c05e84b900fe 0x9d411f816704ee) (w 0x1020b5c6df005a 0x73c03341f1867a 0x17a40f88309026e 0x7406f81010b56)) (q (w 0x191411080bd002e 0x504135818b0bce 0xee427c83dd088e 0x59c0aa816b04ee) (w 0x55636f802d04ea 0x4ec0b3c08f0ecd 0x9d411f802d02aa 0x9b4099828e82ab))) (q (q (w 0x55411f815a82d7 0x5aa0aac1a904ea 0x554016823f0a2a 0xce405b415b84ea) (w 0x89c1a7816d0d56 0x56c03e808f06aa 0x1b7c13a823f02aa 0x55613686b4816f)) (q (w 0xa3a0adc1cf0e61 0x7940a0815b04d6 0x9ac3d3415b8d1e 0x7c61e780b683cb) (w 0x4540f881e502cd 0xb413a823f016e 0xb408a815a82cf 0x5ac298415b8352)))) (q (q (q (w 0x7c40b3815b03a2 0x9d411f80b70232 0x432016c541005a 0x4ac04880b7819e) (w 0x1442ae40cf805a 0x1ddc2c0807c82b7 0x1c8a03ec15b019e 0x1242c140cf8092)) (q (w 0x126024811082cf 0x122088c7a30cb1 0x1c6403e802d025e 0x3741594049805a) (w 0x796048869e80fb 0x18403382bd0025 0x149c20a84248027 0x12d402885170abe))) (q (q (w 0x7242ea41f180a2 0x7f6028824c8393 0x92a104c051049d 0x144140423780a2) (w 0x92e1ce82f68483 0x45a094c1290f01 0xe641ac411784fa 0x93e13d85d2849b)) (q (w 0x16ba128c0510d05 0xe5c216427380a2 0x9de1d0847484eb 0xcc213ec05109d9) (w 0xe5c217428184fe 0xbde09685c085bf 0x85a198c12b0ced 0x9ec170421780a2))))))))) (q (q (q (q (q (q (q (q (w 0xc5e1ce831685c3 0x9da13ac11904e9 0x53c2ba427784fe 0x16cc00f872c829f) (w 0xcdc084874c866f 0x1242798049005a 0x196a016c02d0122 0x9b437c404981b2)) (q (w 0x6960d282e68213 0xa7208dc11b0a81 0x1bcc1df82ab0932 0xeb42cc85d10072) (w 0x15dc2ba850d0aba 0x163427a84c10af2 0x50c3c143378972 0x76c36082230656))) (q (q (w 0xfc41f983ad03aa 0x53c2ae84eb0856 0x15d42bc874b0aee 0x13d427484d50982) (w 0x9740ad844b0cfa 0xda4373855483b7 0x149c0c680c1091a 0x24408d432b8aae)) (q (w 0x8942b7852100fe 0x79c100823b0a1a 0x15741da85d9039a 0x1c840b7859c8237) (w 0x2fc0fe423b8d9a 0x32c335433d84c6 0x16042b780510406 0x13421acc5410aba)))) (q (q (q (w 0xb42a3436f86aa 0xdd60c78764805b 0x94a1c1c631051d 0x502129c223036a) (w 0x8f4141821d030a 0x94a10ec2390512 0xa3c0e381cb0e62 0x150c0a881408473)) (q (w 0x8e4142826904d6 0xb410e802d06ea 0x4743d084fc843b 0x19f426a814e8473) (w 0x18c2129c15b047b 0xedc0ea82530326 0xb9c0ad833684a7 0x150411c8143036a))) (q (q (w 0x89413c822300fe 0x8741db81e504a6 0xb40e681c7051a 0x13e4223811a836b) (w 0xb410e855d00a2 0x71c10f411b836a 0x1b84101421f8396 0x16042ca42398612)) (q (w 0xdd62ae805104a7 0xc8e16b83230dc1 0x6dc11c850106e9 0x79410f82790446) (w 0xa340e681b50236 0x8f208dc21d005a 0x15741db85dd00a2 0x874016811b03aa))))) (q (q (q (q (w 0x87408a8336836b 0x15042ee855d00a2 0x46c147802d0122 0x89403f83b7043a) (w 0x6de0da82230286 0x15040ad84df0971 0x1fc0db8135025e 0x45410e81b5044a)) (q (w 0x15720dac11b051e 0x9c0df41b7843a 0x80c02a8303043f 0x4cc2c0423d8612) (w 0x17a41aa86490b56 0x6dc02881150b2a 0x8f414785430442 0x6de016811b036a))) (q (q (w 0x6dc13c823d06e9 0xa3c08a802d043a 0x7240a041b78236 0xcac2ad422183ce) (w 0x129c22580510a82 0x10441a5879f0962 0x64c3b683b50b56 0x884112804b037e)) (q (w 0x4bc09b854302a2 0x4540da81b7026a 0x874016811b051e 0x6d60a887048237) (w 0x46c14285dd03b5 0x6de1db802d043a 0x1a920edc21d02b5 0x8863b681bf0bca)))) (q (q (q (w 0x1ac28d84ef0a25 0x76c2ca835506b6 0x54411e828703ca 0xa140db82210a86) (w 0x89a035c02d0236 0x1c24280808f036a 0xa1c01681e500d6 0x69c009406b8236)) (q (w 0xa1c02581bf0032 0x69e142854302a2 0x6fc00c83330025 0x5440d381c90096) (w 0xa14143806b0a86 0x4e10e802d0236 0xbbc1b9808f06b1 0x3bc1f5870907f6))) (q (q (w 0x16ec00a801d0042 0x87431d86a90326 0x7340e3828d00fe 0x79c1dc81ff050a) (w 0x88c24787330bb2 0x4c0168157035a 0x8f428082528027 0xb4317875b0392)) (q (w 0x4c11f828b0512 0x68c2fb401383b6 0x1540df83eb0606 0x3ba016c19305ae) (w 0x34031406b8262 0x23e1bf852c801b 0x118208dc4890719 0x105c1d1867105ba)))))) (q (q (q (q (q (w 0x25425884a90832 0xdf4225867d0b1e 0x14a419e8554812b 0x164410b41518a72) (w 0x68e06e868082af 0x25a0d3c73b0af5 0x117c2a4407580ea 0x1bf204bc5510a4a)) (q (w 0xb9416d41ad831e 0x14e4272853e836b 0x32c1b341b78a76 0x12042a041c98226) (w 0x1e1436d41db8ade 0x1c720f2c11300a2 0x19f418d84c30dc6 0xa4c14a838c83cf))) (q (q (w 0x1440f3865e843b 0x2da0f3c113048e 0x6ca05bc127011a 0x49e089814b08d6) (w 0x17b41d982ef0235 0x98c06281e48237 0x148403f868683cb 0x79c273834f0492)) (q (w 0x139418b85530636 0x14433e84a9058e 0x44c00985770226 0x76e0ed857683cf) (w 0x19f4254856703ce 0x15bc1bb811300a2 0x4ac31283ea83cf 0x1a2c18d8365058a)))) (q (q (q (w 0x44c028867d0952 0x7241c682ef0a82 0xddc345831b066a 0x19f4254821d0722) (w 0x44c02881e70236 0x12a40ed41c98ade 0x159c08980510cfa 0x87419d8361016e)) (q (w 0x2de1bb81c90722 0x23439285fd0219 0x19f4254856f0226 0xab4082410d8226) (w 0x97c13082f5012a 0x154c06582df0d2e 0x172c2b385410aea 0xe8c223867d0952))) (q (q (w 0x44c02884f9096e 0x4c099810d0ade 0x44c1aa805106c2 0xe4410e80b70236) (w 0x2560e4833b06ee 0x139425b867b0a3d 0x1d5a05bc11309f2 0x1a42086c1ed0b72)) (q (w 0x49a08dc67503d6 0x52c28141c9808e 0xc3c27841db8a16 0x7ae089846a83cf) (w 0xd9418b803b00e5 0x12c424d84a705f2 0x44c163830f074e 0x1ce08981e68077))))) (q (q (q (q (w 0x186a068c0d10b7d 0x15da0f3c26d0256 0x88608982fd058e 0x886110846d035d) (w 0x1574111c26d09c1 0x7440208220844b 0x91414d816b038a 0x95c0bc871b069a)) (q (w 0x89e239854704da 0xd4c020829b0441 0x5ac04f81c503a2 0xd84099824501de) (w 0x10242b382270676 0x9b412b817904aa 0x2da110c4730a8e 0x5aa05bc1150266))) (q (q (w 0x643d282450d86 0x35412a81e904ae 0xc6c2b380b704da 0xddc11084890d1a) (w 0x11cc06a82570032 0x504136808303ce 0x9540f482570316 0x8942ae826d01aa)) (q (w 0x15bc1c88095043a 0x1ce08f80728107 0x152a05bc24502d5 0x15420c5c5630502) (w 0x13940238573024e 0x9540bc81d50316 0x173c1b380bd04ae 0x13d427b84a90886)))) (q (q (q (w 0x1c4c0db85470cfa 0x9b40f382230236 0xe4404a83770aba 0xed4244868d0636) (w 0x20e2b781130106 0x1a2a04ac0950ab9 0x20a08dc3350676 0x20e1c8809502aa)) (q (w 0x2562ba814b0aa5 0x15d42a981c90a81 0x62e089853282ab 0x40a07fc11301fd) (w 0x44c1d441038226 0x72608983a4836f 0x412080c1130201 0x44c1b441058226))) (q (q (w 0x89608983668443 0xe9a113c11306c9 0x44c1d1423d8226 0x926089836a847f) (w 0xbea129c11305f1 0x44c17e425f8226 0x9e6089858c84c3 0x195a140c1130cb1)) (q (w 0x44c34242878226 0xa4e089844a8517 0x10ca156c1130b1d 0x44c27a42db8226) (w 0xb7e089867c85bb 0x13da17cc11309f1 0x44c12842fb8226 0xbf608984b884a3))))))) (q (q (q (q (q (q (w 0x1652195c1130965 0x44c2cc43338226 0xcee08986c0866f 0x45a1acc1130bd1) (w 0x44c1f041178226 0x526089814886c3 0x1cfa072c11301c9 0x44c12743658226)) (q (w 0xd9e0898788849f 0x1e5a13ec11304f9 0x44c3cf43698226 0xafe08982be86d7) (w 0x17c202ec11300b9 0x44c2a243758226 0xad608982b486ff 0x4421c8c1130cfd))) (q (q (w 0x44c00941118226 0x44e25582f88027 0xe5e29682630ab1 0xe6607f86670ef5) (w 0x3c21cec1bd0a8d 0xdec11e439f8056 0x12dc11f43a18616 0x3c42be80ba8747)) (q (w 0xe9e22c82da874b 0x2ac03443a9820a 0x64426943c981e2 0x7fc053807a8797) (w 0x6407b80f5067e 0x1ee06a825704aa 0x1afa053c17f04a1 0x77c10d40f783f6)))) (q (q (q (w 0x94c22a86a283f7 0xf3e01e8100867f 0x9cc2ac824f0a91 0x1741cc855684e7) (w 0x7961c081e480bb 0x45a1ccc40505bd 0xdf40e441178182 0x1ce163807287a3)) (q (w 0x17d21eec26d04ad 0x6160c2826b038e 0x6ea135c4cd05f5 0xdf41ac415d82ba) (w 0xfc63c881b287c3 0xc1a19fc03f067d 0x99c21e43f7804e 0xb1c19f426584ca))) (q (q (w 0x14342bb85670406 0x9ae13583e484cf 0xb6a19fc3c50add 0x77c12843c58d12) (w 0x2ce09880b284a3 0x9821ecc3d90585 0x4dc03443e5808e 0xb4616883ea880b)) (q (w 0xea607d87170751 0x104602b82a30359 0x18f410680510aae 0x15c06e82b0882f) (w 0x109601187628833 0x109e02b820d0b86 0x129c112831b0b91 0x41c184823d0962))))) (q (q (q (q (w 0x6340978417017a 0x45431a812b0832 0x41e0288427025a 0xeb41e0820f03e1) (w 0x1c74028855b0abe 0xa8c1da8559097e 0x10640c6823d0962 0x45431a83090256)) (q (w 0x83414d8427025a 0x64c02885410c7a 0x41c37e84570696 0x18f402b820d0546) (w 0x83420841078a82 0x41c2a0863d0a82 0xa3401285c2820f 0x15040838057043e))) (q (q (w 0x4c2a986270ace 0x7343ae85c280af 0x4c3894107825e 0x15e02b80fb03e3) (w 0x83618382e30609 0xa3a107c12f0dd9 0x4de09b81d1048a 0x46a13fc27f06e9)) (q (w 0x9ec093411b852a 0x55636f8154824f 0x113a01dc0730075 0xbb4181407380ee) (w 0xffc30b428d8afe 0x8436342ed8492 0x5c07c4303803a 0x8d415640e181c2)))) (q (q (q (w 0x1c040b98706855b 0x1584065855486eb 0x6240ae43ff8a72 0x62616185a482bb) (w 0x1584283811f09dd 0x7dc03844118a72 0x171a038c21b0432 0x11c2b341f78026)) (q (w 0x38407944178a82 0x194098866481c3 0xc343be406580ce 0x1caa0dbc1c9036e) (w 0x44c18b41c9839a 0x94e16382528227 0x149a20cc01d04ad 0x1dc42ab80c10ef2))) (q (q (w 0x109e31580828183 0x10b6190835d069d 0x60a217c6470aa1 0x9a4066418388ce) (w 0x10c61348702819b 0xcca219c2d70df5 0x150221dc30f024a 0x6b2225c50d007a)) (q (w 0xdc13c41ad80aa 0x6960d283e8889f 0xfa637286a7081d 0x1712228c2c509c5) (w 0x83414c4453817a 0x1a64190820d8546 0x4c13d855288ab 0x6443b244578a8e)))))) (q (q (q (q (q (w 0x56c22b80130e2a 0x1176095875e88b7 0x10f4306822d00e9 0x10d413283e707e6) (w 0xdc00380bd0186 0x15dc1258253062e 0x4ac2d5845b00ae 0x12ec226836303e2)) (q (w 0xf4425884a70936 0x4c0ad8715022a 0x1c54097850c80eb 0x8b60f8801302b6) (w 0x8b418780750aa5 0x1d61ad801300ae 0xee27f803b0a5d 0x90430682310131))) (q (q (w 0x1c05e80c30002 0x92c1298317006e 0x6a42bb80fb00ae 0x144097803b0012) (w 0x129c24d84bb089a 0x15c187823d0962 0xd8c0f8812b0b56 0xd6c0098715022a)) (q (w 0x14401d822d00ea 0x45422d845700ae 0x1c5409585ab025e 0xd8c0f8801302b6) (w 0x56c38a812d0a42 0xe6a004c1f10026 0x14408180ff0072 0x694318808a8073)))) (q (q (q (w 0x4bc087403b8322 0x4bc3204075809e 0x26606d85c48117 0x412061c1310791) (w 0xcd420740ff8196 0xdec2ed415b8682 0x5fc0a441a586f2 0x8b606787768293)) (q (w 0x3fa118c1a90e6d 0x122c2bc4241808e 0x94e20685788497 0x402132c0dd0bc1) (w 0x42023c047074e 0x4f609e8757057a 0x81616a83890409 0x9440ef81ab0789))) (q (q (w 0xc942bc427b84f6 0x7a60f48578857b 0x15e2187c40b0af1 0xecc2bc4317881e) (w 0xde61fe841a864b 0x15e21bdc3fd0771 0xff40f7439b8812 0xc9e1fe832683df)) (q (w 0x7ca190c3210af1 0x18ac2bc41f387fa 0xede1fe83b68767 0x13ea1dcc68d0af1) (w 0x12242bc43c587fa 0xf461fe86b88793 0x15e21f3c57b0af1 0x8042bc44098e52))))) (q (q (q (q (w 0x102e1fe86b08403 0x143a206c3fd0c09 0x133c2bc440f87fa 0x11361fe874a8837) (w 0x15e222bc71d0af1 0x1da42bc445b8eda 0x1186324857888bf 0x15e2159c2b30af1)) (q (w 0xff411d44698de2 0x6860d085788477 0x15e20a7c3fd029d 0x167c2bc40838106) (w 0x69e0d3857888d7 0x15a20f2c1e50af1 0xff407b446d87fa 0x11c61fe86be81ef))) (q (q (w 0x15e21e1c3fd0785 0x109c2bc407d80fa 0x336066857887fb 0x15e2213c4310af1) (w 0x11542bc43e987d2 0x10b621685788863 0xfc20adc15b0af1 0xb1c17644558082)) (q (w 0x11ce39785e085db 0x2600483810225 0x822089c0db08e5 0x3141c0826306c2) (w 0xbec1d683e2818b 0x156c19b85588413 0xd8601b860284c7 0xe42053c1df014d)))) (q (q (q (w 0x1cec1e343818242 0xf8e13d83a88723 0xda2239c1190a55 0x874008447586ee) (w 0x50403b875701e2 0xa3a23bc019030e 0x16a207bc01301ee 0xc44180447d8622)) (q (w 0xf413c4301809a 0x6c01280f088ff 0xe7e098839e8903 0x1226190834b08f9) (w 0x3fe2a080ff0ab9 0x3fc13c811f0a11 0x96417c84470a82 0xfac1cd85f7033e))) (q (q (w 0x188400e801f05fe 0xdc179805705ae 0x9661a5848900fe 0xd2c12c82d7060d) (w 0x155c01c85da84b3 0x1acc223837d070a 0xd6417c8333065e 0xcbe00980928073)) (q (w 0xc12244c13301e1 0x15c2fc8305889e 0xf82227c3c505e6 0x14ec16b82ff0612) (w 0xbfe1798057089e 0xc1c00e80150911 0xcbc17f870905ae 0xf1419a833900fe)))))))) (q (q (q (q (q (q (q (w 0x18541a3834b04b2 0x4ec2fb42598696 0xedc1f5866102b2 0x1114219801f0606) (w 0xaf4326861f05a6 0x5661a5801304b2 0x1434225811f0205 0x142c08f847e84b3)) (q (w 0x111c12c854085a7 0x1bec2a382ff85f2 0x1fc17980570602 0xc0e16a831f0696) (w 0x1bf20e1c3f70385 0x1cdc0af432f87ee 0x10cc0e6877e8867 0x17e40268307004e))) (q (q (w 0x5641bd8013093a 0xc0c1a3834b078a 0x70e02a81c282b3 0x17613f839f00b9) (w 0x3c42408015060d 0x89413d818c81e3 0x3c40608473020a 0x15c02e81150aa6)) (q (w 0x741c9405d85e6 0x111c255805d0183 0x24c0e1854705f2 0xc6c03f82f300ae) (w 0xf1419a83390a82 0x56418183470696 0x354078405d8026 0x11cc26d853081e3)))) (q (q (q (w 0xbe4255811501e2 0x102a078c2f300ae 0x15c17e80bd004e 0x9e401b830705e6) (w 0x17407882f300ae 0x1fc1e28339066a 0xd2c1a380130636 0x1c202ec5410606)) (q (w 0x193c01e804303b6 0xbcc02b81ad0a8e 0xbf413c847b048e 0xf6179805705b6) (w 0x1b34038c39b04b5 0xc1c21880270576 0x1c439b40f18da6 0x3040788055003e))) (q (q (w 0xd1c03f847d007a 0xd2c02e83210a82 0x3431c403d8026 0x134180802b0262) (w 0x15c182400d8622 0x151a026c07f05e6 0x111c01b827f065e 0xbcc02b82f904f2)) (q (w 0x834153803880e3 0x1c4179805700aa 0xe619083090622 0xe42a383a704fd) (w 0x15c01e804d0622 0x1504181807f05e6 0x4c1a5805d0642 0xbe422382588073))))) (q (q (q (q (w 0x1dfc03b85d8807b 0x15437d83f70902 0xf601e8546809b 0x15c1888709009a) (w 0xc842a0807f05e6 0x454049834b00ba 0xd2c24e80130072 0x34165838e8073)) (q (w 0xb2c1c6400d8602 0x13437d803c809b 0xbcc02b8039001a 0xc842a0830300fe) (w 0x4c049834b00ba 0xe61a5856c801b 0x148201ec0910019 0xed41298413090e))) (q (q (w 0x89a026c2dd0b0a 0x86c300814b011e 0xbe4255804d03aa 0x151c2a982dd0886) (w 0x13617980570dfa 0x1b5418485ab06b1 0x9c087812b009a 0xbcc02b8053004a)) (q (w 0xb1401e831b00fe 0xb541a3834b078a 0x17e424e403d801a 0x14c012810f025e) (w 0xb5c1a5800d007a 0x342f1800d011a 0xf408a8038807b 0x4f4356400d801a)))) (q (q (q (w 0x179c12b840d03de 0x9b406a80930266 0x15c03f82fe8073 0x14c21b403d85e6) (w 0x154a01ec03d009b 0x50c131823703be 0x11dc12e81cb0a86 0x1c442de829b01ea)) (q (w 0x64013818707ee 0x1bf438f813302f2 0x117402a80390126 0xb6c224803d0a8e) (w 0x3434c82f300ae 0x1840b68312807b 0x6409981cd0a86 0x115a02ec1870b7a))) (q (q (w 0x64c1da805d007a 0x4c34c81ad0dfa 0x168a01ec055001a 0xf202ec34906ba) (w 0x1bf4013857f040a 0x4c02a805d0d32 0xd7c1a6403d801a 0x1baa038c205053e)) (q (w 0xfa4077408f801a 0x24609980130912 0x30614984e90855 0x15ac2ac80e30a15) (w 0x77c3c740e38a7a 0x9fc2a9814b0436 0x110c17c844705a6 0x52c0fd40f185ba)))))) (q (q (q (q (q (w 0x3c429e85350a6e 0xf8a078c2dd0886 0x153c2b585590196 0x77c2ae41058a7a) (w 0x4142a9814b0436 0x41600982dd0886 0xac12b807300d5 0x35409b840d051e)) (q (w 0x1fc082826d0072 0xbcc02b85470266 0x340388699007a 0x3d201cc0130126) (w 0x6418783b90682 0x35435a8257076a 0x43418b407384da 0xd0c04d8077083a))) (q (q (w 0xc8a082c0f501de 0x4360178019002a 0xc4c18c80a10d91 0xc8c09d848507ea) (w 0x4cc00e862d0046 0x26c0bb81408263 0x9bc0cf8283050a 0x43409881050122)) (q (w 0xf6c0398457076a 0xf434c815f0266 0x1ce0068013011e 0x9bc20e80790121) (w 0x23e00986e5062e 0x4c049803900e5 0xf7401c845680e7 0xb5c1da8027004a)))) (q (q (q (w 0x4c006869900e6 0x173407883e88073 0x3bc24483a504da 0x15c2a381330026) (w 0xc4165807105e6 0x15c00e805c80af 0x16241ae82cb0602 0xd2404f80a50146)) (q (w 0x1fc006803d0072 0xc5a01cc0130126 0x20c07086e50c0e 0x19a4070403d8026) (w 0x18c03082eb03a2 0x35c00e803106da 0x9c41fc405781aa 0x8fa02ec0e105e2))) (q (q (w 0x12dc1f6805d06ee 0xc540fb83b705f2 0xdec36e40718406 0x1ce01182ef05a2) (w 0x10415f83a90a6d 0x151c0a9863a821b 0x9bc1388141021a 0x1cc070805d04ba)) (q (w 0x4c01e855300e2 0x7405e803106aa 0x35401180d7004a 0xd740998057062a) (w 0xe8c17c403d8b12 0xddc1aa820303ee 0x4cc077826d0912 0x101202bc5890062))))) (q (q (q (q (w 0x9c40a0805703a2 0xf407783a504de 0x29405185890062 0x1fc1a48347013e) (w 0xe400980930266 0xffc24f825e807b 0x7dc020810d05f2 0x15c2a1854680af)) (q (w 0x154c02bc34d0536 0x2c0b681710406 0x16f40a083270176 0x9bc13682710106) (w 0x17cc077848904ba 0x4cc00982970062 0x54078839c80bb 0xcd41e684890032))) (q (q (w 0x7dc03f80130696 0x104202bc07f00ae 0x7dc17c849f04be 0xa6c0de85470082) (w 0x2441a68019002a 0xa642a980570642 0xf401c807f00ba 0x198a00ac0130126)) (q (w 0x80c00a831f0712 0xa640b5828f04ba 0x2c0ba816d02e2 0xf402e8133001e) (w 0x24c050807f0072 0xde4105400f8026 0x20a00ac3e703e6 0x102c00a4057864e)))) (q (q (q (w 0x6c1fe821d0026 0x3bc0088295056e 0x504015813301e6 0x1c14077802f0032) (w 0x24c09980a1001e 0x3e01e80390026 0x3c05d863f0b79 0xf400980930266)) (q (w 0x561e880f0801f 0x4c04181b50d6e 0xe440f5827280bb 0xed2038c54706f6) (w 0xf740388409034e 0xb9414c805d05b2 0x16407a80410052 0x6741b687730a8e))) (q (q (w 0x71400981c7005e 0x412017c133051e 0xecc22d83dd0036 0x6e0998013057a) (w 0x1dcc16782d900e1 0xdca02ec0130266 0x1cd4161407181d6 0x1c407a8389062a)) (q (w 0x6c0f7804900ba 0x4dc0e280790136 0x1dc0a081cb02e6 0x4c099809d051e) (w 0xc416080f48037 0x12400a82988093 0x11bc0d7817904ae 0x4cc03f801305b6))))))) (q (q (q (q (q (q (w 0x97c2b181b0802b 0xbe416d849f08de 0xa64161829b0542 0x3d401883150406) (w 0x10400d80150106 0x72c3b9854700b2 0xbc0a0813702e6 0x4cc03f828f038a)) (q (w 0x26c04e803d0072 0x24c007807900ee 0x25422a40158026 0x7dc16d846f0cba) (w 0x6c07f856e8037 0x1fc00982f9088e 0x9b40fb85470082 0x6c15083d88037))) (q (q (w 0xa200dc3150e0a 0xa632e82cf032e 0x159c22382410add 0xa417c85410aba) (w 0x151c02c801b0532 0x9b40fb827100fe 0x77c14d82628037 0xed41fc824b0312)) (q (w 0x302014c193004e 0x6241df83ef083e 0x23c125834b0756 0x6fc010855d03be) (w 0x38c10c821b0052 0x9c412e807f0aa6 0x5bc0a18203062a 0x54c16e84c10886)))) (q (q (q (w 0x3a400d81cb0a86 0xf404d807700f2 0x3b404987050072 0x7dc00986e5001e) (w 0x87a014c01504da 0x72c01483730042 0x26c01e80390036 0x1c14009809300f2)) (q (w 0x3c00a80e901da 0x150419f83a88037 0xdc009826d0aa6 0xdcc0e8813300c2) (w 0x6c0e880610042 0x5438280ed01d2 0x4cc03f800f0136 0x1502007c0130126))) (q (q (w 0x154c2a380410752 0x14ec3a2845e802b 0x1040fb810d0752 0x5c42a981b90a8e) (w 0x16f405d800b02da 0x9c4372870501ce 0x2f4099801304ba 0x35401180d7003a)) (q (w 0x5600980148037 0xa61d4824f0a79 0xea424f825f0a71 0xa41e6829b05f2) (w 0x10410180130aa6 0xa3c0e281f70a8e 0xa3c0b981cb02d2 0x2f40998245026e))))) (q (q (q (q (w 0x4410e80e08053 0x16f40a0875700ee 0x4609981bf038e 0xa400880bd0029) (w 0x8c03f80390036 0x3c00e80d701aa 0x460098093007a 0x7cc105834106f1)) (q (w 0x26c0a080e10106 0x19c03181cf0512 0xa400b801d0266 0x3c06b80d50036) (w 0x4c0498039007a 0x1d5c0a0401580fe 0x4cc147836d00be 0xbc0508570805f))) (q (q (w 0x5c00e8133002a 0x3c06a801b0052 0x4c0498039007a 0x15a008c01100fe) (w 0x20200ac2970716 0xaca00bc699001a 0xb54158401b80fe 0x5c2be85cc8053)) (q (w 0xc60098552805f 0x168201cc13b02b9 0xaa4210403d80fe 0x18a2020c3d3077a) (w 0x15740f880130226 0x14616e804980a2 0x69202cc3b50811 0xccc140830d03ae)))) (q (q (q (w 0x12417c405d8092 0x18e024862280bf 0x1d64055875500d1 0x19c06a806a80cf) (w 0x464298826d006a 0x8fc18480990a82 0xd7c1aa856f06fa 0x14c2033c1150b12)) (q (w 0x47c091854101a2 0x18c033850d00d7 0xd542b782f9096e 0xa8c36e40678092) (w 0xd54311856e80e3 0x1ae024850d00d6 0x3641c482e90dad 0xd7c136813300d6))) (q (q (w 0x69c02b406b8b12 0x1c4400a85750c26 0x49c26b831b066a 0x1441a780f50896) (w 0x4400c80270a8e 0x7540bc818f003e 0x4cc068865b07ba 0x1ac009855304da)) (q (w 0x94114401581aa 0x660ca8469064a 0x9629881190a81 0xa4a035c3ad0aed) (w 0x12414040738092 0x23e02481b08103 0x40a048c0490365 0x12408040998092)))))) (q (q (q (q (q (w 0x27602482188137 0x86a04fc0490429 0x12413c40a18092 0x29602482868147) (w 0xb6a055c0490515 0x12416f40bb8092 0x34602482fa8183 0xcca06cc04905f9)) (q (w 0x12419b40e38092 0x3c6024833a81db 0xd92079c04906b1 0x12413a40ff8092) (w 0x40e02483668203 0x442082c0490959 0x1240c5410d8092 0x48e02483f08223))) (q (q (w 0x9aa098c04904cd 0x1241cc413b8092 0x54e02482ac827b 0xf3a0acc0490ee9) (w 0x12421d415d8092 0x11e024804682bf 0xf820b4c0490701 0x124104416d8092)) (q (w 0x126024860e82df 0x25405d847b0139 0x80a0b8c5530a8e 0x127c03f832b0216) (w 0x159c06d805f0156 0x4c2a98235002e 0x1d3c11185468217 0x12a424f824907ca)))) (q (q (q (w 0xc6c060805f058e 0xa6c230834f0ade 0x5ce15185770ace 0x5d60c785d90375) (w 0x5d42a3802504ed 0x2ec23d80a10286 0x159c0ea80130aa6 0xacc007807f0a82)) (q (w 0x3e15181e901be 0x151c28685d90e55 0xb1c13083e5007e 0x17c24f800f0ade) (w 0x15042b3829b03d2 0x1a72007c2a30aee 0xd540b44025859e 0x42e0f385310216))) (q (q (w 0x36c08585c50a41 0x75400c800f0217 0x42e0ea810a801f 0xd1c08080250add) (w 0x9603f83550b12 0x37c22d800f04b5 0x362080c2bd069a 0x4040bac74f0232)) (q (w 0x440498531004a 0x9603f85410026 0x24e06f845b04b5 0x3ec00881750a61) (w 0x8d40b8410180fe 0x5b20b8c0130aa6 0x138c08a812f0406 0x15bc00f8027021e))))) (q (q (q (w 0x36c085809304b6 0x9c0898170804f 0x9e03f808d0a42 0x18dc16a811b0729) (w 0xaf406f869d06e2 0x150401281010022 0x37c1594025804e 0x1d3c2d58110804f)) (q (w 0x1d542ff40938ade 0x24c099801507ba 0xc6c1a882a5056e 0x334013872500ce) (w 0xc4435640cd804a 0x20200ac01507ba 0x16ac049811906de 0x33400a80938a62))) (q (q (w 0x560128027085a 0x7542a380950141 0x14c4136865b0bf6 0x542908085022e) (w 0x17c223856f0aa6 0x9401380bb08f6 0x35404940158026 0x560128027002a)) (w 0x168403d832100ad 0x3c00f835106a6 0x54136865b07ba 0x3dc025004e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26910801926),(4,481935193209544730),(6,14161666199),(7,1040440927880372338),(8,10604486807),(9,183),(10,126456387485727),(11,15503917263),(12,129208119943282),(13,120406858940439),(18,12550594674),(19,120409073827954),(20,120410416038030),(22,15772278959),(23,127008425763018),(24,54),(28,8671005642625155195053),(29,129207784399023),(30,127007485706263),(32,13873563895874768879689),(35,355810211233259546),(36,11142315338119445266446),(38,13892837533),(40,420),(43,995415378645115086),(44,8634112174819372351602),(46,27506309379004395885420567),(47,428),(49,6107627552),(50,515043206896254627164032450700),(51,119861331583129),(53,128650578813027),(56,127008761389263),(57,413),(58,113810125045905),(61,842259452316762143),(62,120407194779762),(64,6174736416),(65,121510666289266),(69,10671571089),(71,1360113478899384334),(72,1360112928808026126),(74,126456051392551),(75,777497073694674804761036185626),(76,1288047087694561294),(77,1288047087694594062),(78,1396146674501730326),(79,1396146674501828646),(80,1396146124410372118),(81,17594266599438),(82,7718240312),(83,4243233054552609906714),(85,30790016974870),(89,65289410557456870878118033),(91,842269898684211353),(93,432),(96,416),(97,4462667441651053929332178511077516),(98,114860719424477891580616733),(103,120407261962385),(104,424),(108,17594266632214),(112,544759510679549847462653173908),(113,5906235424),(114,409871550515511325),(118,517972787932479526),(120,63779392733266),(121,6174670880),(123,6936818041613542752371),(127,26391433527334),(129,50032946708506),(130,3948013102772724670478),(131,113811198828689),(132,120409073991837),(134,85772108267608),(136,50583642456090),(137,12550791327),(145,11142887365091109683214),(147,463901001343385614),(148,10671595665),(152,70729761154582551323729946),(155,103365435662481),(156,222104838832168),(157,58830449360938),(158,63779392602162),(163,1612345298024587305),(164,3947868974391784497183),(167,1666460520423514162),(168,94908277736063161128828978),(169,63777580441625),(170,8486322015905295753258),(171,13909362977973501091862),(172,837753099749113888),(173,121510330515570),(174,10551749296938616569873),(175,48383813427217),(179,111611168940177),(180,5905817625),(181,842274297200484505),(182,6107562016),(183,517973337956999210),(185,579425761821530472470406905887),(193,1819512527466627115),(194,12550791341),(208,8670956114024571551858),(209,129207382007967),(210,213311497658440),(214,1035941726299537583),(219,1837662167919878176),(228,12550791313),(233,12550774941),(235,213858702843927),(238,2176963526717732093958),(241,208914994651196),(242,62678270173213),(243,12550660253),(244,102816485367922),(247,100067639189619),(249,102266796662899),(254,1414163272303001626),(256,124259512262770),(257,13825605713),(259,14832607381),(263,113810125013137),(267,11437499272096421175318),(272,1558296054712582170),(278,8080394567646807523361),(280,1040455772629549103),(284,129202281103441),(285,127008761307251),(286,193520221159456),(287,193520221225040),(294,193519348686880),(295,463901001410535438),(296,517946396431958042),(306,120408268603551),(315,355810211233259542),(318,32989308600346),(326,1067469673812541582),(328,3099404326940413845510),(344,986402131404865678),(345,120406859235442),(346,12987489725870190493728),(348,14027399318),(350,14698569842),(351,517946946456313882),(356,1058459725644046478),(358,1058466873409683661),(368,1396146124410445865),(371,129207784276138),(374,7343088965789655503642497999257626),(379,10671562894),(392,116562259992721),(395,134154512908402),(401,1058459723429658766),(402,129208120270962),(403,119860996235379),(408,120407194837134),(414,1414162721943052317),(415,119859249930267),(418,119311173279886),(432,113812741693455),(436,12987435652987310800928),(437,193524247789600),(442,1040455770481967273),(445,15705333875),(447,193519952330781),(449,8670987631525717426336),(452,121510733349021),(459,1035930179346415677),(464,1585317101915709472),(468,247715023680618510),(473,120410080493682),(475,15436898419),(481,16443449459),(483,1040455772025569454),(484,124259646742642),(485,1058448728514699406),(490,113808983597131),(494,102815746990234),(516,1017933924792713330),(517,842273197286178931),(519,79172689879056),(523,113260301246479),(524,103366643761295),(525,134155586986098),(530,7637861873707786657934),(531,102816485294194),(532,208914994790429),(534,117108257243250),(535,8634112154473641828406),(538,26105495558),(540,26373931014),(542,213308745809960),(543,27179237382),(544,27447672838),(545,3449143),(546,129207784661199),(547,3514655),(548,3547451),(550,958579),(552,127007485706315),(553,10671562779),(555,1017928976990388338),(556,3547423),(560,120411019985010),(565,120960977551474),(566,113257550340174),(567,3547439),(568,6936818044912748806259),(570,12987503236669072605216),(572,15772434587),(573,3547447),(577,539805937133561809179447034001),(579,206715971100697),(585,3099395317540793450536),(586,224306009833544),(592,3187027),(596,3416411),(597,3514715),(603,3514721),(608,3449191),(613,62871706577752443885592712),(614,3481963),(617,96218677321870),(619,3449203),(621,1558295504352436253),(625,127007486197902),(689,8486430115490425069607),(694,113812742340767),(702,14832836817),(704,1245273),(708,14564294809),(715,3481959),(717,1058466873409683663),(720,127007485771918),(723,1058448728514674830),(725,14631010397),(726,1058466322848104590),(728,127007485853855),(731,119859250438202),(734,12416549017),(736,87971601784974),(737,932341340871843994),(738,10671571097),(741,3416379),(742,127007553347786),(747,3416445),(748,12081045679),(749,213310893555784),(754,96768768688283),(755,12617998514),(757,1062978718233223343),(759,114363102470286),(763,15906513068),(768,8486484158686758821927),(772,234211372563578886),(773,32340684347767820887670790),(776,85772108242972),(777,203417369329714),(782,13208332681418425950255),(790,13960339611),(795,120410617782426),(802,102815948423322),(817,14765744338),(823,127007687565462),(824,190221619118106),(828,101166882226237),(847,10738720918),(854,13960339627),(855,14094483479),(857,119856431865872),(861,14496194583),(867,986403230916870298),(868,53199119357155448965939336),(871,932333094467485841),(887,1058448728716075162),(889,1842004685268148230),(890,1824007878944710662),(891,102816485294234),(895,124807925784691),(898,12684951709),(900,86871888756769),(902,114363102478481),(914,126457931743382),(917,102816149790865),(924,1612398074918617126),(928,11437499272096421175334),(930,119857371389982),(931,1058466322915647630),(936,65288783417701809146478736),(944,111613048217770),(949,127005338452137),(951,120410617364623),(955,85772108693537),(970,86871888822305),(974,98967926145169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2539868,get4 s2539868 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2539868 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xc6c26d84a90181 0x542b7800f06a6 0x1ec2988025004e 0x159c20b8104801f) (w 0x63c00f85470b42 0x1ec298800f04b6 0x3ec00a80190aee 0x3e01280270ade)) (q (w 0x17142d585810219 0x9c007854103ce 0x21406c400f804a 0x4c2a985210f2a) (w 0x5cc1a8407b8a82 0x5400c807b00ce 0x2f406a80db0a82 0x3e0128027001e))) (q (q (w 0x48a00ac0130815 0xb542124019806e 0xb54158801300aa 0x47c2a0402580aa) (w 0x15618480f2804f 0x62013c0270a19 0xa400f8015012a 0xedc22280bb08de)) (q (w 0xb541d980250a8e 0xb541b9802f0026 0x7b409f85f68033 0xedc146846b02b6) (w 0xb5422283eb0e8e 0x37c00e80230026 0x37c02c801f8032 0x25a011c0130032)))) (q (q (q (w 0x2ec22480d7017a 0x7c009801901be 0x1572014c0250a8e 0x77c19e402f814e) (w 0xa4017855b0a5e 0x2f401180bb0892 0x7c012854701ae 0x1022011c01901be)) (q (w 0x14d429f8537014e 0x4c00f8023076a 0x37c05e80250a8e 0x74271801901ba) (w 0x115a00cc2d50032 0xd5c040401f864a 0xd5c2ed40238bb6 0x292012c1d700ba))) (q (q (w 0x4742a04029846a 0x18442d5810c805f 0x176094820280b3 0x4a43594067847e) (w 0x1ec1ad806680f7 0xbc090812500b2 0xcc202cc0730962 0x8b415e80d30ede)) (q (w 0x1660178059022a 0x4a4207835b02a5 0xbc09280130aa6 0x1844014406780b2) (w 0x154c090805900ce 0x52c04e40298026 0x138c05d852d08f6 0x1fc08381670a8e))))) (q (q (q (q (w 0x1ddc027820f046a 0x154c09081150f2a 0xba02cc0290026 0x14840148059009a) (w 0xbe0bd86088053 0x7f413e817b03b9 0x179a02cc0bb0892 0x9bc01580ef03fe)) (q (w 0x10e424b406781aa 0x22402c854680f7 0xdc06583a90096 0x8fc3a285b70ade) (w 0xb8c36380730962 0xd7c2c480610612 0x81c07480c306aa 0x4405880e70172))) (q (q (w 0x2c12280b704ba 0xa40b081d1026e 0x2e08a80130aa6 0x38405486c90b79) (w 0xcc07a801d051e 0x2c382404b8282 0x90c005814080b3 0xa408a8059051e)) (q (w 0x2a415c806880c3 0x35c07a80ef0712 0xa403080330022 0xce08a8059051e) (w 0xd4241801d00c9 0xcd402b82990622 0x3841a783510166 0x2bc2be84ca806b)))) (q (q (q (w 0xd607080350b12 0x3ac02b831100d1 0x2b4054834f0096 0xa3c121803500f2) (w 0x2c08a80290022 0xce00587050066 0x5ac12181d30281 0xce00580290066)) (q (w 0x2c08a80670f39 0x18b404140358066 0xf0c105404b8afa 0x3e406b804b03e6) (w 0x4401580b501de 0x504009824300ee 0x2c08a8029006a 0x2c3828033039e))) (q (q (w 0x9c2a081190a62 0x171400e85c08017 0x2e014800b022a 0x9e1a8834506a5) (w 0xa606c86bb0221 0x362015c0450de5 0x1c07640338192 0x6142a34007800a)) (q (w 0x12e1e58546806b 0xe600981c70071 0x8cc0a6843f08c9 0x11ec0ef82170142) (w 0x110425e40578176 0x151a030c3b100b3 0xbd41104065837e 0x934012406781e6)))))) (q (q (q (q (q (w 0x17c25b83a10a92 0x26c1be8066804b 0x122033c05f088e 0x1c400b4049806e) (w 0xc2c1c2823c80d3 0x60421f846680e3 0x12541ab81b680ef 0x26203cc071049a)) (q (w 0xac06c40838112 0x21c220402b8146 0x19a015c02b0112 0x19e02f84ab0196) (w 0x10b418885ef0531 0x142c04282c90a3a 0xa2049c07f0a9e 0xa61be806306aa))) (q (q (w 0x20a04bc1310add 0x3142944083808a 0xac03c40998aca 0xa2015c0730962) (w 0xac2b040a98196 0x69401140a98152 0x20c0128033086a 0x155c2aa824d0742)) (q (w 0x17c25884470152 0x1532011c01300e6 0x4c2a4854b00ce 0x110403c40238046) (w 0x21c03984b1004b 0x31c02b40338112 0x28c06c8277008a 0x78401240578776)))) (q (q (q (w 0x7340e081430142 0xfc02285470a0a 0x9dc2588443006e 0x15c03980510146) (w 0x35c31b40258066 0x184c18d834f0b12 0x135c2aa81df02a2 0xce05d844900a2)) (q (w 0x5242018059075d 0x14426b81df08da 0x2140198518807f 0x9401180fb00fe) (w 0x118c01f814c8067 0x31c11980050872 0x28c06c80ab0142 0x77c02884430066))) (q (q (w 0x161dd80250aaa 0xd5404083770cc5 0x8c03f82bd08c2 0x441594025800a) (w 0x2f405f80118a62 0x157401180fb01b2 0x160188025000a 0xa8c051836101c5)) (q (w 0x168401085cc8047 0x8c071807f0612 0x16002801706aa 0x8600b835500c5) (w 0x105411a8157090d 0x172c04c40258a36 0x19e2019c5d70952 0x2c002403f8456))))) (q (q (q (q (w 0x116014854c800b 0xc7202bc0290add 0x1662038403065a 0x135c033c1df029d) (w 0x4c204800500a2 0xcfc0028031076a 0x1641d6857480f3 0x10240ef80010946)) (q (w 0x14426b801306c6 0x20e014856a8003 0x21c044800100ad 0x15dc1da807901b2) (w 0x600580050062 0x401c819305cd 0x4201cc005076e 0x2fc05e833f01f6))) (q (q (w 0x66c03b40118072 0xc15f8251010e 0x17c223809b0aa6 0xf7c0d4801101b2) (w 0x1c92001c0130002 0xd5404083770b36 0x36403f82bd08c2 0x400880050006)) (q (w 0xa401685608007 0x4400080030056 0xc0088013008a 0x9dc2b180a08007) (w 0x58c11786088023 0x49c127874102f6 0x129402c83af0296 0x31c07e86f3097a)))) (q (q (q (w 0x2241b184d707be 0x41db84450022 0x151c028844303be 0xa600980050006) (w 0x1d040fc82e10879 0x9442b1817b03ae 0x440148047057e 0x151c0008013088a)) (q (w 0xedc00180510886 0xba008c1df000a 0x6ac3a081f905c2 0xafc12880870112) (w 0x4419f80d90136 0x17c223854703be 0x4600180510886 0x9dc01b85ad0acd))) (q (q (w 0x6e05e801b0146 0x166c16685890a31 0xaf41aa808106ee 0x36403f808508c2) (w 0x159a00dc01b008e 0x52c39c4029808e 0x1840148093004e 0x1fc0438089006e)) (q (w 0xcfc0ae80d90136 0xf7c00980110036 0x17c22385470002 0x1400180510982) (w 0xfc04e40018062 0x7040bc814304fa 0xe0288443037e 0xa72000c00b0001))))))) (q (q (q (q (q (q (w 0x16044808700f6 0x60a000c0010ab9 0x49c1278199087e 0x46043808901fa) (w 0x150200dc0330ac1 0x9e00080bd0d9e 0x1c32014c37701e5 0x19c40b682c50612)) (q (w 0x12ac000802b8a76 0xb600c802700be 0x155c1be82f702b1 0x5e41158382805f) (w 0xafc128821704ba 0x7340014031876e 0x19c41ea816c8007 0xe5c0f140338c02))) (q (q (w 0x15b414d861d009a 0x75418b84130ade 0xc2a380330142 0xbc01884570756) (w 0x11ec02f84ab0026 0x130403984e90176 0x13c00c802700a2 0xb4107800d00fe)) (q (w 0x8601085568063 0x8ac14781cf0645 0x94410b825d02f2 0xc400f8021057e) (w 0x83c027807f001a 0x11ec0098019005a 0xaa00fc0270176 0x4ea010c05f0956)))) (q (q (q (w 0x115c1d583b508a2 0xc2a380a702fe 0x13c03f800d005e 0x15dc00c8021041e) (w 0x40098027003e 0x7e2d580548007 0x862e1804d0c5a 0x14c11c80e50a61)) (q (w 0x15042ae856f009a 0x25402440278002 0x29c03480bd021e 0x3434f402b86f6) (w 0xac2d883b508ae 0x9c2bb80210a8e 0x4009855d0a82 0x6400180bb08de))) (q (q (w 0x1502001c0130aa6 0x80c014400d8002 0x34010c0cf0346 0xdf41b540278006) (w 0x1a7c03f808d004a 0x157402f84b7004b 0x9e01380010a82 0x14426b80670ab9)) (q (w 0xd2c3b74029804e 0x99406e83c7021e 0x150401280130d3e 0x157425b837b0002) (w 0x96013805f0052 0x79410181290a61 0x842ae856f02da 0x8600680250006))))) (q (q (q (q (w 0x198c067808d08e9 0x17c25b82bd00fa 0x9400180010a82 0x6c02e816c804b) (w 0x6e06085550ac2 0xb1c2c084530ce1 0x12ac00d856f00c6 0x15dc000805f0a82)) (q (w 0x154c0108003004a 0x16040b440018026 0x4b409585210a62 0x14a2000c001001a) (w 0x144427f861102be 0xc1c383688007 0x360e685468007 0x151a00dc1910a8d))) (q (q (w 0x72c2a34021831e 0x9e2698546804b 0x151a014c5eb0a8d 0x169c2a3402b8bb2) (w 0xbe2f28546805b 0x151a018c72b0a8d 0x7242a340338dde 0xfe1ba85468073)) (q (w 0x151a022c1ad0a8d 0x44c2a3403b8076 0x1363b585468093 0x15d2000c00b0001) (w 0xfcc249404f80d6 0x156123800080a7 0xee00083b70075 0xbc01982d90341)))) (q (q (q (w 0xd42138141004a 0x9601d80010036 0x2007c00f0001 0xe438440218042) (w 0xce0848000805f 0x14a017c02f0001 0x51c0ec842906ae 0x1134038824d06fe)) (q (w 0x159c2ba804f029e 0x1cc27484b10aa6 0x14426b80d10b2e 0xcc298802f0073) (w 0x9401085770032 0xce0f48000805f 0x2029c2690001 0x6c0004057832a))) (q (q (w 0x16606f80008037 0x202ec0db0001 0x9b4000406181aa 0x1a612a800080cf) (w 0x2035c25b0001 0x5400040298052 0x1c63228000802b 0x2016c02d0001)) (q (w 0xc400040778ec2 0x1e60f380008063 0x203dc4710001 0x12c000407d87ba) (w 0xd601a80008097 0x2040c40b0001 0x109c00040858832 0x1160228000811b)))))) (q (q (q (q (q (w 0x2049c6f70001 0x124000409981ee 0x4602a80108003 0x101a013c0270281) (w 0x21c036806f085e 0x10741e486628093 0xed4100841b057a 0x96009802f004a)) (q (w 0xbe02884d7029d 0x15609981350569 0x16ac07980310405 0x114012807d0056) (w 0xc600580210126 0x18c04483290521 0x10420082130782 0x53c02780d90206))) (q (q (w 0x15042b78553089a 0x137417980bd0aea 0x135c068859700e6 0x94018803b00a2) (w 0xdc04d85408077 0x11640468035004e 0xc405e803b0176 0x15ba013c00b0042)) (q (w 0x15dc2b3802f05da 0x17c2558031017a 0x9c01280d1099a 0x25a00dc01b02f2) (w 0x19c02a8099001a 0x1cc25880390a62 0x6c05e85770a82 0xc401383b708f2)))) (q (q (q (w 0x4c005800f004a 0xdec11d801b8002 0x9e010806a804b 0x80c11e80550b55) (w 0xc60108080805f 0x50201cc02100e1 0x9c0198039009a 0x9e00d80210062)) (q (w 0x74025403180b2 0xd40298140803b 0x36200ec027003a 0xa5c19385410d5e) (w 0xb401486ff07f6 0x1ec0428077027e 0x11e401080bd003a 0x9400ec0270062))) (q (q (w 0x90c1aa8750804b 0xbc10182b501c6 0x17c25b800d0056 0xdc032803f00fe) (w 0x2f400d80d90136 0xc41bd8021004e 0x74012805f088e 0x240308522801b)) (q (w 0x3429f853b0a72 0x2f400e8031004a 0x502004c00b004e 0x6c026808d006a) (w 0x400980210012 0x64005801e8003 0x7bc03480670d5a 0x40aa85668013))))) (q (q (q (q (w 0x26040800902f2 0x111c05180110135 0x8bc04f400d80be 0x51c09c401183b2) (w 0x2240be83ad087e 0x28c093800d0092 0x4426b80d10b2e 0x3602884430296)) (q (w 0x131c25086f50639 0xca415783d7098a 0x84c0528423027a 0x1cc26e81450422) (w 0x108a00dc089082a 0x244305823302ca 0x4600d8011011e 0x5bc00383f30c11))) (q (q (w 0x24a003c60b024e 0x1a00dc00900ae 0x340a381e10086 0x7d40278577029e) (w 0x14426b80d10b2e 0xaac00240078aea 0x154c0038540800b 0x2c00480010036)) (q (w 0x1c1db8478800f 0x2f402c80828013 0x187400283be801b 0x52c0688597009e) (w 0x3405e80d9008e 0x150400080070012 0xf406c40058aa6 0x2602b8014800f)))) (q (q (q (w 0x2ec22c809b017a 0x105c000400d8a82 0x1134008400d801a 0x1cc26e847b0aee) (w 0x21c05d846f0776 0x111c04d80a30112 0x1420b800100be 0x362a08001001a)) (q (w 0xeac18d841501e1 0x28c03f823b0cde 0x5c1aa80228023 0x4401b800701fa) (w 0x154c2a08005001a 0x22c002c00b0026 0x171403c8002800f 0x1c02f84b7000a))) (q (q (w 0x1432001c00500ba 0x24407f80f300b6 0x2042d58179012a 0x405d846f00f2) (w 0xc00280750026 0x41bd82310032 0x600180090026 0x2c000805d0009)) (w 0x1e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h55 h56 h59 h61 h69 h95 h96 h107 h123 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u48 := (R (R (R Z4137 u56 56) u112 112) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u60 := (R (R (R Z4163 u56 56) u120 120) u124 124)
  have u62 := (R (R (R Z4164 u56 56) u120 120) u126 126)
  have good : Claims4 f s2539868 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R u82 Z1323 82),(R (R Z2933 u59 59) u61 61),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨Z513,(R Z1574 u32 32),Z3589,Z513⟩,⟨Z748,(R Z2006 u111 111),Z3897,Z748⟩,⟨(R (R Z1046 u5 5) u17 17),(R u62 Z2339 62),(R (R Z1046 u5 5) u17 17),(R (R Z1046 u5 5) u17 17)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),Z1381,(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u69 (R u65 Z233 65) 69)⟩,⟨Z599,(R u107 Z1780 107),Z3697,Z599⟩,⟨(R u48 Z790 48),(R u107 Z2093 107),(R (R Z3936 u56 56) u120 120),(R u48 Z790 48)⟩,⟨(R u82 Z1109 82),(R u63 Z2402 63),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨Z310,Z1428,Z3327,Z310⟩,⟨Z622,(R u98 Z1840 98),Z3787,Z622⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2160 98),(R (R Z3977 u56 56) u120 120),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2620 u55 55) u59 59),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z400,(R u62 Z1509 62),Z3498,Z400⟩,⟨(R Z667 u73 73),(R u34 Z1918 34),Z3860,(R Z667 u73 73)⟩,⟨Z970,(R (R Z2275 u112 112) u124 124),Z4104,Z970⟩,⟨Z1251,Z2710,Z1251,Z1251⟩⟩⟩,⟨⟨⟨Z158,(R u82 Z1332 82),Z2958,Z158⟩,⟨Z529,(R u128 (R u96 Z1650 96) 128),Z3610,Z529⟩,⟨Z752,Z2011,Z3908,Z752⟩,⟨Z1053,Z2362,Z1053,Z1053⟩⟩,⟨⟨(R u69 Z244 69),(R (R Z1393 u95 95) u123 123),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u69 Z244 69)⟩,⟨Z605,(R u34 Z1801 34),Z3735,Z605⟩,⟨Z805,(R u34 Z2119 34),Z3949,Z805⟩,⟨Z1129,(R (R u48 Z2460 48) u64 64),Z1129,Z1129⟩⟩,⟨⟨(R u69 Z328 69),Z1464,Z3339,(R u69 Z328 69)⟩,⟨Z631,Z1881,Z3803,Z631⟩,⟨Z934,(R u107 Z2205 107),Z4034,Z934⟩,⟨Z1211,(R (R Z2642 u119 119) u123 123),Z1211,Z1211⟩⟩,⟨⟨Z405,(R u96 Z1527 96),Z3538,Z405⟩,⟨Z714,(R u98 Z1938 98),Z3873,Z714⟩,⟨(R u82 Z997 82),(R Z2300 u61 61),Z4111,(R u82 Z997 82)⟩,⟨Z1268,(R (R Z2748 u119 119) u125 125),Z1268,Z1268⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1349,(R (R Z2964 u123 123) u125 125),(R (R Z190 u66 66) u67 67)⟩,⟨(R u107 Z557 107),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3633,(R u107 Z557 107)⟩,⟨(R (R Z775 u95 95) u111 111),Z2041,Z3918,(R (R Z775 u95 95) u111 111)⟩,⟨Z1064,(R (R Z2378 u112 112) u126 126),Z1064,Z1064⟩⟩,⟨⟨(R u69 Z282 69),Z1402,(R u63 Z3246 63),(R u69 Z282 69)⟩,⟨Z612,(R u98 Z1826 98),Z3758,Z612⟩,⟨Z814,(R u34 Z2137 34),(R (R Z3957 u56 56) u120 120),Z814⟩,⟨(R Z1154 u55 55),(R (R (R Z2513 u17 17) u33 33) u50 50),(R Z1154 u55 55),(R Z1154 u55 55)⟩⟩,⟨⟨(R u69 Z340 69),(R Z1473 u61 61),Z3456,(R u69 Z340 69)⟩,⟨Z647,(R u69 Z1888 69),Z3823,Z647⟩,⟨Z948,(R (R (R u107 Z2221 107) u111 111) u123 123),Z4045,Z948⟩,⟨(R u96 Z1225 96),Z2647,(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨(R u1 Z423 1),(R u96 Z1540 96),Z3560,(R u1 Z423 1)⟩,⟨Z719,Z1955,Z3881,Z719⟩,⟨(R u82 Z1008 82),(R (R Z2325 u111 111) u125 125),Z4130,(R u82 Z1008 82)⟩,⟨(R (R Z1286 u73 73) u81 81),(R u62 Z2761 62),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R Z1366 u59 59),(R u62 (R u60 Z2978 60) 62),(R u69 (R u65 Z226 65) 69)⟩,⟨Z590,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3651,Z590⟩,⟨(R u48 Z781 48),(R (R Z2063 u112 112) u120 120),Z3928,(R u48 Z781 48)⟩,⟨(R u18 Z1077 18),(R u63 (R u48 Z2390 48) 63),(R u18 Z1077 18),(R u18 Z1077 18)⟩⟩,⟨⟨Z305,(R u96 Z1421 96),Z3319,Z305⟩,⟨Z616,(R u98 Z1836 98),Z3763,Z616⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2152 98),Z3969,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1176 u95 95),(R (R (R Z2539 u81 81) u97 97) u114 114),(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨(R Z351 u67 67),(R Z1498 u125 125),Z3467,(R Z351 u67 67)⟩,⟨Z654,(R u69 Z1898 69),Z3841,Z654⟩,⟨(R (R Z964 u67 67) u81 81),(R u60 (R u48 Z2240 48) 60),Z4059,(R (R Z964 u67 67) u81 81)⟩,⟨Z1239,Z2683,Z1239,Z1239⟩⟩,⟨⟨Z498,(R u63 Z1569 63),Z3577,Z498⟩,⟨Z723,(R Z1982 u55 55),Z3885,Z723⟩,⟨Z1023,(R u48 Z2330 48),(R (R Z4162 u56 56) u120 120),Z1023⟩,⟨(R u18 Z1299 18),(R (R (R Z2801 u114 114) u120 120) u126 126),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u82 Z1325 82),(R (R Z2934 u59 59) u61 61),(R u1 Z99 1)⟩,⟨Z517,(R u128 (R u96 Z1645 96) 128),Z3591,Z517⟩,⟨Z749,(R (R Z2008 u111 111) u119 119),Z3901,Z749⟩,⟨(R (R Z1048 u5 5) u17 17),(R u62 (R u48 Z2341 48) 62),(R (R Z1048 u5 5) u17 17),(R (R Z1048 u5 5) u17 17)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R (R Z1389 u95 95) u123 123),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R u69 (R u65 Z237 65) 69)⟩,⟨Z600,(R u107 Z1789 107),Z3703,Z600⟩,⟨(R u48 Z792 48),Z2096,Z3940,(R u48 Z792 48)⟩,⟨(R u82 Z1115 82),(R (R u48 Z2456 48) u64 64),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨Z317,(R u96 Z1432 96),Z3333,Z317⟩,⟨Z625,Z1850,Z3789,Z625⟩,⟨Z917,(R u98 Z2161 98),Z4017,Z917⟩,⟨(R (R Z1181 u95 95) u119 119),Z2623,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z401,(R u62 Z1510 62),Z3500,Z401⟩,⟨Z694,(R u98 Z1932 98),Z3861,Z694⟩,⟨(R u18 Z981 18),Z2276,Z4108,(R u18 Z981 18)⟩,⟨(R Z1260 u17 17),(R (R Z2722 u55 55) u61 61),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨Z184,Z1337,(R (R Z2959 u123 123) u125 125),Z184⟩,⟨Z544,(R u128 (R u96 Z1651 96) 128),Z3613,Z544⟩,⟨(R Z771 u95 95),(R u48 Z2013 48),Z3912,(R Z771 u95 95)⟩,⟨(R u69 Z1057 69),Z2364,(R u69 Z1057 69),(R u69 Z1057 69)⟩⟩,⟨⟨(R u69 Z275 69),Z1394,(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u69 Z275 69)⟩,⟨Z606,(R u34 Z1802 34),Z3739,Z606⟩,⟨(R u96 Z806 96),(R u34 Z2122 34),Z3951,(R u96 Z806 96)⟩,⟨Z1141,Z2488,Z1141,Z1141⟩⟩,⟨⟨(R u69 Z329 69),(R Z1469 u61 61),Z3341,(R u69 Z329 69)⟩,⟨Z634,(R u69 Z1882 69),Z3805,Z634⟩,⟨Z935,(R u107 Z2211 107),Z4038,Z935⟩,⟨(R u96 Z1213 96),(R Z2644 u123 123),(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨(R u1 Z408 1),(R u96 Z1528 96),Z3540,(R u1 Z408 1)⟩,⟨Z715,(R u98 Z1942 98),Z3874,Z715⟩,⟨(R u82 Z998 82),(R Z2302 u61 61),Z4127,(R u82 Z998 82)⟩,⟨Z1274,(R (R Z2750 u119 119) u125 125),Z1274,Z1274⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1355,Z2965,(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z559 u67 67) u73 73),(R u98 Z1735 98),Z3639,(R (R Z559 u67 67) u73 73)⟩,⟨(R (R Z776 u95 95) u111 111),Z2044,Z3919,(R (R Z776 u95 95) u111 111)⟩,⟨(R u69 Z1065 69),(R (R Z2379 u112 112) u126 126),(R u69 Z1065 69),(R u69 Z1065 69)⟩⟩,⟨⟨Z287,(R u60 Z1403 60),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z287⟩,⟨Z613,(R u98 Z1827 98),Z3759,Z613⟩,⟨(R u96 Z815 96),(R u98 Z2145 98),Z3963,(R u96 Z815 96)⟩,⟨(R Z1155 u55 55),Z2525,(R Z1155 u55 55),(R Z1155 u55 55)⟩⟩,⟨⟨(R u69 Z341 69),(R (R Z1495 u95 95) u125 125),Z3460,(R u69 Z341 69)⟩,⟨Z648,Z1892,Z3830,Z648⟩,⟨Z950,(R (R (R u107 Z2222 107) u111 111) u123 123),(R (R Z4046 u56 56) u120 120),Z950⟩,⟨(R Z1231 u120 120),(R u60 Z2655 60),(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨(R u1 Z424 1),(R Z1551 u126 126),Z3572,(R u1 Z424 1)⟩,⟨Z720,Z1958,Z3882,Z720⟩,⟨(R u82 Z1009 82),(R (R Z2326 u111 111) u125 125),Z4153,(R u82 Z1009 82)⟩,⟨(R (R Z1287 u73 73) u81 81),(R u62 Z2762 62),(R (R Z1287 u73 73) u81 81),(R (R Z1287 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R Z1367 u59 59),(R (R (R Z3012 u114 114) u124 124) u126 126),(R u69 (R u65 Z227 65) 69)⟩,⟨Z593,Z1746,Z3680,Z593⟩,⟨Z782,Z2064,Z3930,Z782⟩,⟨(R u18 Z1081 18),(R u63 (R u48 Z2392 48) 63),(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩,⟨⟨Z307,Z1423,Z3321,Z307⟩,⟨Z617,(R u98 Z1837 98),Z3764,Z617⟩,⟨(R u82 Z906 82),(R u98 Z2154 98),Z3971,(R u82 Z906 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2594,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z363,(R (R Z1499 u95 95) u125 125),Z3488,Z363⟩,⟨(R u69 Z658 69),(R Z1899 u97 97),Z3854,(R u69 Z658 69)⟩,⟨(R (R Z966 u67 67) u81 81),(R u60 (R u48 Z2242 48) 60),Z4060,(R (R Z966 u67 67) u81 81)⟩,⟨Z1242,(R (R (R Z2694 u114 114) u120 120) u124 124),Z1242,Z1242⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u63 Z1571 63),Z3579,(R (R Z509 u66 66) u73 73)⟩,⟨Z724,(R Z1983 u55 55),Z3886,Z724⟩,⟨Z1025,(R u48 Z2331 48),Z1025,Z1025⟩,⟨(R u82 Z1316 82),(R (R (R Z2805 u114 114) u120 120) u126 126),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u82 Z1329 82),(R (R Z2935 u59 59) u61 61),(R u1 Z100 1)⟩,⟨Z518,(R u128 (R u96 Z1647 96) 128),Z3595,Z518⟩,⟨Z750,(R (R Z2009 u111 111) u119 119),Z3902,Z750⟩,⟨Z1051,(R u62 (R u48 Z2343 48) 62),Z1051,Z1051⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z1390 u95 95) u123 123),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R u69 (R u65 Z238 65) 69)⟩,⟨Z601,(R (R Z1795 u67 67) u97 97),Z3706,Z601⟩,⟨(R u48 Z795 48),(R u107 Z2102 107),Z3944,(R u48 Z795 48)⟩,⟨(R u82 Z1120 82),(R (R u48 Z2458 48) u64 64),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨Z318,(R u96 Z1437 96),Z3335,Z318⟩,⟨Z628,Z1852,Z3793,Z628⟩,⟨Z922,(R u107 Z2198 107),Z4022,Z922⟩,⟨Z1182,Z2636,Z1182,Z1182⟩⟩,⟨⟨Z402,(R u62 Z1519 62),Z3505,Z402⟩,⟨Z695,(R u98 Z1936 98),Z3866,Z695⟩,⟨(R u18 Z983 18),(R Z2297 u61 61),Z4109,(R u18 Z983 18)⟩,⟨Z1262,(R (R Z2726 u55 55) u61 61),Z1262,Z1262⟩⟩⟩,⟨⟨⟨Z185,Z1341,(R (R Z2960 u123 123) u125 125),Z185⟩,⟨(R u107 Z545 107),(R u128 (R u96 Z1652 96) 128),Z3620,(R u107 Z545 107)⟩,⟨(R (R Z773 u95 95) u111 111),(R u48 Z2016 48),(R (R Z3914 u56 56) u120 120),(R (R Z773 u95 95) u111 111)⟩,⟨Z1058,(R (R Z2376 u112 112) u126 126),Z1058,Z1058⟩⟩,⟨⟨(R u69 Z276 69),Z1397,(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u69 Z276 69)⟩,⟨Z607,(R u34 Z1810 34),Z3741,Z607⟩,⟨(R u96 Z809 96),(R u34 Z2125 34),Z3955,(R u96 Z809 96)⟩,⟨(R Z1151 u55 55),Z2499,(R Z1151 u55 55),(R Z1151 u55 55)⟩⟩,⟨⟨(R u69 Z330 69),(R Z1470 u61 61),Z3439,(R u69 Z330 69)⟩,⟨(R Z639 u5 5),Z1886,Z3806,(R Z639 u5 5)⟩,⟨(R Z940 u17 17),(R (R (R u107 Z2217 107) u111 111) u123 123),Z4040,(R Z940 u17 17)⟩,⟨(R u96 Z1216 96),(R (R Z2645 u119 119) u123 123),(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩,⟨⟨(R u1 Z420 1),(R u96 Z1529 96),Z3542,(R u1 Z420 1)⟩,⟨Z716,(R u98 Z1943 98),Z3875,Z716⟩,⟨(R u82 Z999 82),(R (R Z2323 u111 111) u125 125),Z4128,(R u82 Z999 82)⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2752 u119 119) u125 125),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R Z1363 u59 59),(R u62 (R u60 Z2966 60) 62),(R u69 (R u65 Z221 65) 69)⟩,⟨Z565,(R u98 Z1736 98),Z3641,Z565⟩,⟨Z777,(R (R Z2061 u112 112) u120 120),Z3922,Z777⟩,⟨(R u69 Z1069 69),(R (R Z2381 u112 112) u126 126),(R u69 Z1069 69),(R u69 Z1069 69)⟩⟩,⟨⟨Z288,(R u60 Z1404 60),Z3317,Z288⟩,⟨Z614,(R u98 Z1828 98),Z3760,Z614⟩,⟨(R u96 Z817 96),(R u98 Z2148 98),Z3964,(R u96 Z817 96)⟩,⟨Z1156,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1156,Z1156⟩⟩,⟨⟨(R u69 Z342 69),(R (R Z1496 u95 95) u125 125),Z3464,(R u69 Z342 69)⟩,⟨(R u69 Z652 69),(R u69 Z1893 69),Z3835,(R u69 Z652 69)⟩,⟨Z952,Z2223,Z4053,Z952⟩,⟨Z1235,(R u60 Z2656 60),Z1235,Z1235⟩⟩,⟨⟨Z471,(R u63 Z1566 63),Z3574,Z471⟩,⟨Z721,Z1962,Z3883,Z721⟩,⟨(R u82 Z1012 82),(R (R Z2328 u111 111) u125 125),(R (R Z4154 u56 56) u120 120),(R u82 Z1012 82)⟩,⟨Z1288,Z2789,Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z1369,(R (R (R Z3017 u114 114) u124 124) u126 126),(R u69 (R u65 Z231 65) 69)⟩,⟨Z594,(R (R Z1768 u33 33) u43 43),Z3684,Z594⟩,⟨(R u48 Z784 48),(R (R Z2086 u33 33) u43 43),Z3934,(R u48 Z784 48)⟩,⟨(R u82 Z1103 82),(R u63 Z2396 63),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨Z308,(R u96 Z1425 96),Z3323,Z308⟩,⟨Z618,(R u98 Z1838 98),Z3774,Z618⟩,⟨(R u82 Z907 82),(R u98 Z2157 98),Z3975,(R u82 Z907 82)⟩,⟨(R Z1178 u119 119),(R (R Z2615 u55 55) u59 59),(R Z1178 u119 119),(R Z1178 u119 119)⟩⟩,⟨⟨Z391,Z1500,Z3493,Z391⟩,⟨(R u69 Z659 69),(R u34 Z1906 34),Z3858,(R u69 Z659 69)⟩,⟨(R (R Z967 u67 67) u81 81),(R u107 Z2253 107),(R (R Z4061 u56 56) u120 120),(R (R Z967 u67 67) u81 81)⟩,⟨Z1247,(R (R (R Z2699 u114 114) u120 120) u124 124),Z1247,Z1247⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u63 Z1572 63),Z3581,(R (R Z510 u66 66) u73 73)⟩,⟨Z735,(R Z1984 u55 55),Z3895,Z735⟩,⟨Z1027,(R u62 (R u48 Z2332 48) 62),Z1027,Z1027⟩,⟨(R u82 Z1319 82),Z2912,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R u82 Z1331 82),(R (R Z2938 u59 59) u61 61),(R u1 Z101 1)⟩,⟨Z524,(R u128 (R u96 Z1648 96) 128),Z3596,Z524⟩,⟨Z751,(R (R Z2010 u111 111) u119 119),Z3906,Z751⟩,⟨(R u69 Z1052 69),(R u62 (R u48 Z2345 48) 62),(R u69 Z1052 69),(R u69 Z1052 69)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R (R Z1392 u95 95) u123 123),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u69 (R u65 Z239 65) 69)⟩,⟨Z604,Z1799,Z3733,Z604⟩,⟨Z804,(R (R Z2115 u73 73) u97 97),Z3945,Z804⟩,⟨Z1126,(R (R u48 Z2459 48) u64 64),Z1126,Z1126⟩⟩,⟨⟨Z320,Z1447,Z3337,Z320⟩,⟨Z630,Z1866,Z3799,Z630⟩,⟨Z926,(R u107 Z2200 107),(R (R Z4030 u56 56) u120 120),Z926⟩,⟨(R u96 Z1210 96),(R (R Z2641 u119 119) u123 123),(R u96 Z1210 96),(R u96 Z1210 96)⟩⟩,⟨⟨Z403,(R u62 Z1520 62),Z3524,Z403⟩,⟨Z703,(R u98 Z1937 98),Z3868,Z703⟩,⟨(R u18 Z985 18),(R Z2299 u61 61),(R (R Z4110 u56 56) u120 120),(R u18 Z985 18)⟩,⟨Z1265,(R (R Z2747 u119 119) u125 125),Z1265,Z1265⟩⟩⟩,⟨⟨⟨Z187,Z1346,(R (R Z2961 u123 123) u125 125),Z187⟩,⟨(R u107 Z548 107),(R u96 (R Z1653 u95 95) 96),Z3632,(R u107 Z548 107)⟩,⟨(R (R Z774 u95 95) u111 111),(R u48 Z2020 48),Z3915,(R (R Z774 u95 95) u111 111)⟩,⟨(R u69 Z1063 69),(R Z2377 u112 112),(R u69 Z1063 69),(R u69 Z1063 69)⟩⟩,⟨⟨(R u69 Z281 69),(R u60 Z1398 60),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u69 Z281 69)⟩,⟨Z611,(R u34 Z1813 34),Z3756,Z611⟩,⟨(R u96 Z811 96),(R u34 Z2128 34),Z3956,(R u96 Z811 96)⟩,⟨(R Z1153 u55 55),(R (R (R Z2511 u17 17) u33 33) u50 50),(R Z1153 u55 55),(R Z1153 u55 55)⟩⟩,⟨⟨Z335,(R Z1471 u61 61),Z3445,Z335⟩,⟨(R u69 Z646 69),(R u69 Z1887 69),Z3809,(R u69 Z646 69)⟩,⟨(R Z941 u17 17),(R (R (R u107 Z2219 107) u111 111) u123 123),Z4044,(R Z941 u17 17)⟩,⟨(R u96 Z1222 96),(R (R Z2646 u119 119) u123 123),(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨(R u1 Z421 1),(R u96 Z1538 96),Z3543,(R u1 Z421 1)⟩,⟨Z718,(R u98 Z1948 98),Z3880,Z718⟩,⟨(R u82 Z1000 82),(R Z2324 u111 111),(R (R Z4129 u56 56) u120 120),(R u82 Z1000 82)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2753,(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R Z1364 u59 59),(R u62 (R u60 Z2977 60) 62),(R u69 (R u65 Z225 65) 69)⟩,⟨Z588,(R u98 Z1739 98),Z3644,Z588⟩,⟨Z778,(R (R Z2062 u112 112) u120 120),Z3924,Z778⟩,⟨(R Z1071 u81 81),(R u63 (R u48 Z2385 48) 63),(R Z1071 u81 81),(R Z1071 u81 81)⟩⟩,⟨⟨Z300,(R Z1415 u32 32),Z3318,Z300⟩,⟨Z615,(R u98 Z1829 98),Z3762,Z615⟩,⟨(R u96 Z820 96),(R u98 Z2151 98),Z3965,(R u96 Z820 96)⟩,⟨Z1161,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1161,Z1161⟩⟩,⟨⟨Z346,(R (R Z1497 u95 95) u125 125),Z3465,Z346⟩,⟨(R u69 Z653 69),(R u69 Z1894 69),Z3837,(R u69 Z653 69)⟩,⟨Z961,(R u60 (R u48 Z2235 48) 60),Z4055,Z961⟩,⟨Z1236,(R (R Z2670 u50 50) u56 56),Z1236,Z1236⟩⟩,⟨⟨Z497,(R u63 Z1568 63),Z3575,Z497⟩,⟨Z722,(R Z1979 u55 55),Z3884,Z722⟩,⟨Z1021,Z2329,(R (R Z4158 u56 56) u120 120),Z1021⟩,⟨(R u18 Z1290 18),(R (R (R Z2800 u114 114) u120 120) u126 126),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z1370,(R u60 Z3086 60),(R u69 (R u65 Z232 65) 69)⟩,⟨Z595,(R u107 Z1777 107),Z3686,Z595⟩,⟨(R u48 Z786 48),(R u107 Z2091 107),Z3935,(R u48 Z786 48)⟩,⟨(R u82 Z1107 82),(R u63 Z2398 63),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨Z309,(R u96 Z1426 96),Z3325,Z309⟩,⟨Z621,(R u98 Z1839 98),Z3784,Z621⟩,⟨(R u82 Z910 82),(R u98 Z2158 98),Z3976,(R u82 Z910 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2616 u55 55) u59 59),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z398,(R u62 Z1507 62),Z3495,Z398⟩,⟨(R u69 Z664 69),(R u34 Z1916 34),Z3859,(R u69 Z664 69)⟩,⟨(R (R Z969 u67 67) u81 81),(R u107 Z2258 107),Z4062,(R (R Z969 u67 67) u81 81)⟩,⟨Z1248,Z2700,Z1248,Z1248⟩⟩,⟨⟨Z512,(R u63 Z1573 63),Z3585,Z512⟩,⟨Z747,(R (R Z2005 u111 111) u119 119),Z3896,Z747⟩,⟨Z1038,(R u48 Z2333 48),Z1038,Z1038⟩,⟨(R u82 Z1322 82),Z2932,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
