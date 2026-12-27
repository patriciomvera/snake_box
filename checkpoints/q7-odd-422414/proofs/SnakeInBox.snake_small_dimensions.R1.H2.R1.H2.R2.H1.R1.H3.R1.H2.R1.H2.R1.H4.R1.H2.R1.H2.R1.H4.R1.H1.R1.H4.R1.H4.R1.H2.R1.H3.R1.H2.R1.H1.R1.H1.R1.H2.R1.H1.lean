import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2259379 : Store4 := (node (node (node (node (node (lf 90119) (lf 16443154611) (lf 9298167940976408625308) (lf 3318163)) (node (lf 113809185431687) (lf 1468229558448218118) (lf 1630362445917470794) (lf 128652524994576)) (node (lf 6107144219) (lf 12322848423038629232654) (lf 68727597867123) (lf 6107144219)) (node (lf 15637749927) (lf 16443416725) (lf 3350935) (lf 15637749927))) (node (node (lf 11208417415) (lf 8120639541) (lf 123709823778976) (lf 3359083)) (node (lf 7674638256168252833928) (lf 15638012103) (lf 68726792478765) (lf 1785946)) (node (lf 121508719730843) (lf 62128917192777) (lf 139104664330421) (lf 121508719730843)) (node (lf 7315267629) (lf 1794139) (lf 3309861) (lf 7315267629))) (node (node (lf 5033517067) (lf 172626681348122) (lf 1612345848116068390) (lf 3359091)) (node (lf 14161436819) (lf 113813212455051) (lf 1135037413930401964) (lf 126458467762266)) (node (lf 10805813401) (lf 123709085524113) (lf 136905574121656) (lf 10805813401)) (node (lf 166029074677774) (lf 120410617757850) (lf 3359035) (lf 166029074677774))) (node (node (lf 112709673787531) (lf 1135011022027194524) (lf 136905372803303) (lf 3375485)) (node (lf 48929945346057) (lf 7315529805) (lf 132506990543024) (lf 138554169589866)) (node (lf 6912548903) (lf 133605361361107) (lf 1139544861982818492) (lf 6912548903)) (node (lf 7717953587) (lf 123709890977949) (lf 3162443) (lf 7717953587)))) (node (node (node (lf 1204359) (lf 12685058197) (lf 1843297) (lf 3473761)) (node (lf 113259295359110) (lf 15503794375) (lf 130307900334283) (lf 1245208)) (node (lf 120407060603027) (lf 936862535504150670) (lf 13724918087124272185396) (lf 120407060603027)) (node (lf 15637749897) (lf 14094483606) (lf 3547567) (lf 15637749897))) (node (node (lf 84122371432583) (lf 12416622745) (lf 194620672491619) (lf 3506539)) (node (lf 3422773267) (lf 15638012041) (lf 13429788191944845393964) (lf 1966192)) (node (lf 6936696433977169445004) (lf 132505178595533) (lf 1135041812513849524) (lf 6936696433977169445004)) (node (lf 11611234445) (lf 12765570287955625000986) (lf 3408175) (lf 11611234445))) (node (node (lf 13624254603) (lf 4094009373) (lf 127558852821158) (lf 3277173)) (node (lf 99516339658901) (lf 129207314800843) (lf 62129722695729) (lf 138553095848026)) (node (lf 15100813469) (lf 8855378520966094717072) (lf 68727329366109) (lf 15100813469)) (node (lf 7583703057) (lf 68725987057755) (lf 3522875) (lf 7583703057))) (node (node (lf 112710479126669) (lf 1515697) (lf 136904835915945) (lf 3539325)) (node (lf 101715094462613) (lf 15906480331) (lf 64329148424243) (lf 101715094462613)) (node (lf 11275657350) (lf 133605361344659) (lf 8658067569) (lf 11275657350)) (node (lf 133602810945683) (lf 121510733389981) (lf 3408207) (lf 133602810945683)))) (node (node (node (lf 4764852231) (lf 3825623079) (lf 106390194929471084095537232) (lf 3309923)) (node (lf 82209907429036952849072136) (lf 15503777927) (lf 1062978719843958954) (lf 119857237147676)) (node (lf 119857237680266) (lf 1712209) (lf 136905641320661) (lf 119857237680266)) (node (lf 7181017131) (lf 14094483606) (lf 3490065) (lf 7181017131))) (node (node (lf 110511187435657) (lf 16711622825) (lf 15705358563) (lf 3342701)) (node (lf 10403094675) (lf 58829174317131) (lf 132507057873069) (lf 119860592590926)) (node (lf 8117414155484147122316) (lf 114912858284177) (lf 66528306077753) (lf 8117414155484147122316)) (node (lf 15906349229) (lf 121510733439131) (lf 3522863) (lf 15906349229))) (node (node (lf 11476885643) (lf 11658900734476825231388) (lf 127008761233574) (lf 3375481)) (node (lf 1237015) (lf 981897982156300426) (lf 13577380161132188794928) (lf 136354475212896)) (node (lf 15100813457) (lf 1728595) (lf 14020102025498824769596) (lf 15100813457)) (node (lf 11879686289) (lf 68725987057741) (lf 3178821) (lf 11879686289))) (node (node (lf 1171471) (lf 103366442483872) (lf 132506789159081) (lf 3441023)) (node (lf 6789122479188201341064) (lf 14027432077) (lf 1666395090623021106) (lf 6789122479188201341064)) (node (lf 3825606697) (lf 6241853525) (lf 8657969249) (lf 3825606697)) (node (lf 1482805) (lf 139103322218701) (lf 3162451) (lf 1482805)))) (node (node (node (lf 13355786375) (lf 170428060712982) (lf 106390194929469984315408416) (lf 3424615)) (node (lf 7674566190327676371080) (lf 7047028807) (lf 1941613) (lf 131951865233436)) (node (lf 51131384569883) (lf 53331750412305) (lf 134706483601589) (lf 51131384569883)) (node (lf 11544125578) (lf 53332287234073) (lf 3293467) (lf 11544125578))) (node (node (lf 1138699) (lf 3422904347) (lf 57731273482279) (lf 3441009)) (node (lf 12013723795) (lf 12175328513094859710474) (lf 139104396091565) (lf 131955220676686)) (node (lf 53328528777241) (lf 132506252353741) (lf 13872528070710125068344) (lf 53328528777241)) (node (lf 2886000655) (lf 990912328639266970) (lf 3408183) (lf 2886000655))) (node (node (lf 15944059559947) (lf 16980091053) (lf 66527500754985) (lf 3473785)) (node (lf 10268893319) (lf 5436448843) (lf 132507057660081) (lf 136354877866086)) (node (lf 1482925) (lf 1522279351851835410) (lf 139104597410012) (lf 1482925)) (node (lf 16174686353) (lf 105181121517887267174711324) (lf 3293509) (lf 16174686353))) (node (node (lf 5301723147) (lf 1745101) (lf 1117020816129196200) (lf 1179664)) (node (lf 828750302635262088) (lf 44535523139655) (lf 134156727763122) (lf 828750302635262088)) (node (lf 89464347826477860678582280) (lf 16443416787) (lf 3219847) (lf 89464347826477860678582280)) (node (lf 7852204085) (lf 139103053652125) (lf 3473755) (lf 7852204085))))) (node (node (node (node (lf 155659) (lf 12685090997) (lf 6510338139) (lf 3375457)) (node (lf 79174434898054) (lf 13893181639) (lf 1630362445917470762) (lf 131951059927056)) (node (lf 6107127827) (lf 114912858300615) (lf 66528306159669) (lf 6107127827)) (node (lf 11879653513) (lf 1098999269653364884) (lf 3449251) (lf 11879653513))) (node (node (lf 13355901063) (lf 3825541145) (lf 15101198496) (lf 3391851)) (node (lf 1204243) (lf 13490512009) (lf 68727060930637) (lf 1835104)) (node (lf 103914386137229) (lf 53331750363153) (lf 1135043461982863572) (lf 103914386137229)) (node (lf 7315365933) (lf 51133398278171) (lf 3326245) (lf 7315365933))) (node (node (lf 9597722763) (lf 1548349) (lf 1612345298024710182) (lf 3391859)) (node (lf 29139004497941) (lf 129207314784459) (lf 1135039063399170220) (lf 128657491050586)) (node (lf 123705863938201) (lf 132505178546321) (lf 16712106168) (lf 123705863938201)) (node (lf 1450033) (lf 1810525) (lf 3440955) (lf 1450033))) (node (node (lf 95118293049483) (lf 1548473) (lf 132506789404873) (lf 3391869)) (node (lf 48932092846103) (lf 7315628109) (lf 132506722107568) (lf 136355548954736)) (node (lf 319495) (lf 16309248211) (lf 1056863) (lf 319495)) (node (lf 63225475784723) (lf 139103053766869) (lf 3195211) (lf 63225475784723)))) (node (node (node (lf 1204363) (lf 16443220149) (lf 53332555800657) (lf 3490145)) (node (lf 1187857) (lf 13490512007) (lf 130307900334251) (lf 119856968712216)) (node (lf 120407060603019) (lf 114363102478478) (lf 13724936101522781667380) (lf 120407060603019)) (node (lf 8560118009301034123400) (lf 1720470) (lf 3383707) (lf 8560118009301034123400))) (node (node (lf 92919001325703) (lf 16711622837) (lf 194621209362531) (lf 3178861)) (node (lf 5570256915) (lf 1044949476249747592) (lf 13429788193594314162220) (lf 1982578)) (node (lf 8117288054694580748428) (lf 114912858316945) (lf 1135043461982617780) (lf 8117288054694580748428)) (node (lf 15906218155) (lf 12765570287955624935450) (lf 3440943) (lf 15906218155))) (node (node (lf 10403045515) (lf 8389107757) (lf 1044962122311188646) (lf 3309941)) (node (lf 117108525703317) (lf 120410416439435) (lf 62129722499121) (lf 126458870415456)) (node (lf 10805780625) (lf 8855446076609906966672) (lf 68727329366077) (lf 10805780625)) (node (lf 62125695672337) (lf 53332555816989) (lf 3244349) (lf 62125695672337))) (node (node (lf 112711552966797) (lf 1515681) (lf 128108608430249) (lf 3359103)) (node (lf 101715631349911) (lf 13758980237) (lf 1666395641519816786) (lf 101715631349911)) (node (lf 15436406918) (lf 1089990970819895442) (lf 8658067553) (lf 15436406918)) (node (lf 12081062034) (lf 139103053766813) (lf 3457359) (lf 12081062034)))) (node (node (node (lf 9597689991) (lf 3422871575) (lf 106390194929471084095537184) (lf 3342691)) (node (lf 97317584773263) (lf 1035941177416278150) (lf 129758144315562) (lf 123155772080156)) (node (lf 119857170497674) (lf 53331750412365) (lf 136905641320629) (lf 119857170497674)) (node (lf 352267) (lf 66526963769429) (lf 3522833) (lf 352267))) (node (node (lf 110512261243017) (lf 16711622809) (lf 16242229475) (lf 3285391)) (node (lf 12013707411) (lf 58829979639883) (lf 139104127639757) (lf 123159127523406)) (node (lf 8117414157133615890572) (lf 132506252353743) (lf 66528305946681) (lf 8117414157133615890572)) (node (lf 15906218125) (lf 121510733373595) (lf 3211569) (lf 15906218125))) (node (node (lf 13624369291) (lf 12685058205) (lf 1908841) (lf 3408249)) (node (lf 1677910035) (lf 1053955576194228362) (lf 13577380161131920359472) (lf 138553498501216)) (node (lf 160532187676712) (lf 63228026200147) (lf 14020102025498287898684) (lf 160532187676712)) (node (lf 16174686381) (lf 53332555702301) (lf 3195205) (lf 16174686381))) (node (node (lf 1140973579) (lf 178126521466952) (lf 136904835670185) (lf 3473791)) (node (lf 720660063086346376) (lf 15906611405) (lf 134706483716307) (lf 720660063086346376)) (node (lf 7046832169) (lf 7852466261) (lf 3162371) (lf 7046832169)) (node (lf 3825639475) (lf 123709890863261) (lf 3211609) (lf 3825639475)))) (node (node (node (lf 10134610055) (lf 170427658059798) (lf 123709890896033) (lf 3457383)) (node (lf 7674638247921714299016) (lf 5973352521) (lf 68727060930667) (lf 136349911810076)) (node (lf 33537319477269) (lf 62127843434513) (lf 139104933028053) (lf 33537319477269)) (node (lf 15704883371) (lf 66526963769369) (lf 3178789) (lf 15704883371))) (node (node (lf 1812062219) (lf 172627352502314) (lf 56631493189671) (lf 3457393)) (node (lf 14161207443) (lf 12175328519691929477130) (lf 132507057627309) (lf 136353267253326)) (node (lf 53328528777233) (lf 123709085556881) (lf 13872528070709319761976) (lf 53328528777233)) (node (lf 166029477363750) (lf 120960977617050) (lf 3424567) (lf 166029477363750))) (node (node (lf 24740957921293) (lf 16980091037) (lf 66528037642313) (lf 3539321)) (node (lf 83573018345606) (lf 6241755211) (lf 132506789224625) (lf 138553901154406)) (node (lf 12081004712) (lf 14698586323) (lf 139104597409980) (lf 12081004712)) (node (lf 1080961228892078224) (lf 123709890978005) (lf 3342661) (lf 1080961228892078224))) (node (node (lf 5301723143) (lf 14228750536) (lf 1117024664621220008) (lf 113259361976336)) (node (lf 1269787) (lf 12322848423588720623686) (lf 1099011914909499570) (lf 1269787)) (node (lf 11879653543) (lf 14295916693) (lf 3227907) (lf 11879653543)) (node (lf 93091568025198314593337364) (lf 9298167940976811344076) (lf 3490139) (lf 93091568025198314593337364))))) (node (node (node (node (lf 141838208024582) (lf 12416622741) (lf 6510338127) (lf 3408225)) (node (lf 113259362508938) (lf 127007486189767) (lf 1630362445917274154) (lf 136349106503696)) (node (lf 6107127819) (lf 113813078204559) (lf 68727597867093) (lf 6107127819)) (node (lf 15637815465) (lf 14161600663) (lf 3482023) (lf 15637815465))) (node (node (lf 13356032135) (lf 8120639529) (lf 1859683) (lf 3441003)) (node (lf 1812127763) (lf 15638077641) (lf 68727060930605) (lf 1884262)) (node (lf 121506572181645) (lf 62128917192721) (lf 1135043461982863540) (lf 121506572181645)) (node (lf 11879686315) (lf 51133398212635) (lf 3375401) (lf 11879686315))) (node (node (lf 10403029131) (lf 4094074909) (lf 128108608643271) (lf 3424627)) (node (lf 86321931657363) (lf 120410282221707) (lf 1974385) (lf 131956025983066)) (node (lf 10805813393) (lf 132506252353681) (lf 16712007864) (lf 10805813393)) (node (lf 7583703085) (lf 53332555817045) (lf 3473723) (lf 7583703085))) (node (node (lf 112710479093899) (lf 1548465) (lf 132506789404841) (lf 3416479)) (node (lf 48932092846089) (lf 14027432139) (lf 1085497268139327664) (lf 138554572243056)) (node (lf 843815) (lf 14698569875) (lf 25636634718) (lf 843815)) (node (lf 417811) (lf 121510733455517) (lf 3293515) (lf 417811)))) (node (node (node (lf 9799024774) (lf 16443154581) (lf 53332555800609) (lf 3514795)) (node (lf 44533509398543) (lf 15503843527) (lf 129758144512202) (lf 1277980)) (node (lf 85772310036618) (lf 114363102445710) (lf 13724936103172250435636) (lf 85772310036618)) (node (lf 1400875) (lf 14094483606) (lf 3211535) (lf 1400875))) (node (node (lf 110511187370119) (lf 136901614280857) (lf 194621209395299) (lf 3244397)) (node (lf 82814444134824463330082835) (lf 1663051) (lf 139104396091627) (lf 2031736)) (node (lf 8117414157133615939732) (lf 123709085573321) (lf 2039929) (lf 8117414157133615939732)) (node (lf 11879686285) (lf 12765570287405265141786) (lf 3457327) (lf 11879686285))) (node (node (lf 11476787339) (lf 8389107741) (lf 1044962122311188646) (lf 3342709)) (node (lf 954862087250813074) (lf 129206509461643) (lf 13577380161132188991568) (lf 128657893703776)) (node (lf 123705863905425) (lf 8855446076609906933904) (lf 14020102025498824900700) (lf 123705863905425)) (node (lf 62125695639569) (lf 68725718605853) (lf 3350935) (lf 62125695639569))) (node (node (lf 918828891648401546) (lf 1450145) (lf 136905372803273) (lf 3383707)) (node (lf 101715094462601) (lf 14832771277) (lf 1666395641519816754) (lf 101715094462601)) (node (lf 3288670247) (lf 5973385299) (lf 8658034801) (lf 3288670247)) (node (lf 16241819827) (lf 139103322218709) (lf 3490127) (lf 16241819827)))) (node (node (node (lf 10134560903) (lf 170428060811302) (lf 106390194929471084095471648) (lf 3359079)) (node (lf 114910844559497) (lf 1646665) (lf 1062978719843958954) (lf 126454307012636)) (node (lf 1286173) (lf 53331750412361) (lf 139104664576213) (lf 1286173)) (node (lf 876587) (lf 53332287332377) (lf 3490067) (lf 876587))) (node (node (lf 900812294115631238) (lf 4094058523) (lf 16242262243) (lf 3375473)) (node (lf 14161191059) (lf 50033081278475) (lf 139104127639725) (lf 126457662455886)) (node (lf 1318945) (lf 123709085573265) (lf 13872528070710125199448) (lf 1318945)) (node (lf 8707709976289488486540) (lf 120410684874907) (lf 3309873) (lf 8707709976289488486540))) (node (node (lf 13624500363) (lf 16980091061) (lf 66528037642343) (lf 3424633)) (node (lf 1252013892092182534) (lf 1053962173263995018) (lf 132507057856721) (lf 128658296356966)) (node (lf 1417385) (lf 63227623530515) (lf 139104664527069) (lf 1417385)) (node (lf 11879653521) (lf 68725987057693) (lf 3227973) (lf 11879653521))) (node (node (lf 43431850270727) (lf 1679561) (lf 1117024664621465768) (lf 3506559)) (node (lf 828750302635278484) (lf 8707854109071898132620) (lf 134156727894226) (lf 828750302635278484)) (node (lf 7046897705) (lf 7852499029) (lf 3187075) (lf 7046897705)) (node (lf 7852171315) (lf 139103322218653) (lf 3359067) (lf 7852171315)))) (node (node (node (lf 11208351879) (lf 1515577) (lf 15101296848) (lf 3539303)) (node (lf 7674638256168252850316) (lf 7047159881) (lf 62129722712141) (lf 138548935098396)) (node (lf 103914654638235) (lf 62128917192781) (lf 139104933028021) (lf 103914654638235)) (node (lf 15704875146) (lf 66526426767385) (lf 3195173) (lf 15704875146))) (node (node (lf 5033287691) (lf 172627352502298) (lf 1612345848116297798) (lf 3482023)) (node (lf 12013756563) (lf 120410416455883) (lf 139104127393965) (lf 138552290541646)) (node (lf 53328528744465) (lf 132505178579089) (lf 136905641238713) (lf 53328528744465)) (node (lf 166029477363726) (lf 120960977551514) (lf 3473719) (lf 166029477363726))) (node (node (lf 86321394720907) (lf 139100905971869) (lf 66528037642281) (lf 3187075)) (node (lf 31338296188951) (lf 7315497035) (lf 132506990739664) (lf 131957099724906)) (node (lf 1368103) (lf 16309199059) (lf 139104597278908) (lf 1368103)) (node (lf 1466419) (lf 123709890977997) (lf 3162439) (lf 1466419))) (node (node (lf 9961593089371192508422) (lf 1630279) (lf 1925227) (lf 119856431841296)) (node (lf 1946378259) (lf 12322848423588720623630) (lf 133605831098546) (lf 1946378259)) (node (lf 12416524455) (lf 16443482325) (lf 3293443) (lf 12416524455)) (node (lf 12416622771) (lf 8265136760400524181660) (lf 3539291) (lf 12416622771))))) (node (node (node (node (lf 1138823) (lf 16443187381) (lf 6376087631) (lf 3440993)) (node (lf 113259362508934) (lf 113812943986823) (lf 1630361895557480490) (lf 138548129792016)) (node (lf 10404368996933625331722) (lf 114363102478534) (lf 68727597867061) (lf 10404368996933625331722)) (node (lf 15637881001) (lf 1720518) (lf 3514795) (lf 15637881001))) (node (node (lf 13745036271623) (lf 8120639513) (lf 63229100089443) (lf 3457387)) (node (lf 5570224147) (lf 14027399305) (lf 13429734148749316948012) (lf 1917034)) (node (lf 121508719730837) (lf 123709085573325) (lf 1117027414004367540) (lf 121508719730837)) (node (lf 12684992683) (lf 12765570287955625001034) (lf 3359023) (lf 12684992683))) (node (node (lf 11476770955) (lf 8389107765) (lf 127558852821190) (lf 3539315)) (node (lf 117108257235091) (lf 129206375243915) (lf 70926084186217) (lf 136354072559706)) (node (lf 123705863938193) (lf 8265082710607389065360) (lf 2072701) (lf 123705863938193)) (node (lf 7583703081) (lf 53332555817037) (lf 3506491) (lf 7583703081))) (node (node (lf 95118293082253) (lf 1548449) (lf 136904835915977) (lf 3441021)) (node (lf 84122774184073) (lf 14832738507) (lf 1990771) (lf 138555109113976)) (node (lf 6912532487) (lf 16309182611) (lf 8658067577) (lf 6912532487)) (node (lf 942131) (lf 139103053766861) (lf 3359055) (lf 942131)))) (node (node (node (lf 1543626759) (lf 9002857885867424759956) (lf 53332287299617) (lf 3162467)) (node (lf 82209907429036952849072140) (lf 13893165191) (lf 129758144512170) (lf 113260167282716)) (node (lf 119857237680274) (lf 113813011087502) (lf 139104933028083) (lf 119857237680274)) (node (lf 368683) (lf 1622166) (lf 3244303) (lf 368683))) (node (node (lf 92919001391241) (lf 12416524441) (lf 133606435250403) (lf 3309933)) (node (lf 10134659219) (lf 50033081294923) (lf 132507057873101) (lf 2064508)) (node (lf 8117414157133615939724) (lf 132505178595529) (lf 66528306077785) (lf 8117414157133615939724)) (node (lf 15906250925) (lf 121510733439179) (lf 3506479) (lf 15906250925))) (node (node (lf 13624270987) (lf 68723570810909) (lf 127558852591782) (lf 3252619)) (node (lf 954862087519248530) (lf 129207314768011) (lf 13577380161132188991536) (lf 131956428636256)) (node (lf 15100813465) (lf 8855446076609772716176) (lf 14020102025498824900668) (lf 15100813465)) (node (lf 11216124826914660876304) (lf 68725987057749) (lf 3547567) (lf 11216124826914660876304))) (node (node (lf 918828892453707914) (lf 12416589985) (lf 136905372803241) (lf 3408255)) (node (lf 101715094446217) (lf 15906513101) (lf 1666395641519685682) (lf 101715094446217)) (node (lf 3825541159) (lf 7852433491) (lf 8658034785) (lf 3825541159)) (node (lf 16241811602) (lf 123709890928797) (lf 3539279) (lf 16241811602)))) (node (node (node (lf 11208302727) (lf 170428060811286) (lf 106390194929471083827036192) (lf 3408231)) (node (lf 6493974569610265067656) (lf 5973286983) (lf 129207784521898) (lf 128653330300956)) (node (lf 33537319477275) (lf 62128917192783) (lf 139104664576181) (lf 33537319477275)) (node (lf 129204227498123) (lf 66526963769417) (lf 3293463) (lf 129204227498123))) (node (node (lf 900812294652502150) (lf 4093992987) (lf 1892455) (lf 3408241)) (node (lf 10403111059) (lf 58829979607051) (lf 139104396091597) (lf 128656685744206)) (node (lf 18143888220177) (lf 132505178595473) (lf 13872528070710125199416) (lf 18143888220177)) (node (lf 3288686631) (lf 120960977617098) (lf 3391797) (lf 3288686631))) (node (node (lf 7453250302387237781643) (lf 12684992669) (lf 62129454243913) (lf 3449251)) (node (lf 10268893331) (lf 1679437) (lf 132507057856689) (lf 131956831289446)) (node (lf 1482921) (lf 63228026183699) (lf 139104664527037) (lf 1482921)) (node (lf 16174686377) (lf 68725718556701) (lf 3260741) (lf 16174686377))) (node (node (lf 5301739535) (lf 1745097) (lf 1080992019110232232) (lf 3539327)) (node (lf 828750302635278472) (lf 1695823) (lf 134156727894194) (lf 828750302635278472)) (node (lf 7046766601) (lf 14832804051) (lf 3195139) (lf 7046766601)) (node (lf 4094107701) (lf 139103053717661) (lf 3391835) (lf 4094107701)))) (node (node (node (lf 13355835527) (lf 3825639449) (lf 15101296800) (lf 3309929)) (node (lf 7674638256168252850312) (lf 14027399367) (lf 62129722712109) (lf 1687630)) (node (lf 121506572230805) (lf 53331750395921) (lf 136905641074869) (lf 121506572230805)) (node (lf 4094042157) (lf 12691900403601361141784) (lf 3227941) (lf 4094042157))) (node (node (lf 5033385995) (lf 172627352436762) (lf 1612345848116297766) (lf 3539313)) (node (lf 14161240211) (lf 129206509478091) (lf 1080994218401956012) (lf 123159932829786)) (node (lf 88521223381137) (lf 132506252353737) (lf 16712106216) (lf 88521223381137)) (node (lf 166029477330958) (lf 990912328639266970) (lf 3522871) (lf 166029477330958))) (node (node (lf 95117487743115) (lf 139100905906333) (lf 13282196226605859799080) (lf 3219847)) (node (lf 48930482233367) (lf 6241787981) (lf 132506990739632) (lf 136355146301546)) (node (lf 335911) (lf 14295916691) (lf 139104060407996) (lf 335911)) (node (lf 434227) (lf 139103322218715) (lf 3211591) (lf 434227))) (node (node (lf 113809185431691) (lf 56630151012359) (lf 59930564976683) (lf 123154966773776)) (node (lf 1946378251) (lf 12322848423588720590862) (lf 2007157) (lf 1946378251)) (node (lf 11342766217) (lf 14832803989) (lf 3326211) (lf 11342766217)) (node (lf 12685058227) (lf 9298154428528259072156) (lf 3244381) (lf 12685058227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbea374c363070d 0xc2a375c317080a 0xe1a376c30f053e 0x19b430a46ef84fa) (w 0x1bce32b85aa8de3 0x13404146f58c32 0x1be6195830a8def 0x111a37dc6570ca9)) (q (w 0x19b42d346fd885e 0x195432b86068b4f 0x115429a4607882e 0x162c33585648cab) (w 0x19ae336866a8dff 0x105c380c5650c06 0x170633685c08e07 0x1c1635483250cf1))) (q (q (w 0x54c2ec86010b41 0x161430d470784e6 0x19ae33586508e13 0xb241db470b8aca) (w 0x1c3e0c0847a8e1b 0xc32388c363076d 0x19b431a47138036 0xcac198827a8e2b)) (q (w 0x1754327862c8e2f 0x1642254c2730952 0x5940dd45918c1a 0x1c6e2d386348e33) (w 0xe3a33ac6750ac9 0x100c350471d81b2 0x6540de471f8d46 0x1c8e103852a8e43)))) (q (q (q (w 0x159c28382470a9d 0x71c22e84ce8e4b 0x1ca614f838e8e4f 0x185626687150c29) (w 0xa4c38ac32904f5 0x7f40f5472b853e 0x1cbe25684dc8e5b 0x107a398c25b025d)) (q (w 0x143c27c4733829e 0x198c33286048e6b 0x1cde19984228c0b 0xe7e2bc85f3073d) (w 0x1aba2bcc58b0cc1 0x1834305458b84b6 0x17ae31e85ea8be7 0x17b2305c33f0845))) (q (q (w 0x1ce62d785ed8c1a 0x17d22c1c5830b75 0x1cee30185f58cda 0x161e2fd85870b8d) (w 0x176a2e3c5f50cc1 0x17d62d182730b02 0xfb439ec32d04f5 0x1cfe20f842307e2)) (q (w 0x1cf23a0c28d060d 0x19c42b2473d87ba 0xfc41f6827a8ce3 0xf9c15e83bc8e87) (w 0x1d1e1ef841e8e8b 0x43a3a4c5850b59 0x9ea087c1110016 0x18f43394111864e))))) (q (q (q (q (w 0x6fc2d6c5650b5a 0x16c62c485b08e97 0x198a3a6c3e704f5 0x1744139474f8cca) (w 0x54c2c085a28ea3 0x168e16583bc8b03 0x13da3a9c50f0a85 0x19b42f347558a1e)) (q (w 0x17de33285f68bcf 0xc323abc5670d5d 0xcfc3a147598506 0x1d76287853e8eb7) (w 0x1d7e2b585670da1 0x1d86351856f0d59 0x1b462b685710da1 0x16ea3b1c4b709c1))) (q (q (w 0xe7c2e945bb8de6 0x49c067439f84e6 0x20a379c20906fe 0x1d961868307009e) (w 0x11023b3c2cb076d 0x109c353476988aa 0x1b323b6c6ab0ed7 0xfa4095476f884e)) (q (w 0x1b2c2b786d88ee3 0x1dd639584e28ee7 0x138a1afc35f0715 0x11e23bbc17b0302) (w 0x1de627084df054a 0x1b44367856f0dc5 0x1dee2c2863a8da3 0x1df602984930869)))) (q (q (q (w 0x1a4c36983cd0d7d 0x1e0617784c28eff 0xd3e13b8279069d 0x1944310c66d0c41) (w 0x9340ca823e8f07 0x1e1e32b86448f0b 0x13404b47898b86 0x19b4320478b808e)) (q (w 0x1e361ad83888cdb 0x9ea3c7c66d0c69 0x19942dc479186b6 0x15e432047938c86) (w 0x93427685510af3 0xc32320c56303ce 0x1d3c32947958622 0x702329c5370a9a))) (q (q (w 0x19742b947978b76 0x54c002859b0f33 0x1e761cd85388f37 0x190a3cfc5010d59) (w 0x70c27047a18cca 0x1e960ca81c08f47 0x123cfc79f0d5d 0xc322b9c5750ae6)) (q (w 0x140427745758046 0x1ea633285a88f4f 0x17223d5c32f04f5 0x9342a845898b12) (w 0x1e722e4c56307aa 0x594221479d844e 0x1ebe2e086608f5b 0x16142de47b1847a)))))) (q (q (q (q (q (w 0x14402984968b0b 0x1ed6164830e8f67 0x125a3dbc79309dd 0x134a3dcc04d009e) (w 0x158c3ddc3250392 0x1efe22a853a8f7b 0x1a7a3e0c4ad091d 0xb243e1c6a3080a)) (q (w 0x13fc2ac47c58e3e 0x1f26121855c8f8f 0x1d323e5c4ad0ab1 0x1f361db874d87c6) (w 0xaaa1c4c0d70711 0x1ea432147cf88a6 0x13ac24c87c68c87 0x1f4e27f855c8fa3))) (q (q (w 0x17143eac63d0c4d 0x16162c2861a8faf 0x8f230dc443042a 0x65424247d983ce) (w 0x1f7633286228fb7 0x1f5c24147df8b72 0xcbc18647d7847e 0x1f8e26c84be8fc3)) (q (w 0x18923f2c4990abd 0x13ac24386450cae 0x1f9e2c4823a8c8b 0x6f23f4c46309b9) (w 0x7243de871b8e36 0x112e0ae844a8fd7 0x157a311c7a90c45 0x19742f847a986fa)))) (q (q (q (w 0x19742f045f18ba2 0x1cf61ed873c8bc3 0x10723f6c41f0846 0xb241e047ef8666) (w 0x1efe2b187be8fe3 0xe3a3f9c49b0aa5 0xd8c1e047f58506 0x1fe624d84d08fef)) (q (w 0xc3a30cc6570c31 0xf741de4657851a 0x1ff6025830a8ff7 0xeda3ffc3dd04f5) (w 0xa0c183480187ba 0x201605b838a9007 0x11e2403c365070d 0x202626e84e1030a))) (q (q (w 0x6ea405c28f0721 0x9ea2ddc2190b76 0x81c294480d86ee 0xe2a103c53f0a8a) (w 0xf6c3ff480f817e 0x204618183868fff 0x8623e8c7d10901 0x205622088138b0a)) (q (w 0x11da40bc4530a89 0x206629f8543030e 0x44240dc7d50909 0x6ac3c04111865a) (w 0xc1a40ec48d092e 0x1e642e8481f8666 0x1e6a2e8c273000a 0x4a23ccc1df03ca))))) (q (q (q (q (w 0x9ea410c06304ae 0xa9413d4823867e 0x209e0ca87d6904b 0x20a621182ed083d) (w 0xe2a415c4530a81 0xdf427a482d86c6 0x20c61b083bb105f 0x1572419c2c9060d)) (q (w 0x61c2a1483587be 0x19ac29c48378a7e 0x19ae28085398aca 0x19ba41cc7010825) (w 0x15941d3883b8bee 0x100c2b583c9107b 0xabc15a85d0907f 0xa9414f844e855f))) (q (q (w 0x17460d88558856b 0xeec1db805305a5 0x210617984c085a7 0x1202421c1d709bd) (w 0xa8c01b48458936 0x118427148478032 0x208e19c88229093 0x138c26e81af1081)) (q (w 0x189c31e85f89083 0x189e1598487074e 0x11541cd86070a75 0x27400980368c0f) (w 0xa341c840138142 0x21361e483aa9097 0x104a3fec0530ff9 0x1232427c3a90e76)))) (q (q (q (w 0xc8426648518966 0xdcc2fa445788ae 0x77427c45f582a6 0xc5c266485389fe) (w 0x215e18a841690ab 0x20e242cc66f0ac9 0xf2441c485b87aa 0x198c332866e90bb)) (q (w 0x1534337c5650cc7 0x176e2ed827290bf 0x19d2430c6610a9d 0x1cfa431c5fb0c1a) (w 0x19cc2b24865829e 0x108a31ec63d0ce7 0x185421e4867829e 0x21a626a853e8c2b))) (q (q (w 0x198e2b286630aa5 0x904435c5890ced 0xa4c1c3486d8aca 0x16fe2e785be90df) (w 0x21c62b282170cee 0xe2a331c24d0cc5 0xc1a439c3870046 0xc3a43ac30b003e)) (q (w 0x202e405828f0036 0x21d243bc24d0479 0x21cc43748798666 0x21ee385865490df) (w 0x21f617782f30839 0x133431dc63d0c75 0x21fe177841c8c7b 0x1512440c4550879))))))) (q (q (q (q (q (q (w 0x220e234844902fa 0x10422eac5d504e5 0x1142442c3170e02 0x14fa387c4470e1e) (w 0x143c2ac488788c2 0x200616188009113 0x14aa2ecc5d904e5 0x222e27a84fd0402)) (q (w 0x12a2385c70b0a75 0x17c413944a98342 0x17ee30685fa8be3 0xb42435c86b0ac9) (w 0x2236247848d00aa 0x1562435c86b0479 0x224628a888f87da 0x20ee2b2883b0751))) (q (q (w 0x137a449c3db0e19 0xb9420e489588a6 0xa341c3489785ce 0x226e23084dc9133) (w 0xd7a32ac56d0ca9 0x15bc3ce435f81ae 0x2136201884c8f3b 0x2172393c56d0e4d)) (q (w 0x100c427485d8806 0x181e2b78606909f 0x122bec57d0009 0x15dc002457f8afe) (w 0x162bd80048aef 0x54a056c5950159 0x16740a9457b8b36 0x166e2cf81528b2b)))) (q (q (q (w 0x5e20a9c5a102a5 0x16dc0fd41798b4a 0x16762e9827283f7 0x1592139c5d704e5) (w 0x19940fd45658cee 0x2b630680ac83f7 0x183a2c9c5cf0b25 0x19742ee459f8cba)) (q (w 0x169632f85e28b43 0x16522bbc65f0aed 0x197c2ce45958cbe 0x1632780048b3b) (w 0x17522cdc64f0b35 0x18cc13945b78c9e 0x165e300859684e7 0x17922ccc6010b31))) (q (q (w 0x18042be45cf8c02 0x174e30085d88afb 0x1f8a2bfc5cd0afd 0x1443be45cd85de) (w 0x175e2b5885c8bab 0x1766270826d0845 0x17a22eec72d0a85 0x11e427145e38bee)) (q (w 0x179626081af02aa 0x40443b45e99012 0x183605c838a8c03 0x1382307c2670ab9) (w 0xa6c383463385e6 0x197625b88088c9f 0x85a32fc63b09a1 0xddc41746658b7e))))) (q (q (q (q (w 0x13dc1bc84fc8cef 0x1f8e02782d48efb 0x1302417c30d060e 0x217626e84e3035e) (w 0x21de2ae81b1097d 0xd7444c488f911e 0x154c2e383aa913b 0x227e12683cd0202)) (q (w 0x1382450c511110d 0xd4427c48a384da 0x114c0ae844e914b 0x22a62308840914f) (w 0x138a32fc49b0cbd 0xd441dd48ab84da 0xeda457c0fb115b 0x9fc17f48b185ca))) (q (q (w 0x19bc2a848b380ea 0x22de1138536916b 0x154430084e90751 0x22e61bc855c89d3) (w 0x125c45dc1ab0985 0xc0c21988bd891a 0x13aa45fc3871132 0x174c30f48c189fe)) (q (w 0x129c2e9862e8c3f 0x21120d1c1a3094f 0x140421386550f06 0x129425187068c5f) (w 0x1e0e2c486008947 0x146c43bc8770ab1 0x22f616488bc9187 0x150a462c3510715)))) (q (q (q (w 0x40427448c789fe 0x82c2af44e9879a 0x232e10585269193 0x4cc09780b10199) (w 0x1564465855e919b 0x9f41a883869197 0x2346173848c919f 0xd62469c25b0abd)) (q (w 0xacc41e43598be2 0x20f600882808be3 0x138246ac49911a5 0x236625688d783b2) (w 0x236e1fb83f904f5 0x109427848dd8abe 0x18c62c0863091bf 0xdaa470c49b0a99))) (q (q (w 0x238e1c783870176 0x118c22348e58512 0x9dc47248e78512 0x23a621284ec91cb) (w 0x111a475c02102d1 0xa241c748ed8512 0x23c6110853691df 0x23ce150829f09b9)) (q (w 0x23d627082a509bd 0xbea47bc35d0715 0x1c7241ec2fd107a 0x76427148f98522) (w 0x123247ec45311f7 0x7e428548ff885e 0xd7427a450b8a76 0x142c29a453b8a2a)))))) (q (q (q (q (q (w 0x16dc2ff83d88a17 0x12bc161848c87b3 0x2406129815a8bff 0xbfc17d803d0575) (w 0x134c17184a88577 0xe3a481c455099a 0xb6c240490584fa 0x76413842db85c6)) (q (w 0x24262228386920f 0x222a485c289070d 0x1404470490d8cee 0x243e08587f691c3) (w 0x244622882a10891 0x10bc47f82e71119 0x2456148838e9227 0x23ce25688f3070d))) (q (q (w 0x245e44684f30ab5 0x238a272c49909c9 0x217248cc277053e 0x108a48dc27508c6) (w 0x21fc465491d9232 0x247e25b88ca90ff 0x3dc07c80af019d 0x33e1ea8414815f)) (q (w 0x24861f483e504f5 0x123424b82f31175 0x248e27f85409177 0x1d42380c7010829) (w 0x154a492c2bb0bc2 0xf5412684150c0a 0x9601281688c0b 0xef41a882ad0fa1)))) (q (q (q (w 0x9422347d18776 0x249e44180258892 0x24a6257833d09b9 0x24ae103846d04f5) (w 0x23b2496c0510331 0xdf410348ed88ce 0x24c62308887125f 0x24ce13b846d040d)) (q (w 0x9ea49ac4af09b9 0x24e62af89378966 0x249a49dc2330a89 0x4241dd493d88c2) (w 0x25061bc82d2927f 0x1134010817d02d1 0xb0c428444d871e 0x9dc152820690a3))) (q (q (w 0x19c43c384ea9287 0x251e1058528928b 0x12d412fc25f0abd 0x252e11885449293) (w 0x206423b81570a51 0x1cbe411872e88ef 0x24d24a6c31109c5 0xc4427049359046)) (q (w 0x25462f98628929f 0x25a4a9c2ed04f5 0x12e42ad495580ce 0x256621788ec92af) (w 0x13a24adc149083d 0xa3422344e9849a 0x257e0d5819892bb 0xe3a28fc51f0a85))))) (q (q (q (q (w 0x2062389c28f0e26 0xc3a4b0c2770a36 0xde413d496380fe 0x1d442f082b892cb) (w 0x259e25a855a8bc3 0x25a61be83790e19 0xef2461c8c304f5 0x12cc465496b9242)) (q (w 0xa0c471496d84f6 0x134185496f84ee 0x25ce166849712e3 0x15424bac35b1131) (w 0x9dc1fe49778a02 0x11640b0843e92f3 0x1166108853682c3 0x14262e9864b0a11))) (q (q (w 0x153431a852f0999 0x25ee24d866f0dfe 0x1eaa37cc2bf0df1 0xcbc40147ab8652) (w 0x25fe1b3838a92fb 0xc324c0c4310ced 0x1f8e14687410fc6 0x9d44c1c283105d)) (q (w 0x179617485e4930b 0x20224c3c1ff03d5 0x119442145e58bca 0x262e25688f49313) (w 0x192a406c2e71019 0x114c42e464b8ba6 0x9f415e843d131b 0x24fa4c7c30d0616)))) (q (q (q (w 0x2ec44c493f86d2 0x212a4c8c28d071e 0x23aa4c9c0bf016e 0x2656223838f0302) (w 0x9ea48fc279123d 0xd9c1c3499785de 0x35c07949998506 0x2676088841c9337)) (q (w 0xe1a2c3c587047d 0x267e1418307075e 0xd8c4d0c283070d 0x25b63a1896c9347) (w 0x21ba4d2c3df0839 0x9ac2a249a786ee 0x26ae28b855c9353 0x18a24d6c5170ab5))) (q (q (w 0x162411f46298bda 0x26c61378544935f 0x128a4d9c1af0ab5 0xea24dac5070a0a) (w 0x2ec00649b78202 0xa3c1c749b98042 0x26f61cd85d69377 0x154a4dfc42f092d)) (q (w 0x117425149c1849a 0xfbc13d445b88b6 0x270e20e845d87e6 0x213a3b1c33d0ec5) (w 0x7fc2ae484f8796 0xef405f83b6938b 0x253e24c894e938f 0x142a4e4c2e505a9)))))))) (q (q (q (q (q (q (q (w 0x60c423450b8c96 0x4ca325c099013a 0x4a058c12f0162 0x272e05081890552) (w 0x9ea4e6c52f0a99 0xd9440249cf850a 0x1996068866493a3 0x124c354818d0fd5)) (q (w 0x10d4229832905de 0x1144227867904f6 0x2041b1835b0e52 0x34405801b003a) (w 0xa3418780710096 0x1c7c3e189930e82 0x12343948996803b 0x1f1c35747eb9066))) (q (q (w 0x18fc32387f909d6 0x4ec34649938ac6 0x27564dd87c293a7 0x157c2c48243047d) (w 0x20c18549939326 0x154c0ee87b093af 0x22fc24c87b189f2 0x17043c248bf8926)) (q (w 0x1a9c2e0c7f30cc2 0x34028824d117e 0x2dc43986af0d1a 0xdf43a6892101f6) (w 0x158c1db83c10786 0x9ec1ad838b0d52 0x1f0c40887c30e3e 0xcdc38f827b06b6)))) (q (q (q (w 0x22fe3e1832b0662 0x209a4ecc0b70019 0x9342e04827849a 0x15743c388c08b83) (w 0x120c35782430c4a 0x12640ca88270fae 0xec408582f50d1a 0xc2a1d8c35101f6)) (q (w 0x1f5e45f87c300fe 0x209e14780810611 0x2014460c3c10e3d 0x324edc71f06ca) (w 0x1f0c41389db0fae 0x20418647d7917e 0x27440064827851e 0x1f5c16588bf104e))) (q (q (w 0xeea4edc7c30e3e 0x59410c49dd8e9a 0x8744f0c5bf13bf 0x17944c785430c3a) (w 0xdf41c580d10bcb 0x9ec418876d0776 0x1a943e28431057a 0xa0c4ed89dd051a)) (q (w 0x209c0068365061a 0x1f0c3eb82cb117e 0xc141c3498f8e3e 0x209c0068365131e) (w 0x1c7c3eb82cb117e 0x26843e1498f8f86 0x1f743d087d093b7 0x278e413800c8fa3))))) (q (q (q (q (w 0xb2c45f89db06ca 0x276e3eb87c30e3e 0x324f2c28d0d49 0xe1c14789e7900a) (w 0x1d341ad89e98776 0xb2c15e89db04f6 0x276e3e1871f0fae 0x18944f5c6190f59)) (q (w 0x2744418876d108a 0x1a94218800d04f6 0x9f4146828f0506 0x1c7c16582bd055a) (w 0x1aa44ed86af0f86 0x1f5c3e286a7131e 0xd8c418888a8c4b 0x1ab41cd862f0d56))) (q (q (w 0x201c4f1462f8d5e 0x1f0c38f82cb117e 0xf02312c6250fae 0x1c7c006838b016e) (w 0x1f5e3e18387051e 0x1e7c2a1823301b5 0x185c3a785c909fe 0x24bc29f45c98d5e)) (q (w 0x201c3cf8640900f 0x1abc2e4843d08a6 0x1a341e1828f04fa 0x1c7c3e182831242) (w 0x19dc3b686ab0d46 0x1ff4176838b04f6 0xa0c21b84311182 0x1f5c00587c3070e)))) (q (q (q (w 0x1c7c3e187d70ece 0x1aa440c862e8b93 0x1db406885e5086e 0xecc33b837d0716) (w 0xab421b84310d4e 0xd7c34483050606 0x3414182bd04f6 0xa3c38f85c90596)) (q (w 0xc1635187c3070e 0xc141afc8050775 0x1c7c2e482cb001a 0xc163e18387051e) (w 0x81a1d9c1e709d9 0x1e3c266447788ee 0x1ab43cf845509d6 0x16c439045c98ac6))) (q (q (w 0x114c0e1843d0c3a 0x1c4179884109c2 0xb043fe830b077a 0xa0c006872b04f6) (w 0x1a9c21b827d051e 0xd8c3b6835b06ca 0x17963e1871f060a 0xb2c317c7130019)) (q (w 0x1eac3e1871f060e 0xd6c1b287c30bca 0x9ea2f2c71f060a 0x6c4ea46419286) (w 0x190413a84768f1f 0x190638f836306b6 0x1c7c3e182bd060d 0x211415683068faf)))))) (q (q (q (q (q (w 0x158c26686350c42 0x189433c83250f86 0x32310c49b0d46 0x1f3c00a83070596) (w 0x1f5c13d838f0c42 0xd9421b87c30c82 0x19e419285c906b6 0x1abc24d86a30c4a)) (q (w 0x1db42f286a90d4e 0xd4438f83630d56 0xa0c23b4621860a 0xc9424d85c90c42) (w 0x1aac3b685e50d52 0xc141a8836306b6 0x1a8c38f87c30d4e 0x1abc21b86250cf2))) (q (q (w 0x9ec1778972860b 0x12341478283001a 0x9ea2e4c7c50f86 0x20cc177878112fa) (w 0x123424b81ab0b92 0xd941b1835b0866 0x17963e2871f0f86 0x10cc24c824d0f61)) (q (w 0x25a402884970926 0xbb405b827b001a 0xf0c40585630716 0x1a343e283c101f6) (w 0x1c341c382831242 0x279a310c71f0f86 0x202c1e086210ffa 0x1abc18287c50bca)))) (q (q (q (w 0xc1621b871f0f86 0x17961c382830f99 0xc3c00d804d0019 0x10cc24b85c90fd6) (w 0x17941b2836306b6 0x172638f87c30f8a 0x127c0fa81770be9 0x24420c87bd093a)) (q (w 0x18d424184eb09e2 0x1f743d085910be6 0x6542d485af0b4e 0x1aa409d81c90e42) (w 0xfac14a832f0d1a 0x1d141de827b0786 0x1c43c7800d0096 0x158c183830f0622))) (q (q (w 0x189433c86a30f86 0xd6c1b283510d4e 0x1c7c1b1876d0d56 0x4ee21b83050b92) (w 0x13420bbc0d10e51 0x1e4c10c41f58932 0x13fc10e841989d6 0x264a24ec53f0a8a)) (q (w 0x1cac17786a90392 0x3ec1a883b10622 0x19e41de8195008a 0x1db435586a70c4a) (w 0x3421b85c906c6 0xc143a68365051e 0x1f0c09d828304f6 0x191209dc71f06b6))))) (q (q (q (q (w 0x12642ac84ff032a 0x158c19281c909a2 0x1aa41978712851f 0x343e88637051e) (w 0xb2c1da83af04f6 0x1db409d82ad057a 0xd941b1835b0d56 0x19e435187c306a2)) (q (w 0x1724353871f0c4a 0x27a209dc437060a 0x4ec38f87c30ece 0xa3c4d0874c851f) (w 0x4ec182871f0f86 0x4ec44c86a48277 0x18d40fa428f8f86 0x6fc21a85a70926))) (q (q (w 0xc16354895d0392 0xad44be82a502ba 0x1d14006827b009a 0x743c7831100e2) (w 0x1a8c2b18741061e 0x1a9414686250cf2 0xd8c1b287c30276 0xec638f828f06b6)) (q (w 0x10d413d89b91221 0xec43e282bd0596 0xa3c1b1835b071e 0x4ec352828d0e3e) (w 0x26e41c7428f8f86 0x10d422883b1870e 0x1f1409d86a5051a 0x1ba43e1871f0596)))) (q (q (q (w 0x4ec352828d0e3e 0xd9400643b58f86 0xc3c1c3878f0b4f 0x4ec35287c3051a) (w 0x10022d7c71f076a 0xef41ad82f31242 0x114421a83870926 0x1fdc3a0828f056a)) (q (w 0x13438f86a3003a 0xa341da830f0b5e 0xa3e3e1813b0d4a 0x9ec4be82a50609) (w 0x1d0418883bd05da 0x1fdc146830f00e2 0x7431286790ac6 0x16bc026871f0d46))) (q (q (w 0x1a9414683b5061e 0xa3c0ae87c30276 0x1f0c09d86a512ea 0x1614221401d8e3e) (w 0x25f438a413b8432 0x65438d428f860e 0xddc4a943058ff2 0x7aa1dac3c1077a)) (q (w 0x100627e84f50402 0x153a2c2c9c90619 0xd8c27e45af8942 0x13d410084fc8b93) (w 0x7ac27e45e586c6 0x5a22f2c3630bca 0x111e22384510302 0xe3a2fac1630f35))))))) (q (q (q (q (q (q (w 0xa942a24621851a 0x125c4af848c8c4b 0x190614684508c6f 0xc3c185829f0769) (w 0x1c56144827a8c8b 0x13aa38dc28d088d 0x1e24277471f884e 0x1db63d084ee8e57)) (q (w 0x8523c7c5b10375 0xa34227479383ce 0x1ef6060838a8f63 0x1f823e1c1650d95) (w 0x22e44ee4287850e 0x8ea3e2c27707c6 0x4423e7c1df048e 0x1e6a3e8c42307de))) (q (q (w 0x13b202cc05900b6 0x3042ee405b884e 0x143c2eec4f709ea 0x123c17484968faf) (w 0x1fae03b86788fc3 0xc6c26948058d3e 0x1fee16187fa9017 0xbf2418c5690999)) (q (w 0x15c442a48b9862e 0x1f9e3f3856490ab 0x137c27182ef0981 0x23062178450917f) (w 0x3ca3d4c7a90a4d 0x1ea4292492f805a 0xc6419286b88a4b 0xf241e5869c8f53)))) (q (q (q (w 0x257e41184e292a7 0x181e09e83250c0d 0x137a2f3c5e705f9 0x184c2154975895a) (w 0xbea4c9c581131f 0x8c40ad42fb8566 0xf5436449c98456 0xffa4a9c9530d22)) (q (w 0x156a4e8c41f1052 0xbc403749d58a1e 0x12fa4edc097013e 0x13fc45249e385e6) (w 0x9d413b83fe914b 0x1dfe4a9877e93d3 0x1a9a4a9c9e9083d 0x278c2ae49ed8936))) (q (q (w 0x21cc06d49e38ab6 0xd0413d49ef8716 0x1d341fe433b8676 0xdf446d82ed0e86) (w 0x7dc16f864e93e3 0x1534266819f02e2 0xb7e2b484cf0a9e 0x193e167810b0779)) (q (w 0xd2e1a582750699 0x20603f80810019 0x133a1a6c3170829 0xc407949f388aa) (w 0x246a4fbc14b13eb 0x9c24fcc2771046 0x9ea0bec17d02f6 0x23243e549fb8efa))))) (q (q (q (q (w 0x27c42af48c9895a 0x118426f49f18ab6 0x27fe029810c93fb 0x252a500c8230839) (w 0x12b42ad494b88de 0x281611585429407 0x281e4a5815b0a3a 0x1a82504c285105d)) (q (w 0xacc1d54a0b8566 0x283e1a1827a941b 0xdac47180090525 0x15a424d863c9423) (w 0x97612e855c8c7b 0x120a509c3e70ab1 0xf243504a15832a 0x7ac0058636942f))) (q (q (w 0x13d427e85131433 0x90c0984a1b885e 0x10bc50c4a1d8d1a 0x287e060860c9433) (w 0x287c510c2910019 0xd9c0064a2380aa 0x288c27e8a258522 0x2882511c42f00aa)) (q (w 0x1df416783610c1a 0x288c3f0828904f6 0xf3450e4a21885e 0x1bfc330854d0a9e) (w 0x1abc27f83810ace 0x14c1ae853b09ea 0x1a8416884070092 0xa2413d86771442)))) (q (q (q (w 0x288c24787e10932 0x1ab4146869f085e 0x13d428c8a188703 0x1466217877d06ba) (w 0x28660ab847b0049 0x286429581eb09ed 0x146413d84af0966 0x10bc1c088ff0016)) (q (w 0x146449b888a9433 0xe0447f842f144a 0x286c1c0c2891432 0x1a343c185ee8a33) (w 0x2cc35181310dd6 0x9f4006841d017a 0x7aa059c1dd0d3e 0x6640d380b30012))) (q (q (w 0xbac350889b0d52 0xb0c17282e705d2 0x9ec3f08519055a 0xe042898511051a) (w 0x2894144842f09fa 0x289427a40b38d5e 0x1f5a059c42f0166 0x144c0f540bd885e)) (q (w 0xe0405e80b30016 0x14661c0842f0bba 0x14643be87e10e29 0x107400e45ef885e) (w 0x65c441815a8dd7 0x146427b85130bde 0x10bc1c080bd0166 0x10bc00384468167)))))) (q (q (q (q (q (w 0x10bc22883b10166 0x119c13d40b38166 0x1466164830a8703 0x1d7c369856f0dcd) (w 0x1d7e152847a8bdf 0xd223c1c39b0d11 0x1b8249bc27704f2 0x18d42664a198566)) (q (w 0xe1c150886e9437 0x28861538034943b 0x19e43468325019d 0x33e09a814b0282) (w 0x3da480c2571201 0x56a511c02b01b2 0x289e0eb8a2583a6 0x28a619983451009))) (q (q (w 0x1aaa515c22b02b5 0xb543764a2d8166 0x11bc45f4a2f84ea 0xe1c15085449463) (w 0x28d615180349467 0x124a51bc4b30abd 0x5401a4a39831a 0x208c19d81da9477)) (q (w 0x28fe06480f8947b 0x107a520c4ff041d 0x1732521c54306fa 0x15a43fc45cd835e) (w 0x25de2b389768ff3 0xd323f9c5690fe5 0x15a42e0434d8ae2 0x28c60aa8a308b83)))) (q (q (q (w 0x19aa43dc56d10f5 0x101c313466b8ace 0x22162b888848c4f 0x21a067c571019d) (w 0x115a042c085000e 0x101445c40878ae2 0xd36202834c88af 0x221245cc56d11c1)) (q (w 0x101c2f84885880a 0x18162b586048be3 0x240a182c5690609 0x14ac27b48e18ada) (w 0x109c21f49038efa 0x291e1648644948b 0x227a260c2750981 0x130423c4a498566))) (q (q (w 0x1124488847a8983 0x1a8c0a8867888f7 0x293618b831b1497 0x123c24680550331) (w 0x1d603a8090949f 0x294633f831b0d65 0x1154529c5410d59 0x9344bb4a5588a6)) (q (w 0x29663bd81f494af 0x13ea52dc2b3090d 0xde41c544fb89fe 0x297e2e3855094bb) (w 0x255a530c1450d19 0x14a2531c4b90a4a 0xdf423b452986f2 0x299e22a853694cb))))) (q (q (q (q (w 0x150a534c36310e5 0x72433c4a6b8a36 0x130626088be94db 0x19be2b3866f12ed) (w 0x19841d488a50aa1 0x229633a86ff0bf6 0x1aac537c0b30d4d 0x8c4234854494e3)) (q (w 0x29d6118854094e7 0x28aa53bc1e7042d 0x9ea515c54114ea 0x267e1ee83db133e) (w 0x9022e8c5d10ab9 0xedc07d83510e56 0x59435a472b877a 0x15042ab84de8d6b))) (q (q (w 0x29d623785448aaf 0x29e625b89f109c1 0x9ea28dc51b04f6 0x146c2ad84b714d6) (w 0x150228dc54508da 0x6fa26bc55b09ae 0x135c28d4a7b8dea 0x29f6230802489af)) (q (w 0x190e27686430375 0x29d426b851d02b5 0x248a26bc51b03a6 0x56a28dc4ed08a6) (w 0x135c491c25504b2 0x75c237855694ff 0x107a26bc4d714fe 0x1f7c10a45578e86)))) (q (q (q (w 0x56a3efc165142a 0x8ac1188a7f8972 0x109c3ef4a8189ae 0xdbc30f47df83ce) (w 0xa640b9845f05ba 0x110c24384f109da 0x6543ef81bb087e 0x1f543848749084e)) (q (w 0x8542dc87a10b7a 0x21ca22fc16503ce 0x255a30fc27b06ee 0x74c26b84df0a7a) (w 0x135e5408a0704b2 0x1c0229ec1651029 0x11403648158ade 0x1c0a4abc133025a))) (q (q (w 0x4043464a818ade 0x2a16203869e9507 0x2a1e1cd856f0821 0x1ce60de873905f9) (w 0x2a2624c82ad0909 0x138a3c7c78f0ac9 0xa843744a8b866e 0x2a3e14f86e8951b)) (q (w 0x9c2548c5690ce5 0x3640064a93843a 0x4a403483fa952b 0x59436a4a97825a) (w 0x285236ac1bf0e42 0x161c1d54a998936 0x2a6e1e785d28b0f 0xf3e1e883cf0bb5))))))))) (q (q (q (q (q (q (q (q (w 0x2a6a42bc39710ad 0x141c4c94a9b87a2 0x27342084a9d8a02 0x8941108580939b) (w 0x2a860b2843e953f 0x271a551c3c90829 0xb2c4dc4aa58592 0x21d61648874954f)) (q (w 0x2aa603f82cb0615 0x150243cc2c910f1 0xd142704aab88c2 0x26be4d78564955b) (w 0x12bc557c2bf0925 0x12bc16184929563 0x107c1f7833a8587 0x1640474ab38846))) (q (q (w 0x154c23f83aa80b3 0x13fc52f83a8811f 0x144c502447f86a2 0x15a41928aa2940b) (w 0x2a8e19d842294bf 0x143255ac3cb136d 0x11b44af436f86de 0x2ae6287855c956f)) (q (w 0x1c0255dc2490af5 0x7645454abd8796 0x8940af82149517 0x2b06216843e957f) (w 0x64c0b1815f0f31 0xe5c2084ac3831e 0x1f9e0ca87e6958b 0x184c008842d0885)))) (q (q (q (w 0x15ec2cf84288887 0x13b41b784f0958f 0x16042cf864d0852 0x140c276436f8af6) (w 0x193630881530852 0x1382564c5150ab9 0x1443224acb895a 0x124a3dcc4970f72)) (q (w 0x283a566c1a5035e 0x65411d4a0f867a 0x2b461a187e8959f 0x138a318c6310955) (w 0x2372569c4630686 0x11c413d48dd95a2 0x2b56312841c95a3 0x1d0a3edc2b30fb5))) (q (q (w 0x53420f4ad78682 0x2b6e13e844e95b3 0xd256ec0470261 0xc5c3414adf8552) (w 0x1b3a33dc7a90cf6 0xf2445a46838ad2 0x147411685428f53 0x12ce2598aae916b)) (q (w 0x1d2a557c63b09a5 0x114c4a6474b82ca 0x2b861768346929b 0xe3250bca170d5d) (w 0x29ec220438d8526 0x7744354a7b82ca 0x2b96230854495c7 0x15342a882e10345))))) (q (q (q (q (w 0x17dc16c83aa8347 0xb661e388590e02 0x56a573c067025d 0x240894ae98402) (w 0x32c0954aeb800e 0x4240064aed87ca 0x167c5604aef8216 0x2b0606480f48b3f)) (q (w 0x21aa3cbc7970435 0xc545624af183ce 0x2bce2898542958b 0x1ade35b849b0d71) (w 0x2bd626f81b1117d 0x2bde37083c90d85 0x2be608181050af9 0x226a57dc4c9039d))) (q (q (w 0x144c2a0489b8932 0xefe1a883be95fb 0x56a2e3c5c70a99 0x291257fc185034a) (w 0x135c36f4b0182ca 0x248a581c6e10dba 0x9544f14b0583ae 0x29b43544b0782b2)) (q (w 0x15c42b586e494db 0x2c2e0ca86dc9613 0x2c360ab815903b5 0x1aba4e9c9d30cf1) (w 0xc1435447f98ff2 0xb3c0064b0f8d5e 0x1a2409c868c9623 0x2c4e25689888273)))) (q (q (q (w 0x6ae4df81ab11fd 0x1a2247fc1d102b5 0x154a4dfc679027a 0x33235bc6bd0d6e) (w 0x2c56094812f06fe 0x2c5e0a281d104e1 0x142a58cc2c90c6d 0x12b4527437586ea)) (q (w 0x2c6e18b87028a17 0x18c0da826f0265 0xb4424a4b1d84ae 0x6a60d4806b0366) (w 0x2c5a0d9c2e700ad 0xbb41fd42d184ae 0x95c0318130892b 0x258a098cb1d00a2))) (q (q (w 0x2a9c3a04963859a 0x1c3c3af889911ca 0x1d7e23d828d12ba 0x179e30183190bcd) (w 0xa3444c837911c5 0x26ce4d989e2954f 0x1c2a4b3c25912cd 0x12f44a04b1788aa)) (q (w 0x12f62ae855f0a4e 0x96425a852512cd 0x149e52e85268a4b 0x221437f85491435) (w 0x152618b845510f6 0x5540eb8465117d 0xc741908374917f 0x2a0441c887b0ca2)))))) (q (q (q (q (q (w 0x76a1bac4550dfe 0x240413841af835e 0x984138487b8282 0x286e044809c9283) (w 0x202a52ec1c304e1 0x1eea31dc1c90c76 0xb3c48747bb88aa 0x2abe22a8aae921f)) (q (w 0x1b1258ec49b10bd 0xa9c01b4b1f8fe6 0x23fa01bc097013a 0x101c17d48ff83aa) (w 0x2ad62018ab485f7 0x215a292c1590a49 0x15b44f94857880a 0x297e2018a5e93e7))) (q (q (w 0x1eea562c56f1589 0xfb444747bb8ada 0x298e0ac8a62911f 0x1ea255bc277156d) (w 0x15bc4e647a98ad6 0x215e2b78856939b 0x2832202c4051589 0x14544474407880e)) (q (w 0x197e2b4865e911f 0x213a201c4030f51 0x126c36647a98202 0x2c2c0e48680909f) (w 0x40434e4681832a 0x1c9c39289928d3b 0xc12392c49b1532 0x4042e043058636)))) (q (q (q (w 0x130626087788b83 0x3e2393c9d30d45 0x14d24c9c4231442 0x1bec048853701ca) (w 0x202c31f86390b26 0x108a048c4550636 0x21ba072c953151e 0x6043af459386c6)) (q (w 0x6064ae86410c42 0x2c3a182c1c90609 0x29b433c869f0636 0x17023afc8050d4e) (w 0x1a9c34686a1079a 0x1d7e3af86a88b83 0x1c52405c90b04f5 0x295a4e9c38f1052))) (q (q (w 0x1c843534a0d879a 0x295e3a1855e9443 0x1a2433c80910d3d 0x29b435486ad0d4a) (w 0x4dc33c4091900a 0x101a09bc6890d1a 0x4041e5834d0e76 0x2c2e54186a0958b)) (q (w 0x13e252ec21d14b9 0x42c4b54b0f86fa 0x158624c85609643 0x2c8e141874504f5) (w 0x2c96062813f01e1 0xc060e0843b0601 0x13e221dc02f02b5 0x4fc0944b2786ba))))) (q (q (q (q (w 0x2cae1f583ba9653 0x9ea4b8c05512e1 0x69c5314b2d8cba 0x2022531c50b0f82) (w 0x20bc183827505d2 0x1f040d3850a85d3 0x1f0615182928a17 0x1a7a417c2011389)) (q (w 0xfea4e2c6a7080e 0xcdc5544b2f8cee 0x11dc43e89f09553 0x11de00e8a0104f6) (w 0x20d2542ca850d41 0x444183411d823a 0x2c9e28a8b269663 0x2cc2599c04f0619))) (q (q (w 0x2cc600e835d070a 0x170600e81490b81 0x4441c28b331661 0x2062598c01d06ba) (w 0x1d0c20e4b358a22 0x23dc0884b37803a 0x2204467871e9673 0x109c33086f10cda)) (q (w 0x204640883b6919f 0x12fc0ac81b10979 0xf7c169835b1196 0x22e225ec87f003a) (w 0xe141e044bf919e 0x233e16283b690ff 0x12fa59dc35b10dd 0x15e438f44bf8a02)))) (q (q (q (w 0x2cda59ec5630a9a 0x2cde00e89610222 0xd2252cca590925 0x24142204b3f9286) (w 0x2cc4006444188aa 0xbcc2f44905870e 0x17a617482831012 0x24e27080930ded)) (q (w 0xa4a598cab10616 0x26440064b418542 0x2d16186804f1687 0xeda467c8cf05a5) (w 0x4425a3c2d3059e 0x114c2254b4986b6 0x22c645882d28897 0xcec41185470ebd))) (q (q (w 0x1d7e00e88b106b6 0x1f6225ec4bd0039 0x13fc12184ef0f12 0xef4509855f01f6) (w 0x23b413d82e510fa 0x1f623c4c1e7003a 0x11dc1de824301f6 0x29da23bc27505ca)) (q (w 0x1ca431280d1043a 0x16fc2c4847704f6 0x1a9421384f10c8e 0x1d7c35784bd0f12) (w 0x10d435386ab03ce 0x22c41ad882306a2 0x276223bc6eb003a 0xe2c25ec3bb168e))))))) (q (q (q (q (q (q (w 0xce4411835b10e6 0x200425e475f803a 0x12f600e88730716 0xb9443e8a390e55) (w 0x53c344472b803a 0x1ca23c4c01d044e 0x1e9c13d86470cca 0x1e2428081e70e56)) (q (w 0xd4420f86ab0d5a 0x1bac23b84bd06b6 0x5240864665803a 0x21f43fd849300a2) (w 0xcec3328b3f05ca 0x1d7c25e836506b6 0x11dc375801d083e 0x140c56346658a8e))) (q (q (w 0x13c40b981cb08aa 0x1e8426884cd09de 0x29dc2de85b90ef6 0x1e2424c872901a2) (w 0x158c35688cb12da 0x19e420f847d0622 0x1aac0f3801d0676 0x21f43e3872a8397)) (q (w 0x13fc3db433b803a 0x34429f821d14ee 0x9ec39482a50c4a 0x1aac0f381cb0676) (w 0xd6c1a8875f0d52 0x1bac33286af097a 0x204437541cb88ee 0x743758b490396)))) (q (q (q (w 0x116402d41cb8396 0x1bc433686fb087e 0x109c26686350c72 0x60424d86a508aa) (w 0x1bac18883330d52 0x742b186a7086a 0x1aac3568501150a 0x1c4c5a1433b8396)) (q (w 0x36a22cc741059a 0x264400e801b029e 0x11de542828d071e 0x113c3448453116d) (w 0x158c00683b10e3a 0x13be5428991051a 0xb3432b8477083d 0x13ac336865109de))) (q (q (w 0x60444c842506a2 0x2a1435686ab003a 0x29b426944778396 0x1e2429b86590ef6) (w 0x1a9422a8563083e 0xcec188833508ee 0x1ab435586af0a02 0x7437583330d52)) (q (w 0x36a19dc1cb150a 0xe3c2a1802101d6 0xa3455389910c82 0x59409d4477950a) (w 0x114c2a2813b843a 0xe1c068827d0c2a 0x206421383790716 0x10d424d84770d4a))))) (q (q (q (q (w 0x1abc35585630d4e 0x44435483111286 0x150a277ca85003a 0x2a1455385b984d6) (w 0x16f40c68a588c2b 0x59453682190b76 0x16ee35286a90ac6 0xde41c383031039)) (q (w 0x13bc30a84331032 0x250c20f87ef0222 0x2a1400e833b083a 0x1bbc440433b8396) (w 0x14dc32886f1083b 0x158c43b84ff06f2 0xc9c39f87890222 0x1aac35384270676))) (q (q (w 0x10d40c086a508aa 0x1bac19986a90d5a 0x13be0e58a85003a 0x1cfc2778477166d) (w 0x10d43758333065a 0x72c00e833b150a 0x1cfc553860e88ef 0x72c542801d0676)) (q (w 0x13fc3e4823a89df 0x162437d853703ce 0x634266863f0c72 0x158c24684970932) (w 0x1cfc3c483110d56 0x13bc35284550866 0x1bac19986a90d5a 0x2a1400e833b08ee)))) (q (q (q (w 0xde430744778396 0x44423b8303070e 0x7419d86eb0e7e 0x2cda23bc1cb150a) (w 0xcb439f84770c2a 0x2a1419d86eb0666 0x22c20e5c01d0396 0x72c1b186eb1022)) (q (w 0xd8c38684bc8677 0x2d0a19dc33b0396 0x11de3a087e30582 0x85c29b81dd09f5) (w 0x1e2420f44bd8ac6 0x16fc37d84bd09df 0x1154266863f0c72 0x10c459a849b0d5a))) (q (q (w 0x34444c86af0d4a 0x2ce4354835d111e 0xccc19683270222 0x158c35386eb0622) (w 0x72c19d8a85003a 0x2cd427786ac864f 0xcb4088835d1132 0x72c54286eb0666)) (q (w 0xc0c2dd833b003a 0xd7406883871132 0xccc19a81111672 0x2a1419386eb0622) (w 0x72e00e81cb0676 0x119c24d8b3d0d49 0x1514354835109fe 0x1ab44998a330a86)))))) (q (q (q (q (q (w 0xf0c00e84230f12 0x87435786ab0396 0x8642258536864f 0x19a433385bf0df6) (w 0x1aa41c788b901a2 0x742b189f90512 0x140435381cb0786 0x287442e433b8d5e)) (q (w 0x740e583dd07be 0x19444c685368897 0x112c1a8871f0cda 0xf0c2b184bf0d52) (w 0xf7c357850107ba 0x1a9c35281cb003a 0xf6c13d83df0676 0x112e00e81cb07ba))) (q (q (w 0xd4459e84ff0b71 0x119c50e849b0d4a 0x1ab449982070d52 0x1aac1e184230896) (w 0x1a9c19384350d5e 0xf7c1ee83db04f6 0x22ea193c1cb003a 0xebc233844b8866)) (q (w 0x1ab44998a330a8a 0x9ec1ef84230f12 0x740e583db07ba 0x5a225ec21d064e) (w 0x113c1558777002e 0x229c29b401788c6 0x19b42df86510432 0x22ec21284eb0c8e)))) (q (q (q (w 0xd441d780d1002e 0x158c1448387071e 0x1dd2275c01d07be 0xe1c4398a1d04da) (w 0x19b40f387a689df 0x123424c854d0cc2 0x158c2778351075e 0x140427584230786)) (q (w 0xf6c13d83df0d5e 0x13be0e5801d07ba 0x13ee1c580d114ed 0x72c1ef88bb075e) (w 0x14dc32d85bf003a 0x10cc27786a908aa 0x9ec2b184eb0d4a 0x12f419383db07ba))) (q (q (w 0x741ef86af0a02 0x22ea25ec6ab0396 0x119c50e8433075e 0x12f43568933040e) (w 0xf6c1ee827b07be 0x267c193801d0396 0x27ba103c01d0396 0x222c05c8a3301d6)) (q (w 0xf7c072838b0b92 0xd8c1ed83dd04f6 0xc9e00e81cb07c2 0xf7c0728a8d1155) (w 0xf6c1ee827b07c2 0x12f6103801d0396 0x194410b88530a6d 0x220430e86f10b7e))))) (q (q (q (q (w 0x85e2b1878908aa 0x85c356813b1465 0xc9c21284bd0d52 0xe2c06883e101ca) (w 0xa24352827d07be 0xf6c1ee827b0dd2 0x81c1b1801d0396 0x1bcc51e82708277)) (q (w 0x2bc07c815702b2 0xf8410e82270d12 0xf7413d82a70836 0xcea103c01d07b6) (w 0x106210bc6ab086a 0x113c45d815d084a 0xe1c1a881cb042e 0x85e35586af0a02))) (q (q (w 0x10cc25f88bb0d4d 0xebc10382170d4a 0xe1c06886ad06ca 0x1aac1e187291286) (w 0x208c35483df0d5e 0xf7413d829f054a 0x4ec00e81cb07b6 0x81c547827a840f)) (q (w 0x72c1ed83dd0276 0xb9c3f1413b803a 0xccc2f482078e82 0x4ec54281cb003a) (w 0x60425f86a4842f 0x1a9c21a82170d52 0x1abc35586ad0786 0x72c542896f0e86)))) (q (q (q (w 0x20220c0c13b003a 0xc9e17382f30e82 0x12642a689e10cd1 0x1e24352880901a2) (w 0xddc21184590716 0x158c199832704f6 0x1d0c35785010786 0x2a14356801d0396)) (q (w 0xb9c45d433b8276 0xf7600e81cb0e86 0x7421187890a79 0xe2c1c380d104fa) (w 0x11541ee827b06ee 0x72c22c86a50866 0x60419d86a90d5a 0x4ec3558a8512de))) (q (q (w 0x2264181844a87bb 0xf740888377070e 0x25bc3a181810676 0x1aac54281cb003a) (w 0xfc44c141818276 0x72c00e82170e86 0x170210bc13b150a 0x72c3a186af0276)) (q (w 0x108c10b86a9003a 0x4ec5428985003a 0xd7444c8980842f 0x72c00e82170222) (w 0x85e09d8181150a 0x9f40ee81650c35 0x19dc1c384f9084a 0xc9c13d835d06fa)))))))) (q (q (q (q (q (q (q (w 0x116435286ad0f12 0x2a140c082170396 0x203445d43038276 0x26d2193c6771116) (w 0xe7407084cf02f2 0x53c0a8868914da 0x194410c87bf0a6e 0x187437885bf0c6a)) (q (w 0x742b18165087e 0x109435484550f12 0x11643528303064e 0x2a1410b81810d5a) (w 0x740e587430d5e 0x38600e84230276 0x26643fa87131209 0x2a140c080e10506))) (q (q (w 0x59410d40e18276 0x220430e85bf02f3 0x13e4352827d03ba 0x344212842f070e) (w 0x1aa4193835d06fa 0xcb40888b390e7e 0x85c070841b0666 0x72c00e86ad0302)) (q (w 0x16a070c13b150a 0x10f430b87a103ce 0x13fc1be88e304fa 0x1aac213821d0a86) (w 0x1d0c070880708a6 0x16e00e81cb0276 0x1c417987a3037d 0x20341bb830b04f6)))) (q (q (q (w 0x16fc10c80d10716 0x59421f861d0b62 0x16c09d8a850396 0x1a9c35286ab084e) (w 0x72c3a1880708a6 0x38400e871308ee 0x206202dc13b150a 0x72c3a1805b14ca)) (q (w 0x38400e871308ee 0x29ea02dc13b150a 0x138413e80710386 0xb9c179881f0616) (w 0x1d0c42084530d4a 0x7438984770396 0x72a0c0c13b150a 0x54453642178cee))) (q (q (w 0x16c400e8165037e 0x126c27f854d0cd2 0xc2c354881900e2 0x85c13d82e70302) (w 0x11dc352843100b6 0x2a141e185630e26 0x1d0c35780e10846 0x4ec353801d0396)) (q (w 0xb9c179848c80b7 0x12420c0c37d04f6 0xb9c179830b0126 0x34413e853c8127) (w 0x9ec1bb838b070e 0x6042a1821d0126 0x10cc35287130846 0x114c542805b08b2))))) (q (q (q (q (w 0x4ec3a180e1100e 0x2cc2049c01d0396 0x186a10bc2e705e6 0x109413e821d03ba) (w 0x19dc1c3854309f2 0x85c13d835d06fa 0x1c4c21181cb02ca 0x7407084590d4a)) (q (w 0x16c049813b150a 0x124c0a886f68127 0x9ec17382f30616 0x1c4c049881906fa) (w 0x2a140e5805b08b2 0x74070813b0846 0x3ac3a989e880b7 0x1c4c06d40938286))) (q (q (w 0x25bc4cc87f50126 0x2a140e5842300b6 0x16e09d801d01c2 0xddc1be88991031) (w 0x16c199832d0222 0x72c09d8a8501c2 0x1dc182401d803a 0x9e41b082d280b7)) (q (w 0x38638a86e88127 0x28c2075c49b0909 0x29f4230844902f6 0x22841ae886e8277) (w 0x85e22e841e8397 0xe1a181c7ff083d 0x1ffc0494305853e 0xe7654787fe8677)))) (q (q (q (w 0x30e06181df03f5 0x22320fdc8ad0f4d 0x159c37243dd895a 0x1a7436444198ada) (w 0x112e58f86c2887b 0x7e00f801b071d 0x1aa424d85691491 0x1a8434f86a70d1a)) (q (w 0x15a43714459803a 0x17c435344778ace 0x108a248c6a10d3e 0x12fe41184bd8292) (w 0x26fc35144eb87de 0x404126858689df 0x126c331453d803a 0x7423b86c50d22))) (q (q (w 0x101c11b87f28ac7 0x1f542fd8661090a 0x15a454886750dfe 0x20e22ddc01d0936) (w 0x218c4db45bd803a 0x7457188a48b83 0xbcc33b83fe8bd3 0x17a22f8c913085e)) (q (w 0x159c42c460f8202 0x6542fb853d0d36 0x7454182b3080e 0x9342b385e88a7b) (w 0x2a0c29e86970dbe 0x17a63c2868c8a7b 0xea42fe85890d4e 0x208c454886f06a2)))))) (q (q (q (q (q (w 0x1a7c541853d0396 0x1a8400e83c313d2 0x21f4451453d8d5e 0xddc4e883ff0836) (w 0x27a429e85f110de 0x9dc1fd44eb89d6 0x179c20a453d84ea 0x179e00e831900ee)) (q (w 0x740b285ad0381 0x10bc1798b2e8b5b 0x12c40ad46159226 0x11be27184e108de) (w 0x18ca30bc9a707f5 0x187630b861b85da 0xd4424384251219 0x65442c84910fba))) (q (q (w 0xacc00e86a70786 0x1252319c69f0d4e 0x2bca24ac8a91142 0x18e60e98a271392) (w 0x10c433b83fb0c36 0xfee2758633092a 0x125617682f31011 0x13ac1fd856b0d45)) (q (w 0x14f424a861687f7 0x185e27583fb0c2a 0x14f430b86390c39 0xfee27583fb0c2a) (w 0xe3600480b90719 0x1cb21fdc3fb0d41 0xdf427c8543071a 0xfec357438d86ee)))) (q (q (q (w 0x1a9c15985ba87f7 0x93430744eb8d52 0x183e1a884908b77 0x13ae1e184eb0d3d) (w 0xac4422461787f6 0x73422a8707153a 0x19f4125863d0cbe 0xa541a0844b0622)) (q (w 0x1d3c28385050846 0x2c740a4845d0fba 0x11dc1e1856310b2 0x7436186c70d8a) (w 0xc5c4bd88848563 0x1b0c15886bf003a 0x185c35886c50d8e 0xac61fd84770786))) (q (q (w 0x1da2225c3410845 0x16ec346416782ce 0x141e1fd84770786 0x24444e9815511d5) (w 0x244c21784c3064e 0xc9e0a483f307de 0x73428288f102a5 0x134c2be82af094a)) (q (w 0x40c22a88b3099a 0x1a9434f8679020a 0xe1c1a883a9074e 0x117414a8341053e) (w 0x17b431a86510d52 0x216433a86ff0bee 0x5242118311064e 0x11dc15883c30a0e))))) (q (q (q (q (w 0x736356801d07f6 0xe4c157827f02cd 0x1a7c2a4840502cf 0x40c35186a90d4a) (w 0x21bc1a883a9074e 0x21642fb853d0786 0x19c430c86750be6 0x11dc15881cd0c2a)) (q (w 0x1a84356801d07f6 0xfcc1c0853e839b 0x2e4396427f87de 0xe2c51984fd055f) (w 0x21bc23f88188563 0x741e189e91506 0x126c2e38406864f 0x1894279844c8703))) (q (q (w 0x1162226c4670512 0x108a22cc3fb0be2 0x117413f880b089a 0x11641f783f30292) (w 0x27b4354427f839a 0x9fc30a84ea87df 0xe0434b427f87f6 0xc9c126868f0d32)) (q (w 0xac21c0c3c31506 0x13fc1c0845d0c1e 0x7341e184310bba 0x12f2158c3fb04fe) (w 0x206429f89e9054a 0xc9c126868c8703 0xc9e1fd81cd04fe 0x27240d482571629)))) (q (q (q (w 0x13cc06d800715d6 0x1ca4119838706ce 0x11742118625053e 0xe0428983270292) (w 0x9fc0e683fb0562 0x13cc24684908353 0xb9c40c886f06a2 0x14f41c6827b05e6)) (q (w 0xfec1e1827f0352 0xfec35441a9839a 0x1abc35081a90ad2 0x73620c86e68353) (w 0x1f6a13fc84f0d9d 0xa2400b42b18936 0xc9e2258136802f 0x5361a0814d0845))) (q (q (w 0x1bfa145c28b0e39 0x2ad43474341803a 0x13f21c0c6b30d62 0xe361c584010172) (w 0x27121f9c80b0862 0x7454188590bee 0x1006062899a87f7 0x10bc179853b07f9)) (q (w 0x9d44bc44199226 0x1a7c18b86a8889b 0x12541bb83fc88b3 0x1a4a23fc74310de) (w 0x20ea252c01d0b82 0x12a426944bd9506 0x221422a839310aa 0x1a6434a8405062e))))))) (q (q (q (q (q (q (w 0x17ec4db83810d36 0x1bfc33a86030c6a 0x1a821c0c01d0812 0xf0c3b083fb87f6) (w 0x1d0c4118016880b 0x10160d4840507da 0x162435381950481 0x7454183a90bfa)) (q (w 0x13d40ee83510d42 0xf0c202843109ee 0x13e406b81ea8483 0xf0c1fd44058716) (w 0x189a1fdc7430da2 0x2e406d44a9832a 0xe2c43984f9080a 0x1a8400e84bc880b))) (q (q (w 0x12f42b686ac897b 0x2c1c354840506a2 0x13d44058430880b 0x1012261c27704ea) (w 0x9060d483c30482 0xf0c202c7610921 0x236c261835107ea 0x186a120c2410352)) (q (w 0x145c28a827b144e 0x1a92248c1a90482 0x65415984a90602 0x16c42f586a70d3e) (w 0x2a0c1d485fd0bf2 0xd44350801d100a 0x5c0a88431071a 0x124422688230c16)))) (q (q (q (w 0x6a412085150786 0x5c1fd81a8802f 0x1ab42b686a88603 0xfcc1a884bd07f7) (w 0xf0c00b830104ea 0x5e0d482410a2a 0xf0c1f983510809 0x5c1fc83f50a2a)) (q (w 0x262a00bc2410352 0x244c23f860b04da 0x113423f4241895a 0x90625689130482) (w 0x27bc27f80b909f1 0x4d40a8814f0122 0xe1c405829f0846 0x265448840918716))) (q (q (w 0x112a180c42f0512 0xd4425e43f382a2 0xfb43a183fb0122 0x5c12083c307e2) (w 0xe0425240918352 0xff416b86a10da2 0x1064437835106ee 0xf0c1208091089a)) (q (w 0x6a400b847d0a8e 0x245c479827a8123 0x22043524241895a 0x19c430c86ad0d52) (w 0xe3413e8425003a 0xfd412086d1070e 0xfdc12d827b0602 0x5c0d4809107f2))))) (q (q (q (q (w 0x40c0b3888485af 0x1ab435486a50d46 0x17ec30c83a70752 0x1b4434f86750ce2) (w 0x1cb451f4167803a 0x59c350438183d6 0xa5418082d706a2 0xfdc12d824104f6)) (q (w 0xf0c04883f507f2 0x8f200bc1a9002e 0xddc1c340919506 0xbcc233844504f6) (w 0x248c4b389d50862 0x20dc2ee822b02b6 0x5c28787530a7e 0x11a451540178352))) (q (q (w 0x11dc0e641678862 0x73630689ee8353 0x1b4a11ec377161d 0x59436b424184fe) (w 0x2c2434186d284ff 0xc0600e867085af 0x1a9a1d4c01d1075 0x143c41b43fd9416)) (q (w 0x21bc4d38a10880b 0x1ebc3004419802e 0x239422e444b941a 0x105e00e8416889b) (w 0xeaa209c01d0825 0x741d343ab803a 0x105600e8414874f 0xeb2208c01d0821)))) (q (q (q (w 0x7417e43ad803a 0xbfe00e82fe85fb 0x21c223bc01d0cd5 0x7429c447f803a) (w 0x129600e85648923 0x19d2254c01d10b1 0x7433944bd803a 0xaee00e82ba8987)) (q (w 0x21b2275c01d1079 0x742744507803a 0x14e600e889e89d3 0x249229ec01d0c09) (w 0x743814549803a 0x159600e863c8ac7 0x181a2e0c01d1289 0x7438045c7803a))) (q (q (w 0x33e00e80ce8bd7 0x217a2f8c01d0e71 0x7433745fd803a 0x181600e886a8c03) (w 0x22922c3c01d0b0d 0x745434607803a 0x183e00e8a808c1b 0x2a4230ac01d1029)) (q (w 0x740474617803a 0x187600e87e6811f 0x2732312c01d0cbd 0x7455e4627803a) (w 0x18e600e878e8c67 0xb6231ec01d0e95 0x744d742d9803a 0x191e00e8af08c7f)))))) (q (q (q (q (q (w 0x2c5a1bac01d06e9 0x7458e4659803a 0x18ee00e863a8cb7 0x216a32fc01d0e15) (w 0x7458d4663803a 0x7600e8aae8ccb 0x147a334c7ff0831 0x5943cb451f8456)) (q (w 0x2adc23689b08cd7 0x12c456684e08cdb 0x9dc3f781ca8cdf 0x1d0a0e5c6ab1402) (w 0x19c6287853f08da 0x9dc25f866d01c9 0x12fe35581cb0ce2 0x10c2336c737002d))) (q (q (w 0x118433b86738962 0x106c4d483ff09c2 0x74c30d86710292 0x252c502815b0cda) (w 0x72c3ff81cb0d56 0x251c2a141cb897e 0x1fbc1bc886e87ff 0x24cc2a187ff1402)) (q (w 0x12fe0e584e709ae 0x9ac1348ab70605 0x19b457284be8cdb 0xce426a888c897f) (w 0x19b615683a689ab 0x2c20c880d13ad 0xdac4118a010012 0x15142a1846106f2)))) (q (q (q (w 0x9ac26b893302a2 0x72c27384bf0716 0xdac1bc85b88833 0x72c27384bf0176) (w 0x11844d446718832 0xe1c49982930ceb 0x72c27384d710e6 0x6042dc42938ce2)) (q (w 0x20c185889705aa 0x53c43980db0016 0x27a4338841902a2 0x24c421984bf0292) (w 0x135c14983330fde 0x2d0a0c0c1cb09ce 0xf7c48c4293803e 0x10661f0844c85ab))) (q (q (w 0xc32226cadb05fd 0xb8c26845b980fe 0xc743018635082a 0x150c236896485c7) (w 0xf1c20a431d8a8a 0x5bc0dd46718626 0x1a0e02f81b48cfb 0x27f2236c46d09c5)) (q (w 0x1ca413d468f8962 0x1a563a784a88d23 0x104a34bc1950a0d 0x178c17e46998736) (w 0x16162c2830e8bc7 0x1a76256898b14ad 0xce449a84651659 0x1cba19cc27504f2))))) (q (q (q (q (w 0x80c2ae46bf95a2 0x1ab2371c51d0a86 0x79c32146e7940e 0x15417a464382ca) (w 0x79c10d4047808e 0x1bae50e853e80ab 0x13722abc60b0aad 0xf7c00b46f19046)) (q (w 0x97e25c825e8de7 0x223237bc4ad13e1 0x130a37fc48d05ca 0xf342dd47018ef6) (w 0x1c0e2b486bc8b77 0x1382385c76d0951 0x206c261470d866e 0x85e30582168e3b))) (q (q (w 0x138a38fc3c90825 0xcf4050472b88ca 0x2b14353472f80d2 0x1a7c35186a90d42) (w 0x111429f47398d1a 0x1d7e1158afc8e97 0x21823b6c7d50985 0x1dd624d85690682)) (q (w 0x6001800101a9 0xc2c18682bd139d 0xc9420a40038e2e 0x1dde0a6874281ab) (w 0xf2c1d5478995b2 0x1e8e0a8841e8f1f 0x1ebe0ac851d13c5 0x1d0c1f6846312bd)))) (q (q (q (w 0x50e0a182168f6f 0x1c723dfc5ed0979 0xa7c4fd471d8566 0x1ab237ec6fd085e) (w 0x1a040e047578eae 0xf542f54681837e 0x4043c747c78ad6 0x17f628085fc8f1f)) (q (w 0x1d423e4c33f0ffd 0xeea191c31f0646 0x121a3ecc3b713fe 0x79c28344878eda) (w 0x1db62b484bc8a0f 0x123a3f1c3510759 0x298a3f3c55f034e 0x9ac56a47fb8866))) (q (q (w 0x99c2ab4807883e 0x2036021806e9017 0x27d23dcc2c90f71 0xd6c1c14811827e) (w 0x205616486ec8707 0xaaa40dc96f04f5 0x262c37b446b88d6 0x52c05046f79596)) (q (w 0x1b4c22b86bc903b 0x189618b862488af 0x207e35485710d45 0x133a3b7c76f0d95) (w 0x133e35486af07de 0xdaa41bc9610221 0xb1c249483986f2 0x20f650b86a29077)))))))))) (q (q (q (q (q (w 0x19ee33d8a510d9d 0x190432b82cd0869 0x1c02f8036909f 0x17e2b586ae806f) (w 0x214e18782e50619 0x1ae242cc50f1365 0x159c35d46b98e06 0x1eac599828e8d77)) (q (w 0x216e568895e8e07 0x27721f3c3e7123d 0x13e242fc27706b6 0x9c2430c51506c2) (w 0x13d2431c1d5045e 0x52c431486b8a1e 0x3562b880d490c7 0x233a38fc56b0e3d))) (q (q (w 0x15c417147678ece 0xde0aa803685c7 0x1252061c2450185 0x1ae435b449584ea) (w 0x196e2b4865a8d6f 0x72331c56b0cc5 0x12dc2af401d8ada 0x15b62b686588d73)) (q (w 0x17f2061c21f0185 0x15c4332421f8ace 0x135619984d48bfb 0x1966117822902b5) (w 0xc2a332c717104d 0xe1a376c6ed132e 0x92c2d744f389e6 0x1b1c2b386c88b5f)))) (q (q (q (w 0x1a1c2b3868490db 0x1a1e12a89aa8d0b 0x1a6a2f1c5e30755 0x21b4080843d0ace) (w 0x14f624d853c887b 0xed201bc04b006d 0x13e21dac04b009e 0x1a6435642af855e)) (q (w 0x137234cc6a30ec2 0x12bc37f84e115fe 0x26f4356469b8fc2 0x1a2435086a30d5e) (w 0x43c02281328dff 0x89c248410f8226 0x2206025811290e3 0x1b22445c83d0bd5))) (q (q (w 0x17c35146c99432 0x1b94364845680bf 0x299c35644578d7a 0x1a6c1ee46c98d4a) (w 0x19e411385c68d37 0x1a9435686890d52 0x25441a645c78d46 0x2ae40d888888dcb)) (q (w 0x18a631482fc9113 0x1a84537819514b5 0x35c592488d8d3e 0x222e44586a2911f) (w 0x97244bc3c90d79 0x43c096425d8a2e 0x1ac644b86b0821f 0x211a44bc2cb1641))))) (w 0x26e04e809b027e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,152833727062027),(1,8523382166934332252302),(2,218254266155014),(9,515043509127709532471063355532),(11,133605495619790),(14,544997684231667760),(15,1171591),(18,127558852821160),(27,53199119357154349924098187),(35,8707854109071897878667),(42,170432020135958),(44,370240508544743051130977787889309098033158),(45,563012083009576977),(47,16913268865),(58,673463562802440916150167601159),(64,113809252556943),(66,13825605775),(67,13577312604388663763017),(71,63145347830456800377835441619514777626),(72,1414216051008700466),(73,8966171583096624423118),(77,515043206896254627164032450700),(86,129660319644891343849947155),(87,64079857652130375701569672),(88,8117414157133615882380),(89,16309379303),(94,1139547611231772903),(97,1878064819844915225),(103,12987232991552560046177),(106,12987016787981905428497),(112,1094501717742616780),(114,9298253511567613362332),(117,13356005721448724906026),(135,66498963705985443386523794),(136,123709286916303),(142,76473561115163589048770715),(152,71334740757916602867024011),(155,85772108693537),(156,85772108308513),(157,9298280541963685781730),(161,132506251927705),(166,123708548259985),(169,222104838832168),(176,1612355193965133865),(179,9187577555674530676905),(187,14027399191),(188,170431214927894),(190,103365435777184),(192,136905372737697),(209,63140926257732844179407098236942032968),(212,138555110064257),(213,1094503917571096749),(215,1080994214576455824),(217,66800715464475091397607563),(229,136905372737650),(230,14094327960),(250,13577871061738244931632),(253,916142128071627735384957280306),(259,8634116679520659046607),(267,132506251952285),(271,563016481593196636),(286,133605495578802),(288,9298240005718076661856),(302,1139544311152943261),(303,1139543211641249949),(313,220457719136328),(319,131956831289383),(323,1085481323139809415),(325,13490135175),(327,1085484072322023622),(329,127007485714570),(343,1099011913835552919),(344,13356005721448725045327),(346,127007620407462),(349,827043686533867342118183862342),(353,1085496717511073962),(360,101166680875153),(361,8634067138824709456076),(362,9335142496116747673801),(363,138554573062273),(364,4722803382066446860314),(365,1630361895557636173),(367,63145794036037720617211347521329856569),(369,15200626076826045120544),(372,614091105900292572028834799814),(381,12322906976431257542726),(382,1504246261309063182),(383,1504246261309030414),(384,3440768),(385,123709756604576),(386,14094573769),(398,1121528812528042168),(401,1747449987371507729),(403,8301940144665800146977),(412,76473708761182573151494313),(413,73450877631245545411035336),(416,3383424),(421,1080987069898670224),(422,12987016787981905813536),(423,1080987070167130256),(428,4206235996809310306322),(431,120960977617043),(439,61479310120983581885907971940762877992),(442,2596455474971368998528150712025120),(448,6604655040650330390664),(449,1098999270056042644),(452,115462009725075),(454,16309305554),(462,1094498419342008529),(463,4427619444241717592088),(467,1558296054712647754),(468,576511335945879578),(469,1558296054712582170),(470,1558295504352788506),(472,13288923274),(473,203417436708962),(474,986403230782185611),(479,990912328102002771),(487,1837537373954220104),(492,37480131907821365445066780),(494,76473450479738995181469900),(499,9335169527061702992077),(503,131957099831405),(505,15101141137),(509,16644964481),(510,128657490829387),(511,9298280542511964856504),(512,720662262310920328),(513,563013731606028348),(514,139104933011625),(515,12765628834750780792858),(520,12987084341976316444752),(521,12987084341976316444704),(522,12987084341976316379168),(523,12987084341976047943712),(524,1089998118517973149),(526,13208814579225824387170),(541,810742501195522185),(542,9298276025714439364635),(544,13208544363248182157350),(545,1010267275124060900622499700743),(547,127008761233542),(549,4612231017210325647389),(550,100953866267494516076961806),(555,6774948801943641015287354764525582),(556,131955220553809),(557,37783396483989687744757812),(558,123709890822301),(559,4427736553227272642616),(565,8523332621290513440904),(566,1121528812326690992),(567,9187564045424129376432),(571,563016481593032760),(573,9150666051479267508390),(575,70372502683670),(579,576519582752784426),(584,576527280542253112),(586,1117025214175879373),(590,75264192078228706078015510),(593,37783101318056363772248104),(594,3539072),(595,33853944816845430664527916),(596,3408000),(601,1139539912234213546),(606,3506304),(607,136905372737755),(608,623996742093032377854448730280),(609,3473536),(615,111230473644551595707138096),(618,72846451650959024357851345),(619,16980582641),(626,1085495067505197165),(628,940939013525417482116043333661),(629,100957333674368742474727496),(631,123155504037921),(633,134706483716294),(637,170438396108856),(643,70376462041114),(644,36272091640008665385730100),(645,1139543212648317117),(652,1058466322915647630),(653,111834825621627466419028018),(655,16711852213),(658,1139547061408850093),(659,1117027414004105366),(660,1135041812513841332),(668,4722929492202801938461),(669,139104530219221),(670,37783101309056311879794717),(676,6774587278111916776881606179225670),(683,139104395993248),(688,1139544860908814445),(689,576514084523606048),(690,563012083009781840),(694,544997684231733304),(697,213856219643910),(698,936862532081139847),(699,216055242899462),(700,3121523),(701,213308745809960),(702,222652312666118),(703,224851335921670),(704,224853617901608),(705,3449143),(706,8634058125027579117706),(707,3394610777814605316122),(708,3547451),(709,12684861564),(712,3514641),(713,1094501167986753736),(714,216057524879400),(715,3318039),(716,3318043),(717,218256548134952),(718,216059672625224),(719,117581244339748101895807014),(720,3187015),(721,990912328437547147),(722,3219787),(723,120410684342406),(726,70375656734734),(727,14020102025498824892461),(728,3547439),(731,218258695880776),(732,936862535235281035),(733,1094445086584561693),(734,576514084792107040),(735,3547447),(736,576524531696156754),(739,9150666050929377345680),(740,133605831172274),(742,130307833077937),(743,3318091),(744,139104597278893),(745,222656742391880),(746,1090000867430719627),(747,563003285842886688),(748,132506990682320),(749,224306009833544),(750,136905574211810),(752,32039633624114613744893962),(753,27808651518889292021841934),(754,133605831172242),(755,38689205310393034637312017),(756,1414216053290786842),(757,576514084792041504),(758,3514703),(759,138555109933185),(760,2951834876849242325006),(761,3514721),(762,1918659564042247618570),(763,3416411),(765,3514715),(766,508960090113040416),(767,1085496717980950733),(768,563016481593065532),(770,70372771119130),(771,601692661014597148005957599258),(773,132506252288160),(774,12987052816778924785689),(775,544988887132012576),(778,544988887400448032),(779,28455182449),(780,3449191),(781,132505983885488),(782,70375925317682),(783,121509726716039),(784,15503843478),(785,2973999),(786,4612194984015663063088),(787,7708187196958688130282974519984208),(788,1634850650502807566),(791,114363102019722),(792,37480832969660159670714408),(793,4722803382066648186909),(795,129207784521866),(796,70371965747238),(797,576522881690361873),(798,70375656783886),(799,70372771053594),(800,127008761307302),(801,4280162595689189474346),(802,986402131404865678),(803,70376462188570),(805,62871485144761566481203340),(806,8195009592078595304595239553302568),(807,1058466873409249419),(809,316950433453554850310979813432),(810,13872496542763753201752),(811,127007486197902),(812,12416549017),(813,563013732679901276),(814,76473708761179823231574216),(815,576527279736946744),(817,563003285641101341),(818,116562125267079),(820,1035951624186085576),(821,463898252228608014),(822,1558357077675171922),(823,1085496716772851885),(824,106390194929469433955590176),(825,1085497817761079469),(826,136905372786849),(827,133605831188693),(829,1080987069696835665),(830,1360118426768850985),(832,11142914413083662532622),(833,71333560125763489681776779),(834,1135043455203942416),(835,139104530170037),(839,9187564045425672847533),(840,116562259968150),(842,3121280),(843,70375925235738),(844,12987624843750588809241),(845,76473450479738995181469876),(846,9335137998014946705584),(856,9298140911124588765262),(858,126457662259239),(859,940910601039015841510602686524),(860,1139543211641512124),(861,1117005965943611470),(863,76473450479738445022986409),(868,113648177664733993184927800),(872,136355549806721),(874,1360215745761771534),(881,139104932823221),(882,13392845157603515949088),(883,139104395559032),(884,16309248198),(885,1121530463070601422),(886,1067469673812541582),(887,1720391),(888,1085497268139466964),(889,1139544311488815310),(890,2941231),(891,1139543212648005808),(892,1058459725644046478),(893,3449209),(894,73450914556265487023046834),(895,9298276029017135185952),(896,3022976),(897,1085484072321990795),(898,131951059804241),(899,3099395317540793450536),(900,3481959),(901,576524531696025650),(902,1085497266461343889),(903,9150666051479267770566),(904,133605428519114),(905,13960339591),(906,127007821758663),(907,116562259992721),(908,166033168400426),(909,127008761307270),(910,4722852930459380867114),(911,12987070831177367224352),(912,166033436835854),(913,1135043461982617785),(914,63145794622824019616750662465285308460),(915,123155772473377),(916,14027399318),(917,1085494517749383337),(918,12416606354),(919,72845344589573134576918664),(920,9335043381186522202252),(921,15101296793),(922,1139547611231568050),(923,132506252337312),(924,72544183262030423676649504),(925,2892123),(926,1013431426891784399),(927,139103322103968),(928,127007553347786),(929,139103322218696),(930,1139531116141191322),(931,139103322202272),(932,3481903),(933,1121530463137849543),(934,139103053766856),(935,3416445),(936,213310893555784),(937,139104933011640),(938,1139547611231699122),(939,16913465473),(940,114363102470286),(941,1139543211977187537),(942,139104933011688),(943,136905507012789),(944,16644833409),(945,1139543210634641553),(946,936862535235272838),(947,1053963273782313099),(948,13208413754460270542886),(949,128650578813027),(950,28723617905),(951,8634112177563386011744),(952,66196252509633430609363084),(953,1117019166458519654),(954,563013732679901244),(955,1139534415615172753),(956,9150670557827942449320),(957,3481969),(958,133605831123122),(959,1135030266030686301),(960,1135039063399211180),(961,83571004678233),(962,1414199009651957786),(963,3449203),(964,139103321661585),(965,6494024117452704669832),(966,120410819051670),(967,1558298803491651613),(968,120410684883144),(969,170432020283430),(970,113812742193233),(971,225203073663025166),(972,229707772936142854),(973,1918659564040838266886),(974,1693419988130209817),(975,138555109056627),(976,3416435),(977,15101296785),(978,166033436753934),(979,13651153631026661179442),(980,38689205305894383349137437),(981,132505379938511),(982,196819494387782),(983,9335174029561348718773),(984,127558852665510),(985,129207784136843),(986,1058466322848465038),(987,9335137995815923720368),(988,1058470171944542347),(989,13577348635934461796369),(990,12013715603),(991,2744448),(992,1035941177348661382),(993,126458870366247),(994,1139531116543705242),(995,563003285104230429),(996,1085491220087267537),(997,1139544862318485724),(998,1139531116342493384),(999,172631714603050),(1000,1013431426086076573),(1001,139102986403957),(1002,3481963),(1003,139104933011682),(1004,990912328638890130),(1005,1630362445917413455),(1006,3416427),(1007,517973337956999224),(1008,129207784546474),(1009,1558361475654434842),(1010,139102986403949),(1011,9335115480016877224109),(1012,1085497268072218825),(1013,9664323599),(1014,123709756661920),(1015,132506252443855),(1016,1058466323049865370),(1017,14020088508102268911676),(1018,13893181590),(1019,133605361270938),(1020,13577938607485915627568),(1021,9335169527061703123174),(1022,114363102093451),(1023,123709890977992),(1024,1058469622188753101),(1025,114363102478537),(1026,13825605647),(1027,136904298954953),(1028,9150670557827942711496),(1029,139104395993277),(1030,918828892453724301),(1031,10403102867),(1032,7416298266895443984529),(1033,197366095593494),(1034,1058466322848489614),(1035,16711614569),(1036,1121530463741853896),(1037,1089990970819862732),(1038,7674638252319962136712),(1039,16107962497),(1040,6383294111765882896523),(1041,132506252378321),(1042,128107333427404),(1043,114363102011527),(1044,15101173920),(1045,136905573728361),(1046,16309248150),(1047,139102986346675),(1048,13577366650333306880080),(1049,1058466322915647686),(1050,1139544861244612796),(1051,76473745650164372164190415),(1052,1103514964244193426),(1053,1062978718434410635),(1054,138553499271261),(1055,563003285842837578),(1056,9298244509318241820880),(1057,132506990739625),(1058,13356005721448725102666),(1060,1121528813870252208),(1061,127007687565462),(1062,12765709902292852490266),(1063,8929264576999940276363),(1064,1139539913509396685),(1065,113813212414094),(1066,13577312604388730871887),(1067,12987052816778052313120),(1068,76473745663680669208248497),(1069,8892344070006086434985),(1070,9298244509318241714380),(1071,139102919499930),(1072,1139544311086096562),(1073,103365435662481),(1074,139103322103961),(1075,15101198489),(1076,1121530463809020113),(1077,1139547611231699154),(1078,1135043460169998426),(1079,126457931743432),(1080,576527280542253081),(1081,1720455),(1082,1058466322915647623),(1083,9335151511563212128460),(1084,8892389113150192607367),(1085,828759099734991001),(1086,15906644173),(1087,986399382424469655),(1088,119857170497679),(1089,136904701657257),(1090,508960090381549647),(1091,136905574195431),(1092,1139547611231649965),(1093,9298167939321503023136),(1094,13356537211083390828642),(1095,6789108968389117878408),(1096,1139544312227045589),(1097,8670983144970466771151),(1098,132506990280809),(1099,986402131270672523),(1100,15503868111),(1101,1121528813870252141),(1102,133606166667471),(1104,1121529914053157077),(1109,132506722107553),(1111,120960976576539),(1114,139104932503705),(1118,76171182131347190535807180),(1119,1135039612953878697),(1120,1094503917571063974),(1121,76473745650166570851860680),(1122,1228883),(1123,16711614581),(1124,1139543212648267957),(1126,544757697290793403921059741836),(1128,1062978719844114637),(1129,139104060407965),(1130,139102986149997),(1131,132506990542993),(1132,1139543212648169617),(1133,139103053611165),(1134,76473450484245341574242449),(1135,1666456664415027250),(1136,61147003124512628533347499552801423432),(1137,133055538430150),(1138,133056410894537),(1139,132506655146185),(1140,1666456664482406450),(1142,136904701657289),(1143,15503794326),(1146,132506990485680),(1147,16309198998),(1148,15503401095),(1149,132506722107537),(1150,132505110978665),(1151,12081045649),(1152,12684951709),(1153,9298276039463032750258),(1155,1085470876638642321),(1156,128108608643282),(1157,15503868105),(1159,1094503916765421707),(1160,127008761258150),(1162,15503376519),(1164,133055538405577),(1165,9298244509318174605513),(1166,1089994819513163936),(1168,121510733349021),(1169,16980091048),(1171,136904768807138),(1172,1085496718383489169),(1173,9298280542513911201996),(1174,11544125595),(1175,7416311777694326096007),(1176,9298280542513911357661),(1177,1135044011537342665),(1179,1080981022584717456),(1180,9335110968169972957372),(1181,16712007833),(1182,136905372786914),(1183,1094495670428213395),(1184,76169115848285464615452828),(1185,1135044011537080521),(1188,1139539913106366621),(1189,16712081577),(1190,132502963167313),(1191,132502963200081),(1193,9298172442926029996188),(1194,53199119357155448965939336),(1195,544755279439118145865691332752),(1196,1121529913650503881),(1197,15101296797),(1198,127558852821199),(1199,1085495068646342832),(1200,1139547611030405333),(1201,1058459725174284427),(1203,139104597401773),(1204,1103511116020621519),(1205,986399382491603098),(1206,76473708765686172778922184),(1208,114363102224523),(1209,1058470171206344843),(1210,1139543212648366256),(1211,14020088512500852293692),(1214,132505044336841),(1215,16308682899),(1217,8634058125577939419337),(1219,12685041810),(1220,132506990731433),(1223,224308023312483),(1225,557128634464950065476003823750),(1228,133604555956371),(1230,123709823811791),(1232,14094557385),(1233,133605361311945),(1234,139103322202320),(1236,16712007841),(1238,1139544312226742453),(1241,9335151511563211866289),(1244,116009685147786),(1245,13892763783),(1248,14020102025498287898653),(1249,123709018407069),(1250,12766200854575686836250),(1251,120960977551507),(1252,16711622828),(1253,70427603630808318149271692),(1256,9298172442926768193692),(1260,85222285721734),(1261,435806883542358030672054009992),(1263,170431214977046),(1265,9335151511563211866284),(1266,13893165158),(1267,115459123921030),(1268,1135028616763613340),(1269,231454110662726),(1271,14094106770),(1272,1139540462124204220),(1273,13577348635934797389872),(1275,905307647808536721),(1276,9298244509318174744777),(1278,1121528814205984944),(1279,111610900471954),(1280,132506252443860),(1281,1139544862318485692),(1282,16712097973),(1284,70730683825116942402420937),(1287,132505379938449),(1290,199018853261410),(1291,138553095626845),(1293,515045322516402917370663878790),(1294,128108541395150),(1295,1466515),(1296,166041959661582),(1297,828755250907390087),(1298,132503232192680),(1299,16174710961),(1300,132506252353551),(1301,136905574121644),(1302,15772475506),(1303,8634058125027780444298),(1306,896308694488260742),(1307,1139539913106628796),(1309,900812294585450633),(1310,8301989711201145553064),(1311,6789217058629136621704),(1312,6936804533563976482933),(1313,1121520016569073824),(1314,13208386729564038815782),(1315,1058466322848104590),(1317,10805313552),(1318,88518270001231),(1319,129758144512172),(1321,134155989352568),(1322,1098979471732318311),(1325,13355924648408021327914),(1326,103364830896177),(1327,106390084321065885076029457),(1328,10805714972),(1332,16309248135),(1333,139104932765880),(1334,16107307057),(1336,15503081578),(1337,16711999657),(1338,136905372401833),(1339,170432020283414),(1340,9335137981520594567344),(1342,1121528813870399656),(1343,1139543212782157992),(1345,10469728283),(1348,1630433370859986986),(1349,132506722099345),(1350,133606300934345),(1351,133605361328329),(1353,103365905481785),(1354,84122774159498),(1355,41875225666782005104206695762565955729),(1356,1630371792169033826),(1357,1824026575072108616),(1359,224858248519724),(1360,196819561537634),(1361,123709286514833),(1362,1058466873409659027),(1364,1085487920612253835),(1365,1121530463808970936),(1366,1085497267669303441),(1368,1085496716705767594),(1369,123705796829329),(1370,1558298803491717149),(1372,1139547611231649980),(1373,1747430194014388253),(1375,170432422887465),(1376,6789217058629136621718),(1377,3422904359),(1379,3911169165217732329512),(1380,1139544311153205436),(1383,172630506700850),(1385,1085494517279621265),(1387,1139534415615631505),(1390,66497856824778177679360139),(1391,1049431081818857606),(1392,8265136755452319170704),(1395,66497856833787026402918545),(1396,134702188298408),(1397,14631002247),(1398,66196547657538609962229900),(1399,120407060603014),(1402,9298244509318241558704),(1403,9298212975316300472413),(1404,222657211752454),(1405,91882384153824787821821968),(1408,1612351895698735207),(1409,1053910490579599466),(1410,139104395698353),(1411,1139544862251368629),(1413,14631010331),(1414,131953543487632),(1416,1058466322579603590),(1417,1139543212648358057),(1420,1058470171944542346),(1425,9335038906177552965786),(1427,139104530112690),(1428,56825306493165181198278796),(1429,1139531116342124698),(1430,76473708761179823500034248),(1433,936862535571259531),(1436,1094498418536603798),(1437,1035948325114331336),(1439,623997044361407779714067169424),(1440,1049465170840576134),(1442,8523332624589384106118),(1444,1013430326843285711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2259379,get4 s2259379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2259379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeea09fc033015d 0x21cc167838b13b2 0xf3a423c71106c6 0xc562098417062a) (w 0x25f21e7c87313cd 0x105e14187ab1666 0x227e46d86b904f5 0x1d02451c0b903dd)) (q (w 0x22641bb81111666 0x72c3ab48a5851a 0x1ffc35085bb114f 0x117434687430d5e) (w 0x19844e048a989ce 0x1aa41f785690682 0x1abc1e180b31152 0x2ce22e868d0e86))) (q (q (w 0x13a2225c1e70895 0x198435584a90bee 0x16243ff86a10682 0x1abc3548569094a) (w 0x1a3405988a98e86 0x126432948ad88ba 0x194e27184e108a6 0x22b4498844b0d59)) (q (w 0x1ffc35080b30d56 0x117434687430d5e 0x1ffc22586a08167 0x1ab422e868d0d5e) (w 0x1a32456c6ab0e86 0x19a2454c45d1152 0x2cc0c088b18e6e 0x22a645488ad1167)))) (q (q (q (w 0x1cdc45487ff002d 0x1abc1e189c0915b 0x139c453845d0d1a 0x22cc40484991152) (w 0x1a5420d87430166 0x22a43a184e7114e 0x16ec35040b3915a 0x15a422e868d0ffe)) (q (w 0x2cc3a186af0d52 0x4fc3a146959152 0xfb41fa8157045e 0xf7c00b891c827f) (w 0x22b639f88a78e86 0x20c2459c2b305f9 0x203404f48318936 0x22de2338742901b))) (q (q (w 0x1afa31fc1950c7d 0x56a35fc4ad1122 0x2d143a04891880a 0x139c49947418e26) (w 0x1f9e25a87e69173 0xbbe4fe82ef1091 0x11b613d87ab08d9 0x1d4c202820302b5)) (q (w 0xfdc56444059572 0x22ee45f8a249093 0x1012465c1950e31 0x23441ee44059112) (w 0x62456f43dd895a 0xc6409e85629113 0x1c0638084d2827b 0x1b2223ac73708e9))))) (q (q (q (q (w 0xafc31b48cf8f3e 0x51e0a38ab291a3 0xba22bac01b0ae9 0x25c424948eb8f56) (w 0x15ac58148f1859a 0x25c402b456f8ade 0x1fc3fe82c100c2 0x5360a6830280c3)) (q (w 0x61e224818708f5 0xc0e35785650d51 0x9ec14f84f311cd 0x1d7413d895910ba) (w 0x118417788a1110e 0x1126429827a85df 0x5c279c28d0e81 0x159444e87aa8acb))) (q (q (w 0xabc2a147fd802e 0xabe1ae85110716 0x2ac415f866f0331 0xc14437466f8652) (w 0xa361468448860b 0xa32224c73b074d 0xe1a39dc89906ba 0x95c0ad474b8e96)) (q (w 0x111405c839090bb 0x14fa1c8c4f509f2 0x14fe20f89d106fa 0xe3a013c02700e9) (w 0x1f2421140759682 0x1ee458c489d883e 0x23ce18b87c69143 0x1972482c60b08b9)))) (q (q (q (w 0x152c276465d84ea 0x78c1aa84f08a97 0x18ac31685730b6e 0x5cc26484ab0c62) (w 0xa6401e80110342 0x16c452281c10c72 0x1e842618709094a 0x109c24382dd0952)) (q (w 0xf612686008023 0x1ff20b9c7bf05f5 0x2e40f541e387be 0x2c9c1ae882f0716) (w 0x1d720f1c1e31402 0x38214cc405116e 0xb76452801707b6 0x5a17dc36b13dd))) (q (q (w 0xb541a44355873a 0x181216ac2ed167e 0x10c21cec569049a 0x143c44885dd12ce) (w 0x1f6a14cca050532 0xe8c38543db8932 0x14040f386010c8e 0x177646086aa8957)) (q (w 0x90c3ea83db0ab5 0xacc20385870bf2 0xf1c3a842b3832a 0x1a432543c7878a) (w 0x1aaa1edc32b10a6 0xfac39845878fae 0xfa41f280e08bf3 0x17262e486aa8c57)))))) (q (q (q (q (q (w 0x1c2a316c1dd03ce 0x18c60f38507115e 0x10341c9845b0c4d 0x140423b8537081e) (w 0xd0433086510c06 0x183c351456b8ad6 0x1d4c355460f8d5a 0x15be2b8856e8c97)) (q (w 0x107c48289531161 0x139c44e84350276 0x1cc626b81cb0302 0x1b7636e856f0d9a) (w 0x107a3a8c14f0aad 0x1aec35e4753802e 0x19a41aa89308d77 0x1abc2b486a88d7b))) (q (q (w 0x1e860ca86a68ad3 0x2c022b7c56f0d99 0x20ac37ac7190dea 0x8ac10085428f7f) (w 0x74c0eb85ef02b6 0x1f5e26b87608bdf 0x9b42ab45ef8bde 0x7f40ad45ef8bde)) (q (w 0x1d5a415c1d303ae 0x227443648918302 0x20ac2a18756914b 0x75c0e98ae90bde) (w 0x20ae50f81ea8bdf 0x9a45218aa3161a 0x17bc0d482d704da 0x7b442c83fa85af)))) (q (q (q (w 0x17bc16b89b30402 0x12dc42d8ae885af 0xfec41184e10972 0x1edc1fd45ef8a2a) (w 0x17bc27a855d0862 0xb5c0f681eb0182 0xba617480168183 0x13d63a187b70542)) (q (w 0x17be0f788a30f79 0x20d420d84e309ea 0x80441789e304e2 0xb5c060815903fa) (w 0x1ebc14c81ec8183 0x20aa060c0c109ae 0x29e2100c6d10f5e 0x1ff421844f584ea))) (q (q (w 0x19de13d874d0cee 0x19ac0ae82b50ee5 0xcbc40281770f2e 0x1ba417441778686) (w 0x5dc27184630542 0x13d4415882f0cee 0x80426b82d703ba 0x3062f780c10f42)) (q (w 0x604211417780be 0x8062b48a290eae 0x9c427381fd03d9 0x15a43ab81810396) (w 0x30616b80c102ee 0x3060608a1f130d 0x118409d875f0869 0x22ec177843482ef))))) (q (q (q (q (w 0xffa0f6c13b02ee 0x1d5c0e58a4309ce 0x7f602f889104c6 0xb5e36d85670db1) (w 0x1e4a174c89100bd 0x1e840e085ab0b06 0x594352432f8396 0x139c21a813b065e)) (q (w 0x9c410e87570396 0x17c0fe820105d2 0x10d409d86a483fb 0x80602f81cb09ce) (w 0x290c37842e982ca 0x114c24c815b0456 0x72c21386f50906 0x8040dd85a90fba))) (q (q (w 0x75c26282e90dba 0x17c0e1889103a6 0x1b7a100c7a103fa 0x1082174c6e10ace) (w 0xcbe19984751082 0x296c21387530d55 0x13f435543438742 0x1aec1a188a487ff)) (q (w 0x1c642d487dd065e 0x70c44881d705ae 0xba40fe87a100be 0x10f420342d78402) (w 0xf0c3ff845d10da 0x6f42d485f7083e 0x1e840e1889100ee 0xba40fe81d90d0a)))) (q (q (q (w 0x17c16b89f90402 0x10843ff820683fb 0x27e40fe86bb0666 0x17c448820105ae) (w 0x1d0c1ef898283fb 0x1d6c34f81fd07e2 0x78c355420183fa 0x8043f7869e83c7)) (q (w 0x81e3eb81fc8403 0xa8447542018402 0x27c216bc47904ee 0x1212174c4e111ea) (w 0x188c241432f8c52 0xd0e0b284270382 0x157a1f8ca8f0d55 0x20d400b44078de6))) (q (q (w 0x80417b85170d0e 0x12e40ad81fd040e 0x81c10082f7080e 0x29fc0fe440783fa) (w 0x15742908a0088c7 0x1a9a23ac1fd040e 0x8040fe8a830566 0x1a2c11387de8567)) (q (w 0xacc36186c70d82 0x219c24c81fd09ae 0xfd42aa88230f6e 0x11d41e183df07da) (w 0x1aac231820703fa 0x1f6c35042b3880e 0x6f42d487dd0d4e 0x80417b87a1100a))))))) (q (q (q (q (q (q (w 0xacc0ec81c30932 0x7f415985cd134a 0x76455642b3840e 0x7f419f89f0880f) (w 0x2712231c2070566 0x176223ac6a11506 0x248c10382b308c6 0x292c21042b383fa)) (q (w 0x118e20480771452 0x11e60fe880b040d 0xcbc1bc82d307f9 0x126425b83110aba) (w 0x262439587b712be 0x75c35382f708ca 0x1a8419d86aa865f 0x216c3ed834304ee))) (q (q (w 0xbdc17484f50932 0x7042d487dd0d4e 0x80419786a502ca 0xacc0eb847903fa) (w 0x118a0e0c7a1040e 0x13d40e0885b07da 0x11e410381d70402 0x15a40e0c1fd0566)) (q (w 0x201439f856883fb 0x87427f87be8403 0x120c263845f0c86 0x109c37a85a90fba) (w 0x1b5a103c52d0e32 0x81a159c6cb0ae2 0x7043d086a514da 0xcbe0e0881e840f)))) (q (q (q (w 0x1d0c1f988ed040d 0x201c43e88c2840f 0x1aac21a82070abe 0x1a9c0e0832f0532) (w 0x108c56b841e840f 0x1d1c1fe433b82a2 0x29b4100869f0be2 0x1e8439f84230622)) (q (w 0x99c10342018382 0x143c0b3815a8687 0xd0c10041678eaa 0x146c5804201865e) (w 0x1e1c44182b3084e 0x8ec2e285c30e12 0x59c355843503ce 0x1e842b7815b0462))) (q (q (w 0x96412181c10182 0x802060c20704aa 0x2c1a060c0c10676 0x3041fd41678a2e) (w 0x2092060c1fd0382 0x24ec41484231486 0xa6447141c18466 0x107c1ef8743053e)) (q (w 0xcec39f89370846 0x14fa0fec5690846 0x24c4219842309aa 0x12fc20f890509ce) (w 0x3040fe84d70396 0x7f6403827a8397 0x26a423387431271 0x72c135826714d6))))) (q (q (q (q (w 0x72c0c085690182 0x25cc468881a8403 0x9ac53588371142 0x15a406082990866) (w 0x81e10081cb0302 0xbec4d480091681 0xa641358a6b11c6 0x81c0c082010ad2)) (q (w 0x21440fe42078396 0xa64219820707be 0x8042b4826b14d6 0x6060e581810182) (w 0x2a343ff41cb8eae 0x1a741fd41fd802e 0x80612a81810182 0x23243a1826d0c15))) (q (q (w 0x81e0e582010182 0x5641f68a3d0845 0x8041038b0d02a2 0x2c340a8841f0396) (w 0x8060e58201040e 0xfea103c42f149d 0x96437b42998302 0x30414c815b03a6)) (q (w 0x8060c087570402 0x8040e58b130531 0x1afc3fd429f8182 0x72c14f82990672) (w 0x60606081810402 0x6a40a7813f083d 0x229c2af413f8302 0x8a40ad84b50397)))) (q (q (q (w 0x248c432814f04e2 0x6bc0e542018352 0x53c09f89230402 0x6040d4878910ca) (w 0x1d440c0413f8182 0x1ccc0c041a9827e 0x187c1bf89928397 0x182c0a1882913a2)) (q (w 0x2624203815b0452 0x4fc0c0814f113a 0x1232100c1cb0352 0x1dc2f182ad1212) (w 0x117435d8377087a 0x23d418883331046 0x8040e984e109be 0x227443681cb0786))) (q (q (w 0x3042038685029e 0x72e0d48181027e 0x3d407c80151325 0x8060a7815b0452) (w 0x8040ab822f1281 0x9ec1a284d906fe 0x182c0a1841f10ce 0x6a40e584b1095e)) (q (w 0x4fc0608181029e 0x182c45887328183 0x30409f8181029e 0x3060c0814f0382) (w 0x5645028433149d 0x606060881e827f 0x3040c084d700bd 0x281428f892a80bf)))))) (q (q (q (q (q (w 0x1cd4355418189ae 0x4d448384ee8353 0x30402f87608383 0x1bdc0e98a4e80bf) (w 0x135c3d740c1895a 0x8064bf86aa8397 0x255a14cc05f0e01 0x814101813305e2)) (q (w 0xa9c51d80f48407 0x8160ab8a3f0192 0x1aba14fc1d11009 0xa9e346833b049a) (w 0x1abc2128a4f07dd 0x150427f851d09da 0x1c0426884530932 0xc043c386a908b2))) (q (q (w 0x2acc159c6a300be 0xd0431a81e70456 0xa9c15942fb80be 0xd0431a81e70c0a) (w 0xa9e02f82fb0456 0x1a8c2ad845903e9 0x1aa419d82550a3a 0xc5c35141f580be)) (q (w 0x5d43448299029a 0x63c3c981530446 0x1abc126823b0372 0x2c2c07e857d03ea) (w 0x1ec354868d054e 0x162417d869f00f2 0xc0425286350b06 0x17c0f8834103ce)))) (q (q (q (w 0x23cc0fa86ae829b 0x1a8c09a83410c6a 0x1a3434f86a902a2 0x7640a6805f028a) (w 0x2014355829f0386 0x5d627f8a02829b 0x1aaa0dcc7830d59 0x7a435541f586c6)) (q (w 0x88e28986aa83d3 0x1aaa14fc4f70d55 0x10bc35542a789f2 0xbee27385228567) (w 0xdaa197c4e70869 0x17c209433989ce 0xd1628786aa8687 0x14d21b1c5150d55))) (q (q (w 0x17c29b436b80be 0xd761ae86aa87db 0x1aaa1b0c3610d55 0xd9c355436986d2) (w 0xfee02f84d086cf 0x1532203c05f0999 0x17c2a9441380be 0x10d602f854e885f)) (q (w 0x104220ac05f0829 0x17c2a8441180be 0x7be27381ee887b 0x134a22fc5110d55) (w 0x139c2ea446380be 0x11e63fb86aa88cf 0x16f2219c4e70865 0x17c23f44b180be))))) (q (q (q (q (w 0x12d627388e288ff 0xd0225bc53b0d55 0x17c248434180be 0x129602f84a48923) (w 0x12a2180c05f0601 0x17c25e44a980be 0x12fe02f84c2897b 0x13a2261c77d0d55)) (q (w 0x17c29c44c780be 0x134627388e4899b 0x250a269c6e90d55 0x139c48c44d589ce) (w 0x13a6273896c89b3 0x1aaa27ac9990d55 0x24fc35544f79346 0x13f62f286aa89f3))) (q (q (w 0x1702287c05f0ac5 0x1d54355451180be 0x145648186aa8a27 0x17aa28bca690d55) (w 0x17c302451b80be 0x17c30386aa8a3b 0x148641686aa8a3f 0x1872047c05f011d)) (q (w 0x2f4355452380be 0x14d602f8632817b 0x18f229bc05f0c71 0x17c0d1453980be) (w 0xb6602f82d88347 0x191a0d5c1ab0d55 0x17c1ba453b80be 0x149e273852686eb)))) (q (q (q (w 0x149229fc05f0c75 0x164c355452589ce 0x39607286aa8a9b 0x197a2a7c05f0f51) (w 0x17c4e0455180be 0x156e59386aa8aa7 0x1aaa1f3c4e707cd 0x17c2f345639672)) (q (w 0x5e00b86aa8acf 0x1aaa2b4c05f0b59 0x24c355438d871a 0x15be38886aa8127) (w 0xea2070c0e10d55 0x17c2dd43a980be 0x17c33845718d56 0x16a643586aa8b27))) (q (q (w 0x1aaa2d5c75d0d55 0x139c29445ad940a 0x16ee37e86aa8a53 0x1aaa283c05f0a0d) (w 0x17c24345bd8ebe 0x170602f871c890f 0x1c2a267c05f099d 0x218435545c380be)) (q (w 0x1736273884e8b8b 0x16ba2eac4e71071 0x223435545af80be 0x178e42386aa8bb3) (w 0x194a12ec25d0d55 0x17c34b45e580be 0x17ae02f86c88bcf 0xc522f7c05f10e1)))))))) (q (q (q (q (q (q (q (w 0x139c454431580be 0x17de02f888a8be3 0x1aaa302c90f0d55 0x159435546079092) (w 0x182e02f863e8acb 0x233a1c8c3910d55 0x1cec355461d80be 0x101620286aa8c3f)) (q (w 0x1aaa157c2af0d55 0xbbc355462391ee 0x4f602f813c85df 0x4220cc4e70831) (w 0x8f4355401180be 0x5ce02f8172847b 0x1aaa16ec2dd0d55 0x139c16a435586aa))) (q (q (w 0x12ae02f84aa85ab 0x18c2314c62b0d55 0x26b4355405f80be 0x59e0b386aa8c57) (w 0x1aaa0fec1fd0d55 0x139c0a64207840e 0x139e4028680829b 0x8fa318c499085d)) (q (w 0x4041e6824d011e 0x4060288adc811f 0x1aa4351870507f5 0x1a9c3b58a14847f) (w 0x44c09743cd8d4a 0x1c43ca41138162 0x18e60f3847e8c67 0xf231dc1e70bcd)))) (q (q (q (w 0x12d400b463d87aa 0x5243e8895a8c7f 0xf8426c80168c87 0x108c20f845d065a) (w 0x118e40b84628c8f 0x191a329c3e1002d 0xf2428d465f8292 0x12e40e982e88cd7)) (q (w 0x2c1450144b984b2 0x22404f467192ea 0x23ec23882a905ae 0x1bdc44f8a0f15a6) (w 0x135c005800903b2 0x8bc0ad400984b6 0xb5e32c80f48113 0x1b40628129016e))) (q (q (w 0x96c25c800909de 0x4d41fb83eb07f2 0xc440e40098016 0x1b60ec8a0f04f6) (w 0x1b406b80c705ad 0xb5e0ec8762816f 0x1bc35180b70271 0x2439384b905ae)) (q (w 0x3e2004c1350016 0x95421d406f8052 0xdfc32c827101f2 0x1b4018880c816f) (w 0x4e405b8a0f04f6 0x1c9c16b81d90d46 0xa7a036c4b9026a 0x155421882a1096a))))) (q (q (q (q (w 0x283c1748ad311f6 0x1cb41fc83f704f6 0x76437b81c10012 0x1b412d84ef07d6) (w 0xa8c3b2863e8013 0x8a451f8205005a 0x2de13d81d9144e 0x12e405b865904e1)) (q (w 0xfdc09a825b0012 0x2603683f907d6 0x5740b289110d49 0x85452e853680db) (w 0x12942df819500da 0x96c09a832f03ce 0x1a9c1fb83f904f6 0xad450485d8816f))) (q (q (w 0x1b43ea86a5084a 0x14dc25f815d02ca 0x65412d82710386 0xad42b2406d8d4e) (w 0xa860ae81650d4a 0xe40828a2f1389 0x864038800f0f32 0x71c0e287a5042a)) (q (w 0x14dc2d885bf0bf6 0x65435084a5097a 0x70c138821d0d4e 0xa8435381950a6e) (w 0x96c05b83c3026a 0xfdc1fc827b0d52 0x7201cc00907d6 0x70c35685390c66)))) (q (q (q (w 0x2de12d82710c96 0xe2c18383510cd9 0x87410c80d10e52 0x17ec00b8283016e) (w 0x59425284bd0b7e 0xf0c09a8a2d0d4a 0x9ec35483eb0d42 0x3d205bc3f707f2)) (q (w 0xe2c3448339016a 0x86c10e80d101ba 0x12942df81650f26 0x5a205ac1e7026a) (w 0xa2425a417d82fa 0x2dc13d80b50d4a 0xfac1fb80090072 0x1c54223403987f2))) (q (q (w 0xfd401c40b5800e 0x4d419385f0816f 0x4e435142a1816e 0x2de05b82a105af) (w 0xa8639381351159 0xc9e1508777016d 0x8bc01783e3015d 0x954048815b0d42)) (q (w 0x17d21fac24304b2 0x1ab423f821b044a 0x16fc07b88b501a2 0xc41fbc1f1094a) (w 0x3fc07e818f0e9a 0x24428e823b0d42 0x24625285890d1a 0x15f406881630435)))))) (q (q (q (q (q (w 0xea41a883570716 0x64c25285bf03ce 0x242c352443b8a0e 0x86c056816506a2) (w 0xc41fb80f701a2 0x54c21d86a10e9a 0x64c45a86ad157e 0x92408b811b0a0e)) (q (w 0xf0c0f882290122 0x12942df84bd0d1a 0x4d405b82a103ce 0xcbc0c386a48123) (w 0x1e4c292815d02ca 0x744138821d0466 0xfd4431809102b6 0x79c25285bf0b12))) (q (q (w 0x2dc09a83270012 0x2e429040098542 0x1292048c4fd0b92 0xac07840ad8b7e) (w 0x1bec22983ec8057 0x45e330843c8173 0x1fcc08dc74f0951 0xa862248414830f)) (q (w 0xc2603f87170611 0xfd62e682b50c3d 0x1aa418183250d45 0xa821fbc6a70cf2) (w 0x15d41878311055a 0x32011c01b0046 0x2ec38b86650b72 0x9fa150c35d070a)))) (q (q (q (w 0x16c453681bf07f6 0x12641a084a50c6a 0x13418383110926 0xd7400682cd0e06) (w 0xacc223443b80e2 0xa8405d843a8567 0xace1c280d90566 0xacc18782cd0019)) (q (w 0xace1c280bb01b2 0x171a21dc4ef0bed 0x1774150843b0b56 0xa943d583110042) (w 0xe1400d885304f6 0xacc06d871306ba 0xf0c28d42a18176 0x1a8450b80228567))) (q (q (w 0x36c27780238d46 0xd3c3e583510176 0x2ec2ea80db0e26 0xe1415084b506ee) (w 0x4ae0a0812a8877 0xb3418383110cd5 0x1a8c35086af001a 0x12c021812a888f)) (q (w 0x1c9c00682cd061e 0x1f2c1a78764859b 0x10ec06c82cd088e 0xddc1bd80bb0baa) (w 0xb361c282a1096a 0x36a1a7c0bb1529 0xd4405d834f0046 0x190424485588047))))) (q (q (q (q (w 0x6e4287443b92c2 0xc3c011843b0d46 0x209c00d8311066e 0x2ec2ea834f01b6) (w 0xe1415084b506ee 0x276a011c9b9059a 0x259c2ae826504b6 0x4d406d80150036)) (q (w 0x20fc3574015952a 0x6c18786a1055a 0xb3400a834f01b6 0x8c05d85d506ee) (w 0xd441508385096a 0xe1416689630d46 0x8e536823e802b 0x1a8c20a86090ef6))) (q (q (w 0x5543c083eb0e4e 0xad41e1849902d2 0xed421983bd0926 0xb243dc804b009a) (w 0x3441983110f6a 0x20cc00d828f0e2e 0x7d41ad87b50592 0x561c280bb002a)) (q (w 0x32026c1e709e1 0xc3c11fc0bb0036 0x114c24e4265870a 0xa6421381650d5a) (w 0x1c1453686a50f76 0x1a9c33c86a30d52 0xc2438d83410c6a 0x3441478265000e)))) (q (q (q (w 0xcbc1ad838506a2 0x1aba132c01503ea 0x120427f83ef10ee 0x1dac3ee82870a22) (w 0x3435284a90036 0x9ec4dc86410d4e 0xab41d782bd0596 0x7d41ad832f04ca)) (q (w 0x99600a80bb06a2 0xa1e50b865b0d5d 0x2ec006801b0b09 0x6e00a8265070a) (w 0xf2c346814100d9 0xab416083a704f6 0x144c2f5821d061e 0x194421886a106a2))) (q (q (w 0xa1c25e85fb0682 0x5e2036c6a70d52 0x344036817983ba 0x12942df86a3070a) (w 0x36c00a82650d4a 0xd7405d801b000e 0x3440bc829e8037 0x16fc218801b09fe)) (q (w 0x6e00a86a5094a 0x204036ca6d0a71 0x874529417980e2 0x6c3b5804c850f) (w 0x1e1c05d835102f2 0x6e00a86a50602 0x8642298531050d 0x1dac28881651602))))))) (q (q (q (q (q (q (w 0x16fc35383510baa 0x1361808619094a 0xd7438187ab0c5d 0x344352801b009a) (w 0x99400a83850176 0xa4c15a828c8037 0x1361c287411372 0xeb40bcc2390435)) (q (w 0x129424385fb0b7e 0xa944ae8425097a 0x195c146815d055a 0xd74350835107ea) (w 0xa363a484be850f 0xa62147c15d037e 0xa3c227829388a6 0x134143807114da))) (q (q (w 0xd743d587170d52 0x54353826501a2 0x6c1c287410622 0x1904010871a809b) (w 0x5400d804d065e 0x29b400e86ac802b 0x1aa453682988037 0x114c19983350622)) (q (w 0x6c3524021889e 0xde401088190d52 0xcb419a81110666 0x26e411f830d0622) (w 0x44200dc015070a 0x53c399842306ee 0x2ec00d800701b6 0x7244654015802a)))) (q (q (q (w 0x1b3433f86cb0d9e 0x6e252851b0b62 0x402010c32504fd 0x544d0404d819a) (w 0x33600a83868177 0xd0433084350d5d 0x1a944f583008203 0x15211fc38d084a)) (q (w 0xc042c186a502ca 0x9f444c823f00ab 0x14ac1c082a6847f 0x4a41bf80e70192) (w 0x34411f4265825e 0xbfa066c0cd002a 0x8fe25e869f0bda 0xe1c13fc27d100a))) (q (q (w 0x3e4017867b050f 0x117432c815b0672 0x4ac1298257002e 0x9e403287710252) (w 0x152095c14104ea 0xa1c0688385089e 0xa8617f869e851f 0x9ec147835d050d)) (q (w 0x1c06d80cd0256 0x5fc1a489c30cf6 0x4ac019802f0312 0x4ae00380db019a) (w 0x7bc1f582fb041d 0xce400b428789a6 0x18c02e81da851f 0x4ac43d89010252))))) (q (q (q (q (w 0x1c06d814101da 0x3e4410865880bb 0x1c06d814100ba 0x4ae268805480bb) (w 0xa3436a42a5802e 0x10c205ac32f016a 0xb3c05a84fd01c2 0x15c173827b054a)) (q (w 0xb44042812f100a 0x9c40e18063034a 0x24ec13240e18282 0x7d423c8b2b0092) (w 0x2c4405a40498282 0xef205ac007058a 0x21fc15541a5824a 0x4bc1f089210696))) (q (q (w 0x39c02480b5034a 0x61443181c30196 0x3a413880c902b6 0x6cc09740498282) (w 0x4ac13d40b580ca 0x16c40de818d016a 0x2d60a080d1094a 0x16c417f86b5037d)) (q (w 0xa2425e84a50bda 0x19ec13d82ab04fa 0x4bc20f80650696 0x201402480b5002e) (w 0x56c4318185010a 0x34413881c301c2 0x39c07480cd0282 0x36c02e80cb0192)))) (q (q (q (w 0x1b43524049800e 0x11aa036c80500cb 0xd2c480806d0512 0x1a7a036c141083e) (w 0xab425e85ed05fa 0x2014042819b00ae 0x9fc38740b58cf6 0xb1c02b82f50916)) (q (w 0xd2c0428a73016a 0x1b413d80650cf6 0x95c0a08805083e 0x32c07380cd1202) (w 0x48c093800701b6 0x145202bc05d0092 0x19618284310672 0x109425487dd0bb1))) (q (q (w 0x1b612d89870a2a 0xbfc35986b10d6d 0xd0413e85ed0cc2 0x19403684b5097a) (w 0xc444c3825b0486 0x2bdc3ba86c480cb 0x115c120843d0806 0xd042f681010cc2)) (q (w 0x1942a184bd09fe 0x13c3c083bd0926 0x25c40e841f00e2 0x48c02b81d50f16) (w 0x96c12b8901024e 0x32406580490486 0x50402e80e901ce 0x126066800701b6)))))) (q (q (q (q (q (w 0x13e4028a6d1441 0x147a02bc4a50b62 0x14ec35086af107a 0x96c0908987083e) (w 0x42c07d81410486 0x19629c86a480bb 0x194227827d047d 0x9c40e188050cf6)) (q (w 0x3e408f841f00db 0x9c40c1818502f6 0x2160a0822f10c6 0x4c405ac639002d) (w 0x42c068821d01d2 0x20a420c82dc81c3 0x194070806d083e 0x5040e181db035e))) (q (q (w 0x1b6042800702d2 0x87407480b5021d 0x1b413840b581a2 0x42c02e8141016a) (w 0x1c06d80cd0092 0x13440d5805680db 0x1941a582f504f6 0x47c065815b083e)) (q (w 0x1b444480f9147e 0x9c40d781c3008a 0x2140a08805016a 0x42c066805d00a6) (w 0x19600380db0092 0xb4404a8a3f02b5 0x25a036c14104e2 0x133a04ac0ed04d2)))) (q (q (q (w 0x114c0e183410c6a 0xbec179893b0926 0x7bc107837d04f6 0xc408788db002e) (w 0x1b40ad80990192 0x19404a827105a2 0x214022804b0282 0x14c085805100ba)) (q (w 0x1c06d80cd0092 0xd74019827a8063 0x16ec0b583050316 0xcc01783468093) (w 0x9ec32784d08067 0x62c065812702d6 0x12bc024803301f2 0x1c4218af509c6))) (q (q (w 0x75c138825b0286 0x3e2019c141045e 0x12613d886f06f6 0x124c0c685690d49) (w 0x1452029c4af058e 0x2014029843100aa 0x11c40c480490e5e 0x96c53a803308ca)) (q (w 0x8bc0eb81eb04e2 0x28fa024c14102ae 0x28fa029c0071112 0xa3a02ec007006a) (w 0x3e41518387050e 0x17413a827712ae 0x56c06480530a8a 0x50443d81d903a6))))) (q (q (q (q (w 0x42c05a40539202 0x3a432c80630252 0xc4024890100a6 0x1c06d8141019a) (w 0x12654a803181a2 0x1302029c6730ef1 0x1de425d8779095e 0x125409f8a2680bb)) (q (w 0x2332032c4af0c36 0x95c03582710466 0x9e409f8a2702b6 0x1b6032894b095e) (w 0x564129892d025d 0x2024172849305e2 0x1d2042c4af04ea 0x664003800b0062))) (q (q (w 0x289c3bc84df02aa 0x1eac1728493010a 0x9d4032806d1012 0x56a003c4af04f2) (w 0x2452032c4af1312 0x23340cb800d0092 0x1ac30d81b50162 0x9e403281d304ae)) (q (w 0x80a032c4af000e 0x186c2708271067a 0x662036c25302b2 0x4bc012849308ce) (w 0xb9417882ed09b6 0x94c0ac84af1312 0x124c1758112804b 0x1d625781990586)))) (q (q (q (w 0x12bc03a80471075 0x81c012825302b2 0x1c032806d02b2 0x9e425a4047895e) (w 0x11c1f48a4f088a 0x1b4103802509ba 0x12bc003806502b2 0x96c1fc86b8800f)) (q (w 0x4bc028819c804b 0x2c026404784ae 0x6d40238141033a 0x186c12b806b0976) (w 0x9445f88bb02b6 0x1902012c43104f2 0x91455d404d865e 0x3fc07e85230ae6))) (q (q (w 0x57c0b1863b03ce 0x1b61e1840480cb 0xd0430140758d5a 0x27f40bb88ba810b) (w 0x226400a8620812b 0x2484084812c8133 0x2d6164856e8163 0x7d416484f70f99)) (q (w 0x36e265851a819b 0x3861de89c70219 0x15ca073c6990d11 0x24203cc07b00f2) (w 0xf74464407b8862 0x43627f829e8203 0x102c1e3829702e5 0x406080869a8227))))))))) (q (q (q (q (q (q (q (q (w 0x8ea08fc0d70715 0x9c02c41218486 0x1c6c1a888de80b3 0xc600580308247) (w 0x10ca093c2550395 0xb2c322412b8132 0x1c403f86808263 0x1a943dd86ac827f)) (q (w 0x1fe20a1c6a90cf2 0x1aa43538a6d0e0a 0x1b4c2a9869282d7 0x5ac3e141738482) (w 0xef44908417027e 0x12941a085b10c6a 0x2bb404c84331142 0x1fc27787270bf2))) (q (q (w 0x11e409a81310086 0x219c09b40438596 0x10820b5c3e10e7a 0x10c0b583b91692) (w 0x4c403f82cb026a 0x1ffc39e88028087 0xed20bbc2cb0b46 0xb2c00a83070e52)) (q (w 0x8433c40158262 0x1fc00d813f02e6 0x16c40bb80430262 0x1ee41a08661094a) (w 0x6e16584790866 0x16c436a81c30c35 0x225c13d801b094a 0x1ee400a8b230506)))) (q (q (q (w 0xef41e180990866 0xb2c23c813100e2 0x5616583c106b6 0x1c9c35686150d45) (w 0x5643c08aa910d2 0xf8c11e83c303d6 0x15bc0fa89691126 0x146421986ed0622)) (q (w 0xb2c00587b90926 0x54025810b00a2 0x1a343e386ae8017 0x18ec048401b8d46) (w 0x3ec00584310d4e 0x540258657002a 0x2a94006400b8596 0x7d41dd40158016))) (q (q (w 0x34440987688043 0x10e269852104fa 0xca425788f10cdd 0x1463f183fe8097) (w 0x1fe18884e5085d 0x20f200ac8750029 0x1f92098c3c30abe 0x18d434683fb0b16)) (q (w 0x146c1a083c30796 0x4fe2a386a908b2 0x17ba0b9c43909d9 0x162c05b81778fa6) (w 0x89c09c84770d5e 0x4e401c8176816f 0xe620486ad0372 0x5de0fa81cd054d))))) (q (q (q (q (w 0x183418888fb08b1 0x13fc2298177107a 0xd042f785510c06 0x89c20484ef0072) (w 0xe635681b9016e 0x221427f8177142d 0x1ab40dc869f0bde 0x1fc306417b8d52)) (q (w 0x13fc2298177107a 0x15440bd86030cc2 0x24040ea83410bde 0xe4121825b0b16) (w 0x1ab40dc8227016e 0xe620484ef0272 0x1fe1b281090fe1 0x15b42298a8b0d51))) (q (q (w 0x132429b40b78aa2 0x1e4c53881950906 0x1ec4354842502ba 0x114c3528a8b12ba) (w 0x154405b85bf0faa 0x89c27784a5097e 0x102401c86ad0372 0x4c27a80808073)) (q (w 0xabc38b4109813a 0x26435241098212 0x1e4a0bdc16502ef 0x744084817b015a) (w 0x87411889c900ce 0x86a056c13509de 0x3760f3879301ba 0x4260bd84a50b7e)))) (q (q (q (w 0x90c2c5883d0c61 0x1fc15f84b30926 0x1e940e186a704e2 0x1c404081990a72) (w 0xb4419583db00c2 0x16c41a086610d4a 0x11cc13d4061894a 0x150c2a2815b08be)) (q (w 0x88c153407f8b5a 0x594030417b83d2 0x272c0bf87b10d4a 0x5ec0ad81d50142) (w 0x1a41ed808106ce 0xb44084807f0656 0x4d42778139015a 0x1132030c0390812))) (q (q (w 0x12f414c85ed08a6 0x56c14985bc815b 0x2b2084c6a90386 0x1a94056c1bf02ba) (w 0x53425285390b62 0x70c35484590212 0x24040ad82710382 0x102409c80610d3e)) (q (w 0x42601c89c9026a 0x1a942df816501b9 0x10d20a6ca73094a 0x24a427f86a90992) (w 0x109421f84530a82 0x1e940c686a70fc2 0xd0433085390ad2 0xc0430c84a50b62)))))) (q (q (q (q (q (w 0x13fc201417b82ca 0x6242b785410d42 0x27404b82ed05ca 0x150427f8774813b) (w 0xbbc2348a710d52 0x274038817b0d4a 0x10242778069026a 0x162c0a6807f0272)) (q (w 0x4240ea82710486 0x102427781391392 0x286a03fc1350072 0x10c41f886050a2e) (w 0x5c04886291242 0xf3a04ec2af119a 0x4cc466803706f6 0xc4420883c3025e))) (q (q (w 0x59435288ef0026 0x34406f85bf01ba 0xd0431c84a50c06 0x744168821d013a) (w 0x5640aa825700ce 0x184277813900fe 0x1a2420481350072 0x63c0c9879a8027)) (q (w 0xe61138476806f 0x18626a86bd05a9 0x1a8a03fc44b0d19 0x1a52009c1470026) (w 0x4d404ec41f07e6 0x108a009c01305ae 0x194c22e83e109b2 0x13bc09b8643026a)))) (q (q (q (w 0x4c277841f0026 0x27a434a4013826a 0x4d4323841f064e 0x1ab401e86ae81bb) (w 0x3740b580610d1a 0x107c19383c30846 0x264a030c1350c8e 0x8f439681eb02ae)) (q (w 0x44406b80d906fe 0x108c20f83550ac6 0x4d4009806101bb 0x32030c135013a) (w 0x12407b40df8062 0x4c017822f111e 0x1a43484109826a 0x3bc0748097013e))) (q (q (w 0x25e138810f0196 0x34014801f12a9 0xa60848900803f 0x9c4114810902b5) (w 0x27e00981350052 0x248407787290141 0xc4085812f0252 0x4c04f8067003e)) (q (w 0x7e09a802904e2 0x35c06289f70161 0x4d40098029003e 0x19c4078b28803f) (w 0xa606b80c502b6 0x1a454b88810135 0xa3c13d88db0e2e 0xe2c1c7881106ee))))) (q (q (q (q (w 0x1c5c0504067821e 0x56a034c125051e 0x1a404b888115ce 0x19c06580ef0716) (w 0x12413882290052 0x18413882290052 0x7c08481350026 0x3d200fc1091202)) (q (w 0x3d2014c0c901ae 0x1bc014800d0062 0x4c47f82290192 0x1a0a00fc01f026a) (w 0x3b454a84990f16 0x188c207840d0c4e 0x13fc391849107da 0x151c10e8135054e))) (q (q (w 0xd0433086510c06 0x103424840298e5a 0x15c402186a08063 0x15ac12786008087) (w 0x594021406787aa 0x9340c38a710d4a 0x862021c3d500ce 0x19e0b2844101a2)) (q (w 0xa2406b874d0fb1 0x1a60fa84d30a42 0x1a41fe878f0d41 0x1a9451680990d3e) (w 0x17ec2df861900ce 0x1a3425e84a50602 0x1574068852680d3 0x1a40f3800908fe)))) (q (q (q (w 0x1a3410e80430d5e 0x74413882330d5a 0x4c431815b026a 0x1a603086a3003e) (w 0x14c014839109bd 0x2440fa849909fe 0x19843508553087a 0x93431e83410ae2)) (q (w 0x1aa425c86af07aa 0x1a8c34686ad00d2 0x56c0e882710466 0x184009813510c6) (w 0x1a61318029803e 0x1e7c4bb857909d9 0x14a41c340978d5a 0x25c49d8543088a))) (q (q (w 0x1a9c24784250866 0x148204bc1e70a46 0x13fc153898701ae 0x1984350843d03ea) (w 0x26e12183410ae2 0x6c435783d5012e 0x90c0098259034e 0x1a3403086a30052)) (q (w 0x261a04bc069003e 0x2bc07c855b018e 0x4d40ad8261005e 0x1a404b8029003e) (w 0x217c057409f8026 0x90c29d80fb1616 0x4d40ad8261005e 0x1a404b8029003e))))))) (q (q (q (q (q (q (w 0x10ba014c09f0026 0x283c27084990236 0xa9c0fa835d0efe 0x1ab41ea821e805f) (w 0x138424c86a30d1a 0x1abc2a1802f141e 0x7c121820b03fe 0x764138825500c2)) (q (w 0xa409a80130452 0xf0c1c1877e80d3 0x25c30086ac812f 0x1abc2a1802f00d2) (w 0x954105820903fe 0x4d40ec82710486 0xa41148061003e 0x18f404d402f8026))) (q (q (w 0x1a8c34686ad07aa 0x150c03086af0026 0x4d413882550416 0x4c0148229003e) (w 0x89419084a280d3 0x1a942828043003a 0x1984538842f087a 0x1ab41a081870c7a)) (q (w 0x45a00ec3d5049a 0x742a184ff0682 0x8a40f8824d07aa 0x7603086a30026) (w 0x27cc212847b0d49 0x157c27f849909da 0x1ab40f380090aba 0x28b44f986a48087)))) (q (q (q (w 0x95431581670932 0x5a4106806e812f 0x25c00480430aba 0xd0418086350f0e) (w 0x1abc12a88b50d5a 0x1a40e1868d003a 0xa41148157026a 0x7c01786a90026)) (q (w 0x2afc56384ec8013 0x13b40f78a40803b 0x184c2b984290146 0x58c56185810af6) (w 0x64c0c78a7102be 0x1e1c0de8721037e 0x1a9425283010b62 0x37a00fc1f10a72))) (q (q (w 0x3d4389802981ae 0x20140648229040a 0x9c40e180c9003e 0x184004872704a6) (w 0x7e09a80130452 0x36432c802b02b5 0x1c9c01480128057 0x9c2014c0610012)) (q (w 0xbe11780f10306 0xbc2008a350711 0x2bac014800d017e 0x4d40968133008a) (w 0x18400487270026 0x10e11780f4805f 0x95c01580291202 0x24393802f008b))))) (q (q (q (q (w 0x4d4009801f00c2 0x1a65778726805f 0x1c9c00981350089 0x11600f80610012) (w 0xb400c878d04f5 0x364015806b01e6 0x114096813300d2 0x1c9c0098135005e)) (q (w 0xb600f80610012 0xe3a017c0d9125d 0xa407980458546 0x4c09a8921005e) (w 0xb403080090e4e 0x114021803480d3 0xa40048013026a 0x4c014813501e6))) (q (q (w 0x6b45758128806b 0x7c015825700d2 0x1840048727026a 0x26ea021c013006a) (w 0x24542f5404581b2 0x87435483410ca2 0x1a402280170a02 0xb401788db0d5e)) (q (w 0x9c411986ad01b2 0xd401582570086 0x4c09a8727003e 0x1792035c0610012) (w 0x5c280806b15c2 0x87411986ad008a 0x236c357804304e2 0xd4015802f04ae)))) (q (q (q (w 0x4d401683c300d2 0x18400487270026 0x17413d402b803e 0x9c411789150516) (w 0x288c0ad402d81b2 0x4d4016825704c6 0x4c01580cb003e 0x14b403080090e4e)) (q (w 0x2e4333402d8a8e 0x90c480843d0066 0x12ec02381b4805f 0x1ca413d8ae1000e) (w 0xbc138865900c6 0x1eac0168029001a 0x4d40f580cb0bca 0x1c9c009802b018a))) (q (q (w 0xb600f80610012 0x289c01680310d45 0x20f2016c061003e 0x3140f582a703ea) (w 0x2439380130056 0xbe2a3801f00c2 0x23d413d80070049 0xe3c25d8714804b)) (q (w 0x8bc024815b00a6 0x1264217824304e2 0xd043308515004a 0x4d451381eb0196) (w 0x1c9c009802b018a 0x14b400f80610012 0x96280802f0a8e 0x32c2a3852b005a)))))) (q (q (q (q (q (w 0x2439380130056 0xb600f852d00c2 0xac065852b0049 0x7c2a3852d0026) (w 0x9603080090e4e 0x103424c889506d5 0x1984012843d086a 0x9c412183410ca2)) (q (w 0x7c513802d043a 0x9603086a3026a 0x96c25c808904e1 0xb65138727026a) (w 0x8cc53a885d04e1 0xb435780250d5a 0x4c00f8135144e 0x7e03080090e4e))) (q (q (w 0x3dc1c780191111 0x4d4119893b0092 0x1c9c009802b018a 0xa2012c0610012) (w 0x25aa009c01301b2 0x20141504029858a 0x2640a1402b8cf6 0x12f431a85ed0056)) (q (w 0x941c7827d0682 0x184004801f0026 0x1aa2004c0610d46 0x231455a40138c3a) (w 0x96585853a803f 0x15ea015c0bb0fe9 0x25342a8402d80f2 0x1e3a017c2270a1e)))) (q (q (q (w 0x19f2018c53505f2 0x174c308403382e2 0x10e1168ac0806b 0x1eaa022c3210a1d) (w 0x1c1428d404786c6 0x1054188891a8093 0x56a029c3c31242 0x105202ec25f04ba)) (q (w 0x472030c31307a2 0x26741de80e112d2 0x2c16483df0e7e 0xa14198830680c7) (w 0xb4c473879080d3 0x1e42035c32f07ce 0xa608583bb0052 0x215c2ed83930629))) (q (q (w 0x3ec010406f80c2 0x13e43b3800c80f3 0xa7a044c1f507d6 0x128427f8483084a) (w 0x280204dc1910b5e 0x13fc02f40938126 0xe4c1cb88e080bf 0xe4c470409f8c6a)) (q (w 0xc5c2fe834d10ae 0xe4c1cb81a28143 0x19841e4866b0bae 0x68424140a38682) (w 0xf142db40af8322 0xf0c11a81fa8163 0x3ec280821f086a 0xd0c14d81a28173))))) (q (q (q (q (w 0x1d6413d40bb882a 0xa0c59640bf8e2e 0x10c425b87ab11d6 0xa0c311827a818f) (w 0x3661ef85e281af 0x37e1a683c30bc5 0x35e06880d7071d 0x1852042c08501bd)) (q (w 0x27e1a085fd013e 0xa5c14e88310575 0x302074c5a50b3a 0xc7450e40c18a16) (w 0xd443a540ed8a8a 0x109427684f109fe 0x107c1f987fe81df 0x23143d340f182a2))) (q (q (w 0xe3c1ad871481e7 0x15fc4c740f98716 0x2272084c195090e 0xcbc09d410b829e) (w 0xdc0de410f89ae 0x9c201bc4a50b62 0x4460e181b70242 0x42208bc4ff0b85)) (q (w 0x10ac057411b855a 0x4761f588d2815f 0xfac08e8a890779 0x71c0e28798823b) (w 0x70c54982188243 0x7aa092c8cb02ca 0x4a62d4851306ce 0x2fa08bc351022d)))) (q (q (q (w 0xe5c02240bf8df2 0x5940bc8568808b 0x7841238522825f 0x18c43e88bc8267) (w 0x20a031c2c9091a 0x146400a87ff07e6 0x4de199800b10f2 0x194c0fe88ab01c9)) (q (w 0x178c2a680d90f92 0xda4219863681b3 0xb243f88a470102 0x132c21740e58016) (w 0x96c2c5883d0bee 0x8dc10a821d04e2 0x14e42b481c30472 0xd0433084a50b7e))) (q (q (w 0x4e635281651616 0x4ee03e85770b19 0x20f4217400f801e 0x1c3446c84990d5e) (w 0x70c11b86a9066e 0x3c29c85690272 0x29435286a1020a 0x22c1a0866105ee)) (q (w 0x4842c084428273 0x8e438c8033038a 0x86410d81f303ce 0x1aa4082812f02ca) (w 0x16fc2d886a50d42 0xce1808619094a 0x59421782350435 0x236424c86af107a)))))))) (q (q (q (q (q (q (w 0x1a940ec83370e1a 0x198425285bf0066 0x39409c847d0682 0x1094450403381f6) (w 0x3963f8835109e2 0x34442589bb0245 0x7e401b412183ce 0x163c214807d09da)) (q (w 0x4442bf80050c26 0x86c10e816f02c6 0x40c082812114ee 0x29c40f380e50d42) (w 0x16fc23e8033086e 0xc043c384a50b12 0x1607d82f70116 0xce01d80a5001d))) (q (q (w 0x15a4019862d0435 0xbdc045819502ca 0xde21886a50d4e 0x79c2c5810d0805) (w 0x86c09281dd046a 0x6540b285690066 0x10c401b86a11616 0x12942df85b10d4a)) (q (w 0x1a9c35182f70116 0xfc0754037800a 0x54c2d9857d039e 0x46a01fc7cf0b2a) (w 0x1a3403480ff00ca 0x1d1408e87c504f6 0x90c0cf803f0d5e 0x5b40b18213159e)))) (q (q (q (w 0x29401987210f4a 0x12942c485b105ee 0x3ec04584a90fba 0x442034c195086e) (w 0x12942c4847f043a 0x79c04d803e814b 0x58c05281dd0152 0x16c439087a502da)) (q (w 0xd0433084a50b12 0xfe0ca84a90fba 0x58c2ca858d00f9 0x2b3c10d824b02be) (w 0x16240ca87cf0b7e 0x79c1b083ba80fb 0xec00183e500fa 0x474357803f00e2))) (q (q (w 0x65425487dd094a 0xee17b808b01f6 0x15fc3cc8613015d 0x5b40b180a500ca) (w 0x12942d887210f4a 0x1aba01fc4a90fba 0x2b3c03e82430f8a 0xdf4153407d8b12)) (q (w 0x7740f383610776 0xfc038800300fa 0xec34680ff01fa 0xbdc04584a500d2) (w 0xee21b80fb0d4e 0x10ac1d280db1429 0x67c0e7804d0212 0x2be456786110b6a))))) (q (q (q (q (w 0x5b40ae81630426 0xbdc01987210f4a 0x1f7425285890b62 0x40c21b86a70952) (w 0x18440574033820a 0x29457c879903ce 0x1c843d2816d02c6 0x12a43ee84a50b62)) (q (w 0xa6c284403f820a 0x10bc299837305c2 0x20f438f866b0806 0x874138825b0b16) (w 0x70c11a81e703be 0x58c0dd821b0432 0x654019803f0276 0x1a845858103020a))) (q (q (w 0x1a9c01b84370076 0x16c425e85f3000a 0xd0433084a50b7e 0x1635182f70116) (w 0x20418882b31549 0x2792019c7b51066 0x186445084250f5a 0xcc01bc27d0602)) (q (w 0x2c201dc6a30067 0x12642e583ab010e 0x125c2478251055a 0x6340c781f70d52) (w 0x14ec28387930182 0x151c35281650866 0x2fc1008080807f 0x45412d803f0c0e)))) (q (q (q (w 0x12942df84bd0bf6 0xfe06883410c6a 0x17ec01f801f0d19 0x7e06882d9097a) (w 0x17841ac81930a0d 0xea414d836d014e 0x20f42fb884d0e3e 0x17ec17b801f0d5e)) (q (w 0xb6423e84bd0be6 0x1401d86a10d46 0x1aa404b815a803f 0x70c0ec81d50d5a) (w 0x96c16882710c96 0x1ab43b486a8807f 0xc1c0d488d904fa 0x14d415683510622))) (q (q (w 0xfc346878f156a 0xd0431a84bd0bf6 0x15a201fc3010c32 0xc2c2f080710326) (w 0xc4414d82ad06da 0x17dc426871f0752 0x87401f86af107a 0x86c10c81dd03ce)) (q (w 0xbdc3528165003e 0x16fc25e85f30bf6 0x1a8c16c847d094a 0x7e002803b0d42) (w 0x74299854f04a1 0x166c2e581e706de 0xae41ab883f03ee 0x7dc0a985cf0afa)))))) (q (q (q (q (w 0x86c53b816302de 0x141c0c781930242 0x10dc538853b03ce 0x12942df82f7003e) (w 0xb6423e83010f0e 0x1401d86a10d46 0x285457d83ec803b 0x109427f86ad0b66)) (q (w 0xffc15381a90b2a 0xda40cf816d0422 0x1c404087210f4a 0x12942d885c50006) (w 0x12a43ee83410ca2 0x7e0ef81dd0116 0x1c94354833709e5 0x1f741a086610c6a))) (q (q (w 0xfba01dc4370952 0xfe3578499012a 0x130c1b480810005 0xfc50a842507fe) (w 0x1abc125803b0d5a 0x182c0ee807b003e 0x12a43ee863b0bce 0xe00e86a7000a)) (q (w 0x15a400782b700a1 0x18ec3528431024a 0x179c0f281dd032a 0x7e24c8130801f) (w 0x182c1218099001d 0x12f42fd82f70d42 0x22c25285bf0b62 0x7400280030d4e)))) (q (q (q (w 0xc4443a85a68007 0x1fc41de83c30a36 0x125a002c2c90016 0xb24283818d0256) (w 0x1ed428b8082801f 0x1407d800f006e 0x23428d40058016 0x19408c87a50376)) (q (w 0x654567811d0d1a 0x1f7425285890b62 0x79c07d86790952 0xf34213854a803b) (w 0x405240378d4a 0x41c03987210f4a 0x54c05585970b32 0x1e7c55f87a70f3a))) (w 0x19442df85b10d5a 0x4cc18087870682 0x79c567824b049a 0x635784a50b12))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5111781286740982513111669957419025),(1,1008920126723072032),(2,8670956116771001344032),(3,1085496716571181213),(4,33),(5,14698537099),(7,1058466322847784986),(8,307043890381960378622180409382),(9,113648325319812956455591992),(10,1058466873409667279),(11,121510666289266),(13,1135030261869314080),(14,626463853880206586062152400923),(15,1008926175915778141),(16,120960977158258),(17,1657456619301240940),(18,119857237352508),(19,673463562802440916150704545799),(20,990912327967809675),(21,1695945),(22,2914819775018672734223),(23,72844274430684240669835289),(24,104575662474886724830101533),(25,8670956116771068452896),(26,195168951697480),(27,7505387892670207184922405576876082),(28,563016481593032729),(30,563016481593065501),(31,1135044011000389741),(33,9187293788211378331798),(34,544997683828957216),(35,9335156015710917484658),(36,1080943081916432416),(37,132506923425997),(39,1360219044566384784),(41,58491143578514248248106271646279278624),(42,15435980822),(43,131957100494992),(44,3033010250484760710086934307056586841747759118),(45,563012083009576977),(46,9335137989764784038002),(47,1103502869682610218),(48,12987070831176561827872),(49,8855495625552932069583),(50,63229099565085),(51,13209264939188561436728),(53,5132063720829772914335383287349363),(54,139104931954781),(55,123323420671536547729367072),(58,139096274911325),(60,120960976830491),(61,128658297282674),(63,702630269467648091),(66,71032472089736235235008544),(67,13577312604388663763017),(68,9335106464016898244722),(71,114860719424487788259270685),(72,15168397426),(73,72846414721438780982149234),(76,1892559),(78,15100805265),(79,2515318406498379772376978660384800),(80,61151627521332319459823603763085172768),(81,309521584107537497796823965728),(86,91282422285617300163133454),(89,132506252452040),(90,1058466873409658994),(91,7637605134989089505336),(92,940946263575440282888371535899),(93,63145469517484062153582065170546065440),(94,1139547610694869106),(96,139104396075234),(97,1878064819844915225),(99,626472622171603138407065837682),(102,1139539913039536242),(103,12987232991552560046177),(106,12987016787981905428497),(107,113813144616983),(108,72846451637447675317174386),(110,1013397887357419634),(111,871580820128997449764218462240),(112,990912328102019210),(115,12987624843754615832608),(116,534985032062155697479532943587712833282124),(118,9187564042675216285880),(119,13651712137861111111730),(120,15101288593),(121,13651266223216771620914),(124,127008291520662),(128,9335137998015014060238),(133,132506252435609),(135,1121528814071767155),(137,117269752542751101043810383),(139,134704335314994),(142,109417121713999877736587306),(143,14094114963),(147,139104932937909),(148,1139547610090471538),(149,15235407987),(153,68727195131957),(155,1085496717913841871),(158,436897547668365329),(159,76473413455575531544510496),(163,15100780689),(176,1612355193965133865),(179,1139542662825025650),(185,111829918476949987696984103),(186,1139543212648005749),(187,1695846),(190,103365301502086),(192,136905372565685),(220,136349643186265),(241,1139543212379873394),(246,1135044011470176487),(250,14698569842),(267,132506251952285),(313,220457719136328),(343,16711852146),(344,13356005721448725045327),(360,101166680875153),(364,436899196801646618),(365,1630361895557636173),(367,63145794036037720617211347521329856569),(369,15200626076826045120544),(372,1139543212715114672),(384,420),(385,1135039054674198608),(401,1747449987371507729),(407,15705333875),(413,16980385937),(416,413),(418,139104933027954),(422,12987016787981905813536),(431,120960977617043),(442,307045703955184262902547415072),(462,563012079183962138),(463,4427619444241717592088),(472,13288923274),(473,203417436708962),(479,990912328102002771),(486,1630431723404550252),(492,37480131907821365445066780),(502,1693419988130267192),(503,131957099831405),(504,120410550640754),(507,9298240005718076948584),(509,1657386792527724592),(510,128657490829387),(515,1657386792527921232),(521,1711436585663037532),(522,1585320401323032608),(526,13208814579225824387170),(537,15436898419),(542,1711436585662906428),(549,563016481593057309),(556,131955220553809),(557,37783396483989687744757812),(561,13577925135720098955312),(566,9187564032779678744752),(567,9187564045424129376432),(570,12766200861180407545948),(572,120410080493682),(575,3758506006),(579,58830449360938),(593,37783101318056363772248104),(594,432),(595,33853944816845430664527916),(596,416),(597,563016481593057340),(600,53332488683552),(603,139103389261938),(604,16980517037),(606,428),(611,114860719424487788796141597),(614,563009333156724765),(618,1135044009322422387),(619,16980582641),(620,119860794826867),(627,11142914413087824150566),(628,76473708734155476956676211),(629,100957333674368742474727496),(633,15503851727),(637,170438396108856),(643,7717863450),(651,14697947250),(653,53332488618016),(657,7181140018),(666,436899197002973213),(668,6912606222),(669,7718010906),(670,37783101309056311879794717),(671,62129386938385),(676,6774587278111916776881606179225670),(680,66527433523256),(681,1711436585126035485),(683,139104395993248),(688,1139544860908814445),(691,3579082724901046714385),(692,6912557070),(695,120960977551474),(696,68727127891997),(704,224853617901608),(707,139104932872306),(708,3547451),(712,3514641),(713,12986944727088460570656),(719,117581244339748101895807014),(720,3187015),(728,3547439),(735,3547447),(736,486447589735653418),(737,63779392602162),(739,9150666050929377345680),(744,139104597278893),(745,222656742391880),(747,563003285842886688),(749,224306009833544),(752,32039633624114613744893962),(756,1414216053290786842),(758,3514703),(760,123709890822259),(761,3514721),(763,1135030266030063648),(765,3514715),(766,508960090113040416),(767,1085496717980950733),(775,1117015858796429344),(779,28455182449),(780,3449191),(786,4612194984015663063088),(789,1139540460714762354),(797,7718395930),(798,563016481593106461),(801,15101190301),(806,8195009592078595304595239553302568),(807,1058466873409249419),(810,13872496542763753201752),(814,9335169526511208890573),(815,1843357),(817,563003285641101341),(820,1035951624186085576),(821,563003285842821152),(824,1139544862318485736),(826,136905372786849),(839,9187564045425672847533),(842,15101305032),(881,139104932823221),(882,13392845157603515949088),(883,139104395559032),(885,1121530463070601422),(887,1720391),(891,1139543212648005808),(895,9298276029017135185952),(898,131951059804241),(899,3099395317540793450536),(900,3481959),(902,1085497266461343889),(908,166033168400426),(911,12987070831177367224352),(920,136905372811489),(921,15101296793),(923,132506252337312),(924,72544183262030423676649504),(927,139103322103968),(931,139103322202272),(949,128650578813027),(950,28723617905),(951,8634112177563386011744),(957,3481969),(962,1414199009651957786),(963,3449203),(964,139103321661585),(967,1558298803491651613),(969,170432020283430),(975,138555109056627),(977,15101296785),(978,166033436753934),(979,13651153631026661179442),(982,196819494387782),(985,129207784136843),(992,1035941177348661382),(993,126458870366247),(998,1139531116342493384),(999,172631714603050),(1004,990912328638890130),(1005,1630362445917413455),(1006,3416427),(1010,139102986403949),(1011,1139539913509404845),(1012,1085497268072218825),(1013,9664323599),(1014,123709756661920),(1023,123709890977992),(1024,1058469622188753101),(1026,13825605647),(1034,1058466322848489614),(1054,138553499271261),(1057,132506990739625),(1058,13356005721448725102666),(1066,13577312604388730871887),(1067,12987052816778052313120),(1074,139103322103961),(1075,15101198489),(1081,1720455),(1082,1058466322915647623),(1091,136905574195431),(1101,1121528813870252141),(1102,132506252435616),(1104,129207784661199),(1113,12322906976431257542670),(1116,1135044011469906035),(1123,16711614581),(1125,166033437286448),(1130,139102986149997),(1131,132506990542993),(1134,76473450484245341574242449),(1135,1666456664415027250),(1140,1666456664482406450),(1148,15503401095),(1149,132506722107537),(1150,132505110978665),(1157,15503868105),(1160,127008761258150),(1169,16980091048),(1171,136904768807138),(1179,1080981022584717456),(1182,136905372786914),(1188,1139539913106366621),(1189,16712081577),(1191,132502963200081),(1193,9298172442926029996188),(1197,15101296797),(1200,1139547611030405333),(1230,123709823811791),(1263,170431214977046),(1276,9298244509318174744777),(1279,111610900471954),(1280,132506252443860),(1290,199018853261410),(1291,138553095626845),(1299,16174710961),(1301,136905574121644),(1302,15772475506),(1307,1139539913106628796),(1317,10805313552),(1318,88518270001231),(1319,129758144512172),(1322,1098979471732318311),(1327,106390084321065885076029457),(1328,10805714972),(1334,16107307057),(1336,15503081578),(1337,16711999657),(1339,170432020283414),(1342,1121528813870399656),(1345,10469728283),(1356,1630371792169033826),(1357,1824026575072108616),(1359,224858248519724),(1360,196819561537634),(1365,1121530463808970936),(1369,123705796829329),(1370,1558298803491717149),(1375,170432422887465),(1383,172630506700850),(1413,14631010331),(1417,1139543212648358057),(1437,1035948325114331336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2259379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x4087803f0045 0x743578acf006e 0x18d4252858903ce 0x1f7418087870682) (w 0x19e435183a10952 0x26403d40018d4e 0x1a8c0028001003b 0x18ec00e40018006)) (q (w 0x1a8c00286a70002 0xf0c46a40018006 0x14d428d83fb0d1a 0x18d438286a914da) (w 0x4ac06040058682 0x7635086a3000a 0x9ec51382a909c5 0x3dc07a80cb0192))) (q (q (w 0x1e4c10e80e30d12 0x1a9402a816501a2 0xc4434680070132 0x1c7c33584c70d52) (w 0x17ec00e86af14be 0x16242df84bd0be6 0x1a8c1a08661094a 0xc33c80010d42)) (q (w 0x13740238670800f 0x304212843f08a6 0xc0430c8005095a 0xee51686a502ca) (w 0xe4c297859f0645 0x297c18086190146 0xfe25e85f30e3e 0x1ab40c08a2708dd)))) (q (q (q (w 0x124188804b007e 0xec357883d0bee 0x1c51686a502ca 0x435086a308fa) (w 0x1eb2003c0030cf2 0x109c0b280118022 0xc0430c86a5079a 0xee0ca84a90fba)) (q (w 0x170c24284ff0ac1 0x1f741e183a3074a 0x26401d403f8952 0xda026c547008f) (w 0x2b3c02686af0132 0x1e1c252858903ce 0x1a9c25487dd0602 0x135c04c80c6809b))) (q (q (w 0x15a2028c6a1000a 0x1560ca88cb011a 0x144357866b02ee 0x19e400386a7009a) (w 0x12942d886a30d42 0x28a000c0010006 0x297c35740038a02 0x1e35086790d52)) (q (w 0x3dc1c780190f81 0x1a7c2fe80e30d12 0x1ab200cc21d01a2 0x1abc10e80f301da) (w 0x6435485ff0182 0x34418087870866 0x16fc3c981e70436 0x663528165094a))))) (q (q (q (q (w 0xe7c5278499010d 0xf0c1e287e70142 0xd342fb866b01c6 0x11f435484590bfa) (w 0x164c1a086350d4a 0x1a8c25e85f30d42 0xb440ad404d8d3e 0x19e4344894b0086)) (q (w 0xc6407186ad0d1a 0x17dc2eb8003098e 0x13426281010d5e 0x34410e80190d42) (w 0x1624330821b0f26 0xd040f385fb0b7e 0x1a940b284bd094a 0x421986a30d3e))) (q (q (w 0x2a7c27d400388fa 0x92c1a884290c26 0x140425587a709da 0x12942df81e7086e) (w 0x47a00cc3010f0e 0x237c3d9404386ca 0xb3c1db83bd06a2 0x4fa026c043001a)) (q (w 0x174c3268a17038a 0x23e402686a10b26 0x1ab40dc8045157e 0x16fc0f3843708fa) (w 0xdc41808787094a 0x1aa41a683c30bfa 0x1a634f84bd0be6 0x1b8c07787e702b5)))) (q (q (q (w 0x1ce1b2835e80e3 0xec41a888df08a1 0x1cc006829110e6 0x1e1c038801b0c9e) (w 0x25240ad40718602 0x285c29a86e30d1a 0x1a453980710d42 0x1aa422c834d0786)) (q (w 0x17cc0f386a30006 0x1a6000869f097a 0x1094491817509d9 0x12c2038cb130182) (w 0x184454d85d306da 0x1e7c3d384ed0852 0xc043c386ad10ae 0x12f42f986af00c2))) (q (q (w 0x28ac134868e80c3 0x109427684ff1556 0x184539846114fa 0xc043c3806900e2) (w 0x10dc351869f03ce 0xe000847d0006 0x176c281849f0b01 0xb6c276837110aa)) (q (w 0xd3422a804502c2 0x1ab40f3876b0bfa 0x17cc34f86a50d52 0x18641a08635097a) (w 0x12a43ee83010f0e 0x13fc1a886ea80c3 0x79c3b584ed09e2 0x1a618087870d4a)))))) (q (q (q (q (q (w 0x65454c80111429 0x1b3c365876f0f86 0x1f7418086190d4e 0x1a403040118952) (w 0x4353801100c3 0x168427540118006 0x17b435083fd0226 0x24440144069897a)) (q (w 0x314034817d001a 0x1ab40dc804511f2 0x17f422c8437065e 0x17cc354834d0786) (w 0x101a006c69f097a 0x249c22983030fca 0x464346812d001a 0x8ec07d83c30486))) (q (q (w 0x65431d81e7069a 0x1a9c34f86a908b2 0x162425e85f3065e 0x41a08635094a) (w 0x3635180110006 0x79c29180370075 0x12a43ee83010f0e 0x3f401687a48023)) (q (w 0x18ec03282450492 0x12942d881e70a46 0x126446e86788053 0xff43ed803f0ace) (w 0x3ec0ca811d0d42 0x148c12184a90fba 0x92c2c0806e805b 0x1a3401686af0266)))) (q (q (q (w 0x148c31d8abf0052 0x16fc25e85f303ce 0x1ab2014c011094a 0x1a7c0088029127a) (w 0x1a9c197800d0d46 0x1a82001c0010006 0x27c2f983c901be 0x29c435284bd0a36)) (q (w 0x10c4ff400d88fa 0xf0c010856f0112 0x17f428d81b90a2e 0x3403a851a8043) (w 0x3622c86a90d3e 0x116400680850bed 0x3634f86a30d52 0x7d421286ef0f59))) (q (q (w 0x1a9418086190122 0x210c02e4029945a 0xc4229868d002e 0x30421287ad087e) (w 0x1a940b2869f095a 0x12f42fd86a1145a 0xd2016c3010c32 0x10fc209842d06e6)) (q (w 0x23ec27084530932 0xa6c18c867903b2 0x17dc50b871f0622 0x18642c9802d0d5e) (w 0xd0418085f30cc2 0x3401486a1097a 0x11f451686a502ca 0x146a014c69f0d46))))) (q (q (q (q (w 0x1c1a010c02100da 0xa740e381c50f9e 0x18942c483d106e2 0x12942fe851b0606) (w 0xb635786a9032a 0x1702010c6a90042 0x1a84351851b003e 0xac200fc69f04b6)) (q (w 0x7c3578a170dca 0x116401086a10e72 0x65434f86a30d52 0xfc43f4401f8d4e) (w 0x121c24c82ad0f9a 0x7d42128431142a 0x12a43ee81950122 0x14c07d85e88043))) (q (q (w 0x121c156856f08f2 0x65404884250862 0x12942c484bd0be6 0xba2010c0210d5e) (w 0xc612d862b144e 0x159c18888d70cf1 0xc43578a170cd6 0x17043c784990d1a)) (q (w 0x17ec01086a107fa 0x1a9c0ca801f097a 0xc351869f0052 0x3ec00740018002) (w 0x19e2001c2c9077a 0xc1e180d50066 0x1aa435184bd0be6 0x1041a985e0801f)))) (q (q (q (w 0x2ad428382d90642 0x1a3454185350f1e 0x1a018c4bd0bf6 0x17cc0188145003a) (w 0x11f417b8001097a 0x3c35086a90d46 0x151c02386a6801f 0xf542a9401d801e)) (q (w 0x1a340a280228063 0x7435783ef0062 0x1a8c1a086350cc2 0xc2007c00f0002) (w 0x23e4026401d8936 0x1aa4356809f0d4a 0xf0c18087870d3e 0x151c23e84590a36))) (q (q (w 0x150c08b87d88047 0x1a8401182330086 0xf0c0a0868d0a6a 0xb8a011c4590a36) (w 0x4540a283d914da 0x7e428640338d52 0xd4406885c314ee 0x192413e8387071e)) (q (w 0x1a341e982730a92 0x17b41a081e70066 0xdc425285bf097a 0xce35485fd0a36) (w 0xcc29a8a610009 0x8c34483990736 0x17f40f384590a8e 0x1623e869f0d52))))))) (q (q (q (q (q (q (w 0x1fac01385390501 0xe642ef854914da 0x51434480e90cf2 0x6c067866b07a2) (w 0x423e80050d5e 0x12f42f985ed0b22 0x146c1b883410c6a 0x1a8c35485fd08b2)) (q (w 0x139a002c00f0d3e 0x52c0a0868d00ca 0x1a9c25285b10002 0x17a011c00f000a) (w 0x1a40ad85d1032a 0x6e41cc812714e6 0x18421b80230d12 0xf0c34f86a90bfa))) (q (q (w 0x3c35184590a36 0x1a9c01680050d4e 0x1a8c34f8459000a 0x14d43504005801e) (w 0x50438280cd0d1a 0x89c05b400f8296 0x1a2435285c70047 0x9e51686ad0372)) (q (w 0x3e0028001001e 0x1aa43528a551541 0xc04212826b0c32 0x3c05e8587068a) (w 0x1401480050002 0x6e422c860e801f 0x1db42f980cf004e 0x1400086a90d5e)))) (q (q (q (w 0x231c21e4027801e 0xd0433083d5049a 0x1c1e180b4805b 0xb434681450092) (w 0x4357800d04d6 0x12f42f98005001e 0x1ce2006c6a3004e 0x2440a5814100a2)) (q (w 0x42a383750372 0x343548431000a 0x2982007c6a50d5a 0x3c35783f7003a) (w 0x1a941a084550cc2 0x1a9c00086a90d5a 0x26400f400f801a 0x14007800d003f))) (q (q (w 0x4a400f8430801f 0x14007800d02ce 0x5140488006801f 0x1aa4357801d0d1a) (w 0x12f41a085f30cc2 0x13cc22c40078862 0x76354853d0622 0x1aa404c805b0d3d)) (q (w 0x1a340a286790d5e 0x400386af003a 0x1400686a7001e 0x99c37b40058d46) (w 0x14000800784da 0x6c4a78030801b 0x1abc0ec81450d1a 0xe2007c3410cc2))))) (q (q (q (q (w 0x7634486ad0372 0x17fc450826b01d9 0x9bc115846e803f 0x2ec18884ff0a86) (w 0xe5400f8a170bee 0x17cc357847d098a 0x9e1a08661097a 0x1a841e180030d3d)) (q (w 0x9c2eb84b1027a 0x19e43578689003a 0x4002800d001e 0x7c01240038866) (w 0x1a3431e824d0d5a 0x1abc21980030282 0xe0008005001a 0xf0c18880150d3d))) (q (q (w 0x1bfc073860f027a 0x1a2425e85f30372 0x12c157846c802b 0x19e400a826d0052) (w 0x4002800d001e 0x63c38c40038006 0x13841b981c3094e 0xa6c18f8499087a)) (q (w 0xf5412686630622 0x504346801b0062 0x11f426286a50006 0x198425285b10d5e) (w 0x3400786790682 0x72001c001000a 0x1400686af0cea 0x3e0018a2d0002)))) (q (q (q (w 0xc4188889b0d59 0x504346801b0c7a 0x19840018a2d001e 0x400686af0682) (w 0x151c01d4003800a 0x3403d8050801b 0x8a007c0030d4e 0x3c0a586890372)) (q (w 0x425c84d70dce 0x17da007c6a5000a 0x16c433c807b00aa 0x3c3538011094a) (w 0xc200ac0030d4a 0x514386868d0932 0x3c357801503b2 0x1400083410cc2))) (q (q (w 0x1a840068090801f 0x19e434683190a6a 0x1a9c000814b0282 0x3c34f80030862) (w 0xc4447e8678802b 0x89c307813d0aa2 0x1b9c00a86890372 0x1a7c00284b909ae)) (q (w 0xc6400d4015801e 0x6e0a581410cf2 0x11d200ec0910bed 0x51434683d50122) (w 0x4400e83190cf2 0x12f42fd80150d5e 0x10c435380010d3e 0x1aa007c003001e)))))) (q (q (q (q (q (w 0x183c20a80690786 0x17cc21b86790632 0xba00ac69f097a 0x7640a586890372) (w 0x10540108068803b 0x19e400a83190c1e 0x26434f8857003a 0x1a9c00084bd0be6)) (q (w 0x135c00784370006 0x5600284b90dce 0x19e200fc099001d 0x1ab400e81b9027a) (w 0x1a7c00d81ed0d12 0x3c00a8001003e 0xfb2000c0050006 0x79c280879302e6))) (q (q (w 0x600086a28007 0x11543c4853f0cf1 0x1e4a002c6ad0d52 0x14344822702ca) (w 0x1cfc34f84a50b7e 0x372002c6ad0d4a 0x1864033400f8f12 0x5625283010b7e)) (q (w 0x140078689044e 0x1635686a90d4a 0x1a2411380150d49 0x1ab43548005029e) (w 0x3e00886a6800b 0x382008c0050001 0x14e200ac2c90016 0x267200dca6d100a)))) (q (q (q (w 0x6c01589610d2a 0x4400ec6a50676 0xa541a440118002 0x3c403188670946) (w 0xdb4344880105be 0x894113822106a2 0x79c00987a70caa 0x1ab422a84330f3e)) (q (w 0x194435786170ef6 0xc043c383410cc2 0x1072009c6a90d4a 0x4c04881f5084a) (w 0x1abc30b87090d5a 0x1fa009c6a90d4a 0x7e35686af0cbe 0x1abc32185710d19))) (q (q (w 0x51c00d40218d42 0x84011c5710d1a 0x1abc00986a1003e 0x1e7c1d940138d4a) (w 0x1a3200fc6a50ed6 0x19e2013c08f0c86 0x942b84029813a 0x9343f6802b8d42)) (q (w 0x6a016c6430d1a 0x6a017c6a501e2 0x1a94263868d1566 0x8c01786a10d5e) (w 0x17ec016802f0d42 0x12942c486af0eda 0x1aa435283410cc2 0x205443a80828047))))) (q (q (q (q (w 0x2c00a86950836 0xaa005c1510292 0x6a00ac68d049a 0x5240a880150016) (w 0x2e35286af0046 0x1a3404787ed0d41 0xf0c23a40238c86 0x6c559841f01e2)) (q (w 0x6e35786a70046 0x13c407d82ad077d 0x1dac0f3853b108a 0x12a43ee83010f0e) (w 0x1a841e180910d4e 0x1a34047824d0aa6 0x1a9c1f7801b0292 0x10c435486a50d5e))) (q (q (w 0x12942c484bd0bf6 0x2e00583410cc2 0x155a008c0010022 0x89c4ef4007800e) (w 0x34344865d01ae 0x1ab435288650666 0x1c25285bf0d4e 0x3600686a68037)) (q (w 0x24425b80171401 0x1c218801b001a 0x82006c0010022 0x1cdc0a4868d0896) (w 0x4400081370d42 0x6e00686ad0d5e 0x108c19f8695083d 0x3642b886a08043)))) (q (q (q (w 0x1a2434682270006 0x1e1c010814f0292 0xd0418085bf0ca2 0x1abc356801b094a) (w 0x3400880010d4a 0x23c04886a08007 0x10c439b81490d1a 0x1a9c35784bd0bf6)) (q (w 0xd0433084a50b12 0x6e1808787003e 0x23c346801712b5 0x7c00d80910d42) (w 0x17ec2c486610f0e 0x12f425283410602 0xc21886af0d4e 0xe00680110002))) (q (q (w 0x107c44e89530d29 0x4dc00a400d842e 0x135c00681490d5e 0x2cec3348a00802f) (w 0x5426b80d91172 0x1abc0068149002e 0x3c048401589ae 0x1984346808f0d42)) (q (w 0xd040a485fb0b12 0x1a9c00684bd094a 0x5421884d70d5e 0x40088003001b) (w 0x136449b84e88007 0x2645168423013a 0x242c1a4400f8e8e 0xd44400809d0846)))))))) (q (q (q (q (q (w 0x28b40f380990b86 0x4400c86a08023 0x1ab400786af0f3e 0x3e2007ca2d08fa) (w 0x11fc0688267146e 0x89c51681e707be 0xfb2008c14f0d12 0x30c1eb80b908b6)) (q (w 0xe7432886610f0e 0xd0418084a9007a 0x1aa400886af0f3e 0x5243468a2d03ce) (w 0x3c0a78689044e 0x2afc02c40118d5a 0x16442df824501a6 0x11fc5268a6d100a))) (q (q (w 0x1a7c25e84a5004a 0x1a3411380110132 0x5240a88a4b0d12 0x28b40f3800f029e) (w 0x1aa400180010812 0x1e8c02740118d5a 0x16c014401587be 0x1fb434f80150d5e)) (q (w 0x12942d886a70d52 0x1cfc01386ae802b 0xc443f588b2802f 0x17b43538423013a) (w 0x5c34f86a1097a 0xd0433080150d42 0x12f42fd84a50b12 0x26402740158d4e)))) (q (q (q (w 0x540a884a50b62 0x4600180010022 0xa000c0090001 0x1200bc0090132) (w 0x3a002c001000e 0x1e0008011026a 0x79c180878700e2 0x82002c005145a)) (q (w 0x40018013026a 0x1a2411384fa801f 0x1e9c35083510216 0x28b400381e70032) (w 0xc042df8787001e 0x1ab400286af094a 0x2b2002c47d0002 0x19e40e4831b00ee))) (q (q (w 0x135c19d86a9003a 0x16c400b869f0002 0x2a003c005094a 0x17c420f400b801a) (w 0x2c516842309aa 0x360028001000e 0x2934536826b08c5 0x1a7c354800d02a2)) (q (w 0x141a08635002e 0x23a453e400d8002 0x29cc006888709fe 0x1c0058a2d03ce) (w 0x400283010f0e 0xe0048002800b 0x400881350029 0x155c0004007800a))))) (q (q (q (w 0x1ac0494009800e 0x1c002801707be 0x78a005c0010006 0x5240058b0b0c76) (w 0x400286a70012 0x1cca004c0070006 0x400389f90d2a 0x2e00180050012)) (q (w 0x362df80650f25 0x1a3400680790f09 0x1a24113841f0292 0x162435386ad0d5e) (w 0x1c4fc87ff094a 0xc00280090002 0x256c346400b8016 0x1abc05986a1011e))) (q (q (w 0x17ec1a086610d4e 0x2c2528589097a 0x4002800713f2 0x15a001c0090006) (w 0x419d8017000a 0x2602d8678800f 0x2acc004400b81e2 0x1a841fe84cd0d1a)) (q (w 0xfbc35486a70016 0x16c52540098d5e 0x1a7c35486af0012 0x1400b84090d4e) (w 0x143988001000e 0x30002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h55 h59 h61 h95 h96 h97 h107 h108 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u23 := (R (R (R Z3963 u15 15) u79 79) u87 87)
  have u27 := (R (R (R Z3964 u15 15) u79 79) u91 91)
  have u29 := (R (R (R Z3965 u15 15) u79 79) u93 93)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have good : Claims4 f s2259379 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1323 82),Z2381,Z3756⟩,⟨Z333,(R (R Z1770 u33 33) u43 43),(R (R Z2721 u55 55) u61 61),Z3913⟩,⟨(R u29 Z628 29),(R Z1984 u55 55),Z2966,(R u29 Z628 29)⟩,⟨(R u82 Z1000 82),(R u98 Z2163 98),Z3328,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u27 Z1398 27),(R (R Z2485 u111 111) u128 128),Z3801⟩,⟨Z405,(R u98 Z1828 98),Z2762,(R (R Z3971 u15 15) u79 79)⟩,⟨Z707,Z2028,Z3010,Z707⟩,⟨(R u18 Z1089 18),Z2276,Z3495,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3833⟩,⟨(R u65 Z452 65),Z1882,(R Z2804 u114 114),Z4127⟩,⟨(R u96 Z815 96),Z2055,(R (R Z3119 u123 123) u128 128),(R u96 Z815 96)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R Z2328 u111 111) u125 125),Z3589,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨Z277,(R Z1551 u93 93),Z2678,Z3873⟩,⟨Z574,(R u34 Z1917 34),(R (R Z2909 u119 119) u128 128),Z4161⟩,⟨(R u27 Z926 27),Z2096,(R Z3228 u125 125),(R u27 Z926 27)⟩,⟨(R u29 Z1242 29),Z2359,Z3661,(R u29 Z1242 29)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1331 82),Z2435,Z3761⟩,⟨(R (R Z352 u79 79) u87 87),(R u107 Z1780 107),Z2732,(R (R Z3919 u15 15) u79 79)⟩,⟨Z651,(R Z2006 u111 111),(R Z2989 u50 50),Z651⟩,⟨(R u82 Z1012 82),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3339,(R u82 Z1012 82)⟩⟩,⟨⟨Z172,(R u96 Z1432 96),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3808⟩,⟨(R u1 Z423 1),(R u98 Z1841 98),(R Z2778 u50 50),(R (R Z3977 u15 15) u79 79)⟩,⟨Z718,Z2040,(R Z3016 u114 114),Z718⟩,⟨(R u82 Z1108 82),(R Z2299 u61 61),Z3538,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u29 Z1508 29),(R (R Z2642 u119 119) u123 123),Z3847⟩,⟨Z497,Z1892,Z2872,Z4132⟩,⟨(R u96 Z819 96),Z2060,Z3194,(R u96 Z819 96)⟩,⟨(R u23 Z1192 23),Z2332,Z3596,(R u23 Z1192 23)⟩⟩,⟨⟨Z288,(R u96 (R u95 Z1637 95) 96),Z2682,Z3879⟩,⟨Z594,(R u98 Z1937 98),Z2922,Z594⟩,⟨(R (R (R Z964 u81 81) u87 87) u91 91),Z2109,(R u63 Z3266 63),(R (R (R Z964 u81 81) u87 87) u91 91)⟩,⟨Z1271,Z2364,Z3682,Z1271⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u27 Z1343 27),Z2456,Z3773⟩,⟨Z378,(R u107 Z1792 107),(R Z2749 u119 119),Z3951⟩,⟨(R (R Z668 u79 79) u93 93),Z2011,Z2994,(R (R Z668 u79 79) u93 93)⟩,⟨(R u29 Z1032 29),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3397,(R u29 Z1032 29)⟩⟩,⟨⟨Z185,(R u96 Z1438 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3817⟩,⟨(R u65 Z437 65),Z1855,Z2783,Z4104⟩,⟨Z722,Z2044,Z3086,Z722⟩,⟨(R u82 Z1120 82),Z2309,Z3543,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1526 u32 32),(R (R Z2646 u119 119) u123 123),Z3858⟩,⟨Z512,(R Z1900 u97 97),(R Z2883 u55 55),Z4139⟩,⟨(R u96 Z823 96),Z2064,(R Z3200 u61 61),(R u96 Z823 96)⟩,⟨(R u96 Z1222 96),Z2343,Z3632,(R u96 Z1222 96)⟩⟩,⟨⟨Z300,(R (R u96 Z1658 96) u128 128),Z2692,Z3883⟩,⟨Z612,(R u98 Z1944 98),(R (R Z2938 u59 59) u61 61),Z612⟩,⟨(R u18 Z981 18),(R u34 Z2128 34),(R u63 Z3272 63),(R u18 Z981 18)⟩,⟨Z1288,Z2369,Z3697,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R u27 Z1366 27) u31 31) u59 59),Z2461,Z3787⟩,⟨Z401,(R u34 Z1802 34),Z2753,Z3957⟩,⟨Z681,Z2020,Z3001,Z681⟩,⟨(R (R (R Z1070 u81 81) u87 87) u93 93),Z2241,Z3447,(R (R (R Z1070 u81 81) u87 87) u93 93)⟩⟩,⟨⟨Z194,(R u29 Z1464 29),Z2598,Z3828⟩,⟨(R u65 Z446 65),(R Z1875 u33 33),Z2794,Z4110⟩,⟨Z790,Z2051,(R Z3094 u59 59),Z790⟩,⟨(R u23 Z1141 23),(R Z2324 u111 111),Z3574,(R u23 Z1141 23)⟩⟩,⟨⟨Z249,(R u96 Z1541 96),Z2656,Z3862⟩,⟨(R u107 Z547 107),(R u34 Z1906 34),Z2901,Z4156⟩,⟨(R u82 Z910 82),(R (R Z2088 u33 33) u43 43),(R (R Z3224 u125 125) u128 128),(R u82 Z910 82)⟩,⟨(R u96 Z1228 96),Z2354,Z3639,(R u96 Z1228 96)⟩⟩,⟨⟨(R u23 Z316 23),(R u98 Z1739 98),(R Z2697 u114 114),(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z617 u108 108),Z1959,(R (R Z2961 u123 123) u125 125),(R Z617 u108 108)⟩,⟨Z995,(R u98 Z2151 98),Z3320,Z995⟩,⟨(R u18 Z1303 18),Z2375,Z3738,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z1325 82),(R u63 Z2385 63),Z3758⟩,⟨(R (R Z347 u79 79) u87 87),(R u107 Z1777 107),(R (R Z2722 u55 55) u61 61),Z3914⟩,⟨(R u29 Z637 29),Z1985,Z2969,(R u29 Z637 29)⟩,⟨(R u82 Z1008 82),(R Z2166 u108 108),Z3333,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u27 Z1402 27),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3803⟩,⟨Z406,(R u98 Z1829 98),Z2767,(R (R Z3972 u15 15) u79 79)⟩,⟨Z714,Z2029,(R Z3012 u114 114),Z714⟩,⟨(R u18 Z1094 18),Z2283,Z3496,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z221 65),Z1500,(R (R Z2620 u55 55) u59 59),Z3835⟩,⟨Z471,Z1886,(R Z2805 u114 114),Z4128⟩,⟨Z816,Z2056,(R (R (R Z3120 u108 108) u123 123) u128 128),Z816⟩,⟨Z1182,Z2329,Z3593,Z1182⟩⟩,⟨⟨Z281,(R u96 (R u95 Z1633 95) 96),Z2679,Z3874⟩,⟨Z575,(R u34 Z1922 34),(R (R Z2910 u119 119) u128 128),Z4163⟩,⟨(R u27 (R u23 Z934 23) 27),(R u107 Z2102 107),(R u63 Z3235 63),(R u27 (R u23 Z934 23) 27)⟩,⟨Z1245,Z2361,Z3663,Z1245⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1332 82),Z2446,Z3762⟩,⟨Z353,(R u107 Z1781 107),Z2733,Z3930⟩,⟨Z653,(R (R Z2008 u111 111) u119 119),(R Z2990 u50 50),Z653⟩,⟨Z1021,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3341,Z1021⟩⟩,⟨⟨Z175,(R u96 Z1433 96),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3810⟩,⟨(R u1 Z424 1),(R Z1850 u108 108),(R Z2779 u50 50),(R (R Z3978 u15 15) u79 79)⟩,⟨Z719,Z2041,(R Z3017 u114 114),Z719⟩,⟨(R u82 Z1109 82),(R Z2300 u61 61),Z3539,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u29 Z1509 29),(R Z2643 u119 119),Z3848⟩,⟨Z498,Z1893,Z2875,Z4135⟩,⟨(R u96 Z820 96),Z2061,Z3195,(R u96 Z820 96)⟩,⟨Z1198,Z2333,Z3601,Z1198⟩⟩,⟨⟨Z293,(R u96 (R u95 Z1638 95) 96),Z2683,Z3880⟩,⟨Z597,(R u98 Z1938 98),(R (R Z2933 u59 59) u61 61),Z597⟩,⟨(R (R (R Z969 u81 81) u87 87) u91 91),(R Z2115 u97 97),(R u63 Z3267 63),(R (R (R Z969 u81 81) u87 87) u91 91)⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),Z2365,Z3684,(R (R (R Z1282 u81 81) u91 91) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u27 Z1355 27),Z2458,Z3774⟩,⟨Z387,(R Z1795 u97 97),(R (R Z2750 u119 119) u125 125),Z3952⟩,⟨(R (R Z670 u79 79) u93 93),Z2013,Z2995,(R (R Z670 u79 79) u93 93)⟩,⟨(R u29 (R u23 Z1037 23) 29),Z2235,Z3399,(R u29 (R u23 Z1037 23) 29)⟩⟩,⟨⟨Z187,(R u96 Z1439 96),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3823⟩,⟨(R u65 Z440 65),Z1866,Z2787,Z4105⟩,⟨Z723,Z2045,Z3087,Z723⟩,⟨(R u82 Z1121 82),Z2311,Z3546,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1538 96),Z2647,Z3859⟩,⟨(R u27 Z515 27),(R Z1901 u97 97),(R Z2884 u55 55),Z4140⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2070,(R Z3201 u61 61),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u96 Z1223 96),Z2344,Z3633,(R u96 Z1223 96)⟩⟩,⟨⟨(R u23 Z303 23),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2693,Z3884⟩,⟨(R Z613 u108 108),(R u98 Z1948 98),Z2946,(R Z613 u108 108)⟩,⟨(R u18 Z983 18),(R u34 Z2131 34),Z3317,(R u18 Z983 18)⟩,⟨(R u18 Z1290 18),Z2370,Z3726,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R u27 Z1367 27) u31 31) u59 59),Z2476,Z3789⟩,⟨Z402,(R u34 Z1810 34),Z2755,Z3959⟩,⟨Z683,Z2021,Z3003,Z683⟩,⟨(R (R (R Z1071 u81 81) u87 87) u93 93),Z2242,Z3488,(R (R (R Z1071 u81 81) u87 87) u93 93)⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2610,Z3829⟩,⟨(R u65 Z447 65),(R Z1877 u33 33),Z2795,Z4112⟩,⟨Z792,Z2052,(R Z3096 u59 59),Z792⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R Z2325 u111 111) u125 125),Z3575,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨Z261,(R u96 Z1542 96),Z2664,Z3864⟩,⟨(R (R Z559 u79 79) u91 91),(R u34 Z1910 34),Z2904,Z4157⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u107 Z2091 107),(R (R Z3225 u125 125) u128 128),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1231 u87 87),Z2356,Z3641,(R Z1231 u87 87)⟩⟩,⟨⟨(R u23 Z319 23),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2699 u114 114),Z3906⟩,⟨Z618,(R Z1979 u55 55),(R Z2962 u123 123),Z618⟩,⟨(R u82 Z997 82),(R u98 Z2152 98),Z3321,(R u82 Z997 82)⟩,⟨Z1311,Z2376,Z3739,Z1311⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1328 82),(R u63 Z2390 63),Z3759⟩,⟨(R (R Z350 u79 79) u87 87),Z1778,(R (R Z2724 u55 55) u61 61),Z3916⟩,⟨(R u29 Z638 29),Z1997,Z2977,(R u29 Z638 29)⟩,⟨(R u82 Z1009 82),(R u107 Z2211 107),Z3335,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u27 Z1403 27),Z2488,Z3805⟩,⟨(R u1 Z417 1),(R u98 Z1837 98),Z2768,(R (R Z3975 u15 15) u79 79)⟩,⟨Z715,Z2031,(R Z3013 u114 114),Z715⟩,⟨(R u82 Z1103 82),Z2285,Z3508,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u29 Z1506 29),Z2623,Z3837⟩,⟨Z486,Z1887,Z2859,Z4129⟩,⟨(R u96 Z817 96),Z2057,(R (R (R Z3122 u108 108) u123 123) u128 128),(R u96 Z817 96)⟩,⟨(R u23 Z1186 23),Z2330,Z3594,(R u23 Z1186 23)⟩⟩,⟨⟨Z282,(R u96 (R u95 Z1634 95) 96),Z2680,Z3875⟩,⟨Z585,(R u98 Z1932 98),(R Z2911 u128 128),Z4164⟩,⟨(R u27 (R u23 Z935 23) 27),(R u107 Z2103 107),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u27 (R u23 Z935 23) 27)⟩,⟨(R u29 (R u27 Z1247 27) 29),Z2362,Z3668,(R u29 (R u27 Z1247 27) 29)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1334 82),Z2448,Z3763⟩,⟨Z363,(R u107 Z1789 107),(R (R Z2747 u119 119) u125 125),(R (R Z3940 u15 15) u79 79)⟩,⟨(R (R Z665 u79 79) u93 93),(R (R Z2009 u111 111) u119 119),(R Z2991 u50 50),(R (R Z665 u79 79) u93 93)⟩,⟨Z1023,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3384,Z1023⟩⟩,⟨⟨Z176,Z1436,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3813⟩,⟨Z429,Z1852,Z2781,(R (R Z3979 u15 15) u79 79)⟩,⟨Z720,Z2042,Z3071,Z720⟩,⟨(R u82 Z1114 82),(R Z2302 u61 61),Z3540,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u29 Z1510 29),(R Z2644 u123 123),Z3849⟩,⟨(R Z509 u66 66),Z1894,(R Z2880 u55 55),Z4136⟩,⟨Z821,Z2062,(R Z3198 u61 61),Z821⟩,⟨Z1201,Z2339,Z3613,Z1201⟩⟩,⟨⟨(R Z296 u66 66),(R u96 (R u95 Z1640 95) 96),Z2690,Z3881⟩,⟨Z599,(R u98 Z1942 98),(R (R Z2934 u59 59) u61 61),Z599⟩,⟨(R u18 Z971 18),(R u34 Z2119 34),(R u63 Z3269 63),(R u18 Z971 18)⟩,⟨(R (R (R Z1283 u81 81) u91 91) u93 93),Z2367,Z3686,(R (R (R Z1283 u81 81) u91 91) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R u27 Z1363 27) u31 31) u59 59),Z2459,Z3784⟩,⟨Z398,Z1799,(R Z2751 u125 125),Z3955⟩,⟨Z671,Z2016,Z2997,Z671⟩,⟨(R u29 (R u23 Z1038 23) 29),Z2236,Z3408,(R u29 (R u23 Z1038 23) 29)⟩⟩,⟨⟨(R Z190 u66 66),(R u29 Z1453 29),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3826⟩,⟨(R u65 Z441 65),Z1867,Z2788,Z4108⟩,⟨Z777,Z2046,(R Z3092 u59 59),Z777⟩,⟨Z1126,Z2320,Z3550,Z1126⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1539 96),Z2652,Z3860⟩,⟨(R (R Z534 u15 15) u43 43),(R Z1903 u97 97),Z2897,Z4153⟩,⟨(R u82 Z906 82),Z2074,Z3220,(R u82 Z906 82)⟩,⟨(R u96 Z1225 96),Z2345,Z3635,(R u96 Z1225 96)⟩⟩,⟨⟨Z307,(R u98 Z1735 98),(R Z2695 u114 114),Z3885⟩,⟨(R Z614 u108 108),Z1955,(R (R Z2959 u123 123) u125 125),(R Z614 u108 108)⟩,⟨(R u18 Z985 18),(R u34 Z2134 34),Z3318,(R u18 Z985 18)⟩,⟨(R u18 Z1297 18),Z2371,Z3733,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1394,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3792⟩,⟨Z403,(R u34 Z1813 34),Z2756,Z3960⟩,⟨Z700,Z2025,Z3004,Z700⟩,⟨(R (R (R Z1075 u81 81) u87 87) u93 93),Z2243,Z3489,(R (R (R Z1075 u81 81) u87 87) u93 93)⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3830⟩,⟨(R u65 Z449 65),Z1880,Z2799,Z4113⟩,⟨Z795,Z2053,Z3112,Z795⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R (R Z2326 u111 111) u125 125),Z3577,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩,⟨⟨Z275,Z1545,Z2665,Z3866⟩,⟨Z571,(R u34 Z1911 34),(R (R Z2906 u119 119) u128 128),Z4158⟩,⟨Z917,(R u107 Z2093 107),(R (R Z3226 u125 125) u128 128),Z917⟩,⟨Z1235,Z2357,Z3642,Z1235⟩⟩,⟨⟨(R Z322 u15 15),Z1746,Z2700,Z3908⟩,⟨(R u29 Z624 29),(R Z1982 u55 55),(R (R Z2964 u123 123) u125 125),(R u29 Z624 29)⟩,⟨(R u82 Z998 82),(R u98 Z2160 98),Z3325,(R u82 Z998 82)⟩,⟨(R u82 Z1316 82),Z2377,Z3741,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1329 82),(R u63 Z2396 63),Z3760⟩,⟨(R (R Z351 u79 79) u87 87),Z1779,(R (R Z2726 u55 55) u61 61),Z3917⟩,⟨(R Z640 u15 15),(R (R Z2005 u111 111) u119 119),Z2978,(R Z640 u15 15)⟩,⟨(R u82 Z1011 82),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3337,(R u82 Z1011 82)⟩⟩,⟨⟨Z146,(R u27 Z1404 27),Z2499,Z3806⟩,⟨(R u1 Z421 1),(R u98 Z1838 98),(R Z2776 u50 50),(R (R Z3976 u15 15) u79 79)⟩,⟨Z716,Z2039,(R Z3015 u114 114),Z716⟩,⟨(R u82 Z1107 82),(R Z2297 u61 61),Z3536,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u29 Z1507 29),(R (R Z2641 u119 119) u123 123),Z3841⟩,⟨Z489,Z1888,Z2870,Z4131⟩,⟨Z818,Z2059,Z3177,Z818⟩,⟨(R u23 Z1189 23),Z2331,Z3595,(R u23 Z1189 23)⟩⟩,⟨⟨Z287,(R u96 (R u95 Z1635 95) 96),Z2681,Z3876⟩,⟨Z593,(R u98 Z1936 98),Z2912,Z4167⟩,⟨(R u27 Z937 27),(R u107 Z2106 107),(R u63 Z3265 63),(R u27 Z937 27)⟩,⟨(R u29 (R u27 Z1248 27) 29),Z2363,Z3680,(R u29 (R u27 Z1248 27) 29)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1337,Z2453,Z3765⟩,⟨Z377,(R u107 Z1790 107),(R (R Z2748 u119 119) u125 125),Z3949⟩,⟨(R (R Z667 u79 79) u93 93),(R (R Z2010 u111 111) u119 119),Z2992,(R (R Z667 u79 79) u93 93)⟩,⟨(R u29 (R u23 Z1025 23) 29),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3385,(R u29 (R u23 Z1025 23) 29)⟩⟩,⟨⟨Z184,(R u96 Z1437 96),Z2525,Z3816⟩,⟨(R u65 Z434 65),Z1854,Z2782,(R (R Z3980 u15 15) u79 79)⟩,⟨Z721,Z2043,Z3085,Z721⟩,⟨(R u82 Z1115 82),Z2307,Z3542,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1519,(R (R Z2645 u119 119) u123 123),Z3854⟩,⟨(R Z510 u66 66),Z1898,(R Z2881 u55 55),Z4137⟩,⟨(R u96 Z822 96),Z2063,(R Z3199 u61 61),(R u96 Z822 96)⟩,⟨(R Z1208 u32 32),Z2341,Z3620,(R Z1208 u32 32)⟩⟩,⟨⟨(R Z298 u66 66),(R u96 Z1649 96),Z2691,Z3882⟩,⟨Z605,(R u98 Z1943 98),(R (R Z2935 u59 59) u61 61),Z605⟩,⟨(R u18 Z972 18),(R u34 Z2125 34),(R u63 Z3270 63),(R u18 Z972 18)⟩,⟨(R (R (R Z1287 u81 81) u91 91) u93 93),Z2368,Z3688,(R (R (R Z1287 u81 81) u91 91) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R u27 Z1364 27) u31 31) u59 59),Z2460,Z3786⟩,⟨Z400,(R u34 Z1801 34),(R (R Z2752 u119 119) u125 125),Z3956⟩,⟨Z674,Z2019,Z2998,Z674⟩,⟨Z1059,Z2240,Z3428,Z1059⟩⟩,⟨⟨(R Z191 u66 66),(R u29 Z1455 29),Z2594,Z3827⟩,⟨(R u65 Z443 65),Z1872,Z2793,Z4109⟩,⟨Z788,Z2047,(R Z3093 u59 59),Z788⟩,⟨(R u23 Z1130 23),(R (R Z2323 u111 111) u125 125),Z3564,(R u23 Z1130 23)⟩⟩,⟨⟨Z244,(R u96 Z1540 96),Z2653,Z3861⟩,⟨(R u107 Z542 107),Z1905,Z2898,Z4154⟩,⟨(R u82 Z907 82),Z2083,Z3221,(R u82 Z907 82)⟩,⟨(R u96 Z1226 96),Z2348,Z3637,(R u96 Z1226 96)⟩⟩,⟨⟨(R u23 Z310 23),(R u98 Z1736 98),(R Z2696 u114 114),Z3886⟩,⟨(R Z616 u108 108),Z1958,(R (R Z2960 u123 123) u125 125),(R Z616 u108 108)⟩,⟨(R u18 Z986 18),(R u98 Z2148 98),Z3319,(R u18 Z986 18)⟩,⟨(R u18 Z1299 18),Z2374,Z3735,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u27 Z1397 27),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3799⟩,⟨Z404,(R u98 Z1826 98),Z2757,(R (R Z3969 u15 15) u79 79)⟩,⟨Z704,Z2026,Z3007,Z704⟩,⟨(R u18 Z1087 18),(R Z2247 u43 43),Z3491,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3832⟩,⟨(R u65 Z450 65),Z1881,(R Z2802 u114 114),Z4124⟩,⟨Z814,Z2054,(R (R (R Z3118 u108 108) u123 123) u128 128),Z814⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R Z2327 u125 125),Z3579,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩,⟨⟨Z276,Z1546,(R Z2673 u50 50),Z3868⟩,⟨Z572,(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128),Z4160⟩,⟨(R u27 (R u23 Z922 23) 27),(R u107 Z2094 107),(R (R Z3227 u125 125) u128 128),(R u27 (R u23 Z922 23) 27)⟩,⟨(R u29 (R u27 Z1236 27) 29),Z2358,Z3644,(R u29 (R u27 Z1236 27) 29)⟩⟩,⟨⟨Z330,Z1765,Z2710,Z3909⟩,⟨(R u29 Z626 29),(R Z1983 u55 55),Z2965,(R u29 Z626 29)⟩,⟨(R u82 Z999 82),(R u98 Z2161 98),Z3327,(R u82 Z999 82)⟩,⟨(R u82 Z1319 82),Z2380,Z3745,(R u82 Z1319 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
