import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14630600794) (lf 155655) (lf 155655)) (lf 15637881001) (lf 113813011087502) (lf 66527500640313)) (node (lf 1187857) (lf 4094074931) (lf 118211661586583) (lf 3162451)) (node (lf 6789122479188201341064) (lf 68723839311901) (lf 6375989279) (lf 15369207836)) (node (lf 35736342749201) (lf 127007486189767) (lf 132507057627309) (lf 13087752250))) (node (node (node (lf 11208351879) (lf 131956831289446) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 132505178595473) (lf 576529479565672508)) (node (lf 10134659219) (lf 9002857885867424759956) (lf 119311441764505) (lf 3219847)) (node (lf 102814874558611) (lf 139100905971869) (lf 827491) (lf 119857371365406)) (node (lf 106113677910161) (lf 14027399367) (lf 62129722695761) (lf 119859653066816))) (node (node (lf 10403045515) (lf 35737416622121) (lf 133605092909203) (lf 576525630872207422)) (node (lf 117108525703317) (lf 66524279021593) (lf 1810525) (lf 133050571571216)) (node (lf 3394471143134332141588) (lf 4722659250934043246624) (lf 127008828350631) (lf 1597603)) (node (lf 1466531) (lf 120410282221707) (lf 531488535422451762) (lf 15436636262))) (node (node (lf 918828892453707914) (lf 1080969475564863656) (lf 16443449557) (lf 3326245)) (node (lf 10671546515) (lf 12685107379) (lf 139103053717661) (lf 10201415704)) (node (lf 88521357615255) (lf 1728707) (lf 132506789404841) (lf 12482723886)) (node (lf 15503532199) (lf 15906513101) (lf 1103514964915290292) (lf 131955220676686)))) (node (node (node (node (lf 1597575) (lf 138553095848026) (lf 1597575) (lf 1597575)) (lf 58827831894059) (lf 7583965263) (lf 4722911483302723125304)) (node (lf 97317584773263) (lf 7852204085) (lf 118211594469526) (lf 3211625)) (node (lf 7969822190145161576584) (lf 106115557187765) (lf 6241787937) (lf 133051376877596)) (node (lf 35736342732817) (lf 118211393151111) (lf 7584211051) (lf 12483076154))) (node (node (node (lf 13356032135) (lf 16107044970) (lf 13356032135) (lf 13356032135)) (lf 15906349229) (lf 941365585509941392) (lf 16980484285)) (node (lf 10403111059) (lf 12013854871) (lf 1794139) (lf 10939924496)) (node (lf 120409073885339) (lf 4362592315) (lf 1876195) (lf 10604068894)) (node (lf 106113677861009) (lf 14564335817) (lf 4722875450107657584688) (lf 12885770304))) (node (node (lf 13624369291) (lf 62125695688721) (lf 8929206032956583854226) (lf 8658067521)) (node (lf 954862087519273109) (lf 12416622745) (lf 6241869853) (lf 86871619387416)) (node (lf 121508719730843) (lf 869298094524989600) (lf 127558852591782) (lf 14630469667)) (node (lf 1417379) (lf 981897982089117834) (lf 134706483585203) (lf 16107724912))) (node (node (lf 43433863553039) (lf 1466419) (lf 16443416725) (lf 3211577)) (node (lf 118208171532423) (lf 12550824091) (lf 1135028616763703452) (lf 138548666662936)) (node (lf 720663361889681550) (lf 1679555) (lf 495455339820105770) (lf 13825065006)) (node (lf 3825541159) (lf 1695823) (lf 8121147479) (lf 119861129461846)))) (node (node (node (node (lf 1335443) (lf 1876074) (lf 1335443) (lf 1335443)) (lf 102266058326154) (lf 7583965257) (lf 2072763)) (node (lf 6493974569610265067656) (lf 12148170901) (lf 8120901719) (lf 3309933)) (node (lf 50029859676187) (lf 103916399665309) (lf 576512435256164384) (lf 10940039198)) (node (lf 2214797329) (lf 8486430125394151096454) (lf 7449960551) (lf 131953878499386))) (node (node (node (lf 92919001391241) (lf 133057014022256) (lf 92919001391241) (lf 92919001391241)) (lf 4058562945784431853606) (lf 102157552558725185994768402) (lf 1056863)) (node (lf 14161240211) (lf 101167016493206) (lf 423388398255423514) (lf 13087408144)) (node (lf 120407194820747) (lf 4228341791) (lf 1892455) (lf 138549069316126)) (node (lf 864779649611399312) (lf 14564270217) (lf 132506990739664) (lf 138551351017536))) (node (node (lf 95117487743115) (lf 106114751766673) (lf 7852433491) (lf 1056881)) (node (lf 10268893331) (lf 106115288703129) (lf 8389369933) (lf 105563317338136)) (node (lf 6936696433977169445004) (lf 106115221553312) (lf 62129454243913) (lf 15436374118)) (node (lf 1876137) (lf 6241787981) (lf 133605898215603) (lf 1597560))) (node (node (lf 87420906365063) (lf 16308936883) (lf 4353854988144777773126) (lf 3178821)) (node (lf 1253401) (lf 35738222026805) (lf 778327) (lf 102265050841116)) (node (lf 87971601760398) (lf 1876169) (lf 68727060930667) (lf 1876014)) (node (lf 11879653543) (lf 4058707078016750108686) (lf 13798705064518622167126) (lf 14362165334)))) (node (node (node (node (lf 9597689991) (lf 983141) (lf 9597689991) (lf 9597689991)) (lf 3288702989) (lf 132505178595533) (lf 138554707230906)) (node (lf 7674638256168252850312) (lf 16443187381) (lf 5973385241) (lf 3277175)) (node (lf 87421711769747) (lf 139101174472885) (lf 106994141352965631956762658) (lf 10603749406)) (node (lf 88521357631633) (lf 7047028807) (lf 7449927727) (lf 12885450816))) (node (node (node (lf 5033517067) (lf 138554706460786) (lf 5033517067) (lf 5033517067)) (lf 4058562945234340462606) (lf 118211795902611) (lf 974911)) (node (lf 86321931657363) (lf 35737953542169) (lf 120410684874907) (lf 15369109520)) (node (lf 8043618172539944263826) (lf 35738221944865) (lf 4353927054535982366758) (lf 12885426211)) (node (lf 417827) (lf 58829979639883) (lf 1990771) (lf 14630469699))) (node (node (lf 95118293082253) (lf 132504104607913) (lf 14832804051) (lf 3178789)) (node (lf 118208171548823) (lf 279256166205636650) (lf 121510733455517) (lf 119856968712216)) (node (lf 8117414155484147122316) (lf 680003) (lf 108807456308923179341512744) (lf 16241680498)) (node (lf 1026919682631073954) (lf 14832738507) (lf 68727597867093) (lf 119860592590926))) (node (node (lf 113810124955783) (lf 16308920467) (lf 4353854987594686316566) (lf 3293509)) (node (lf 101715631349911) (lf 68723570860077) (lf 6376087631) (lf 113260167282716)) (node (lf 35736342749213) (lf 1026937276964864194) (lf 110016382146554406048989228) (lf 16241279022)) (node (lf 12416589993) (lf 114363102478534) (lf 66528440295481) (lf 138552827412566))))) (node (node (node (node (node (lf 1138823) (lf 131956025983066) (lf 1138823) (lf 1138823)) (lf 8560118009301034123400) (lf 1712209) (lf 4722911483303528562776)) (node (lf 2951695242168969052172) (lf 7852171315) (lf 118761685926086) (lf 3277139)) (node (lf 7969714099905612644488) (lf 68723570810909) (lf 6241853521) (lf 126454307012636)) (node (lf 2214846481) (lf 127008023060679) (lf 1135039063399366860) (lf 113262180548666))) (node (node (node (lf 13355835527) (lf 133056342933606) (lf 13355835527) (lf 13355835527)) (lf 11879686285) (lf 132505178579089) (lf 576529479565541436)) (node (lf 10403094675) (lf 12416606375) (lf 119311441666201) (lf 83572547584016)) (node (lf 120407060603027) (lf 139100905906333) (lf 860261) (lf 10604027934)) (node (lf 88521223381137) (lf 14564270279) (lf 4722875450107926216784) (lf 12885729344))) (node (node (lf 11476787339) (lf 62125695688745) (lf 133605361344659) (lf 8658067577)) (node (lf 117110136348821) (lf 11511056563710483300376) (lf 6241869909) (lf 9664659472)) (node (lf 3394471143134332141580) (lf 106115557171377) (lf 127558852821190) (lf 13825761358)) (node (lf 1859747) (lf 120410416439435) (lf 531487984525656114) (lf 868419))) (node (node (lf 1171471) (lf 1080961228892078224) (lf 14564368533) (lf 3162407)) (node (lf 118208171532435) (lf 12685107355) (lf 139103053652125) (lf 131951596797976)) (node (lf 88521357615247) (lf 1859779) (lf 1049465172316979368) (lf 12885426222)) (node (lf 15503515783) (lf 14027432077) (lf 1135041811574325428) (lf 133054732320846)))) (node (node (node (node (lf 1204363) (lf 15435874405) (lf 1204363) (lf 1204363)) (lf 102815948431499) (lf 5436465169) (lf 4722911482203211497528)) (node (lf 114910844559503) (lf 4094074901) (lf 1777753) (lf 3309929)) (node (lf 7969822190145161560200) (lf 106115557187757) (lf 576512435524665424) (lf 10469965852)) (node (lf 2214830097) (lf 127007486173319) (lf 7584211047) (lf 15369453626))) (node (node (node (lf 7305658333200028598407) (lf 16241279082) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218125) (lf 1080978823225868432) (lf 1139544861982818492)) (node (lf 12013723795) (lf 101167016493206) (lf 423388948615282762) (lf 9664053264)) (node (lf 102815008776339) (lf 4362592303) (lf 1908965) (lf 131951999451166)) (node (lf 725166411895472272) (lf 15638077641) (lf 132507057856721) (lf 131954281152576))) (node (node (lf 13624500363) (lf 62126769446957) (lf 8929206034056095482002) (lf 8658034801)) (node (lf 1237015) (lf 12953526441) (lf 68725718605853) (lf 10939990040)) (node (lf 103914654638221) (lf 106115490054320) (lf 127008761233574) (lf 14631067738)) (node (lf 1482915) (lf 5436448843) (lf 16309313747) (lf 16241279043))) (node (node (lf 43433863667727) (lf 11289920812058490978322) (lf 9003002018649834406036) (lf 3277113)) (node (lf 14429708439) (lf 12550758555) (lf 1135028616763637916) (lf 86871887822876)) (node (lf 720663361889681550) (lf 1745091) (lf 495455339819909162) (lf 14362001454)) (node (lf 7046766631) (lf 4058707078566841499718) (lf 7986896999) (lf 14362124374)))) (node (node (node (node (lf 1597587) (lf 16108003440) (lf 1597587) (lf 1597587)) (lf 4094009387) (lf 5436416017) (lf 1990875)) (node (lf 7674566190327676371080) (lf 16443154611) (lf 5973401625) (lf 3285391)) (node (lf 50031738724379) (lf 103916399599773) (lf 576511335744536608) (lf 10603577374)) (node (lf 4362346521) (lf 8486466154191170060422) (lf 7449960527) (lf 133053390143546))) (node (node (node (lf 110511187435657) (lf 16107110512) (lf 110511187435657) (lf 110511187435657)) (lf 4058499894839557275662) (lf 102158438002440724053245970) (lf 1056831)) (node (lf 14161436819) (lf 12349390998) (lf 14832853203) (lf 113259361976336)) (node (lf 120409073901723) (lf 4228243487) (lf 65427989127207) (lf 376867)) (node (lf 1335331) (lf 8560262142083443769480) (lf 132506990739632) (lf 13826023502))) (node (node (lf 112709673787531) (lf 132504104607917) (lf 7852466261) (lf 8657969217)) (node (lf 118207768879251) (lf 106115288604825) (lf 6241755165) (lf 13087473688)) (node (lf 8117288054694580748428) (lf 1597507) (lf 66527500755017) (lf 1335402)) (node (lf 1482925) (lf 5436448781) (lf 1099011914909499570) (lf 16912449603))) (node (node (lf 113809185431687) (lf 102816485367955) (lf 3468384250458863616022) (lf 3195205)) (node (lf 3246879176145877778452) (lf 35738222026797) (lf 778319) (lf 105563585773596)) (node (lf 87421510402190) (lf 1745101) (lf 68726792478797) (lf 15435874350)) (node (lf 12416524455) (lf 114912858300615) (lf 66528440393817) (lf 131955757547606)))) (node (node (node (node (lf 11208302727) (lf 1876088) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 114912858316945) (lf 2072701)) (node (lf 7674638256168252833928) (lf 12685058197) (lf 8120901705) (lf 3309943)) (node (lf 87421711769739) (lf 106115557073053) (lf 1035953273856082082) (lf 13087522846)) (node (lf 106113677910173) (lf 5973352521) (lf 7449731119) (lf 13087801408))) (node (node (node (lf 9597722763) (lf 16912449656) (lf 9597722763) (lf 9597722763)) (lf 1450033) (lf 133605361361107) (lf 909407)) (node (lf 117108257235091) (lf 66524816023605) (lf 14698569883) (lf 126453501706256)) (node (lf 8043618172539944263818) (lf 4722659250934311747632) (lf 4353927053985891008550) (lf 12886237248)) (node (lf 811043) (lf 99739700883462732043010058) (lf 64329148424243) (lf 14631329882))) (node (node (lf 112710479126669) (lf 132503030800529) (lf 16443416787) (lf 3195173)) (node (lf 10268893319) (lf 279256166205636634) (lf 139103053766861) (lf 10201374744)) (node (lf 8117414157133615890572) (lf 811075) (lf 108807751456828358694338600) (lf 983075)) (node (lf 1368103) (lf 15906480331) (lf 68727597867061) (lf 15369617486))) (node (node (lf 711647915559436422) (lf 8929061900174174208146) (lf 119311441748167) (lf 3342661)) (node (lf 119307280490633) (lf 68723570860061) (lf 6376087583) (lf 117658213859356)) (node (lf 2214846493) (lf 1630279) (lf 110016824868412175078228012) (lf 983086)) (node (lf 11879653513) (lf 936862535504150670) (lf 66528440164409) (lf 14630559834))))) (node (node (node (node (node (lf 1204359) (lf 133055537627226) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 5436465229) (lf 4722911483303528562744)) (node (lf 97316511015053) (lf 4094107701) (lf 118761685926038) (lf 3318163)) (node (lf 7969822190145161576596) (lf 68723570745373) (lf 6241853473) (lf 10469851164)) (node (lf 4362346527) (lf 118210990497927) (lf 1080994217999302828) (lf 117660227125306))) (node (node (node (lf 11208417415) (lf 15436021862) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 132505178546321) (lf 576529479028670524)) (node (lf 12013707411) (lf 12416606359) (lf 119311374647496) (lf 85771570872336)) (node (lf 102814874558603) (lf 9298023808194401697964) (lf 893029) (lf 15369224222)) (node (lf 106113677893785) (lf 15638012103) (lf 4722875450107926216752) (lf 15369502784))) (node (node (lf 13624270987) (lf 35737416622097) (lf 8043744303020015894674) (lf 8658067569)) (node (lf 954862087250813074) (lf 11511308765289616048152) (lf 6241869901) (lf 138548129792016)) (node (lf 103914654638235) (lf 106115557171361) (lf 127558852821158) (lf 14362001443)) (node (lf 10773348927599370633250) (lf 927853687049044106) (lf 16443662563) (lf 1597546))) (node (node (lf 25840603766799) (lf 1080969475564863632) (lf 16443482325) (lf 3211559)) (node (lf 14429642899) (lf 102816351084699) (lf 1135028616763703500) (lf 133051108442136)) (node (lf 88521357582479) (lf 11953940565911115726914) (lf 1080992018976014504) (lf 548910)) (node (lf 1035920284480454790) (lf 15906611405) (lf 8121147507) (lf 13825409102)))) (node (node (node (node (lf 1335435) (lf 15436914790) (lf 1335435) (lf 1335435)) (lf 102266125508770) (lf 7583965261) (lf 2072819)) (node (lf 114910844559501) (lf 12416622771) (lf 5973401685) (lf 3342697)) (node (lf 1269787) (lf 106115557187741) (lf 576512435524665376) (lf 138548935098396)) (node (lf 4362346525) (lf 127008023044231) (lf 7584211023) (lf 126456320278586))) (node (node (node (lf 22541666230281) (lf 983146) (lf 22541666230281) (lf 22541666230281)) (lf 8707709976289488486540) (lf 1728595) (lf 1056887)) (node (lf 14161207443) (lf 12349489318) (lf 423388948615282714) (lf 102264245534736)) (node (lf 120407194820755) (lf 4362592287) (lf 1941733) (lf 133051511095326)) (node (lf 864779649745649816) (lf 14027399305) (lf 132507057856689) (lf 133053792796736))) (node (node (lf 7453250302387237781643) (lf 62126769446953) (lf 1744981) (lf 1056889)) (node (lf 47830836387863) (lf 12953526425) (lf 8389369941) (lf 10200924184)) (node (lf 121506840682637) (lf 106115490054304) (lf 1908841) (lf 1335397)) (node (lf 1417385) (lf 6241755211) (lf 16309313715) (lf 16241942642))) (node (node (lf 87420906365067) (lf 12550840499) (lf 1761367) (lf 3277117)) (node (lf 14429642887) (lf 846779546229620890) (lf 1135028616360984732) (lf 10940022812)) (node (lf 87971601793174) (lf 1679561) (lf 495454789460115498) (lf 14630469678)) (node (lf 3825606697) (lf 4058707078566841499662) (lf 7986896983) (lf 15369683030)))) (node (node (node (node (lf 873787397950750854) (lf 16241279077) (lf 873787397950750854) (lf 873787397950750854)) (lf 7315234859) (lf 7583965201) (lf 1990843)) (node (lf 7674638247921714299016) (lf 12685090997) (lf 66526426882073) (lf 3277173)) (node (lf 50029859659795) (lf 139100906021021) (lf 1859683) (lf 102265185058846)) (node (lf 4362346513) (lf 1646665) (lf 7449960495) (lf 12483231802))) (node (node (node (lf 900812294115631238) (lf 138554572243056) (lf 900812294115631238) (lf 900812294115631238)) (lf 4058562945784431853582) (lf 120410953392339) (lf 974959)) (node (lf 7748434236364146507923) (lf 11946737814) (lf 121510733373595) (lf 117657408552976)) (node (lf 120409073868947) (lf 11732417495893935505438) (lf 4353927054535982596166) (lf 1335342)) (node (lf 319523) (lf 1663051) (lf 132506990543024) (lf 14362001475))) (node (node (lf 95118293049483) (lf 132503030833297) (lf 5973385237) (lf 1056833)) (node (lf 87421443301511) (lf 864792845361676440) (lf 8389369885) (lf 113259898847256)) (node (lf 8117414157133615939732) (lf 581699) (lf 66527500754985) (lf 16107462768)) (node (lf 1876141) (lf 7315628109) (lf 2007157) (lf 16913031292))) (node (node (lf 113810124972175) (lf 12550824083) (lf 4353854988144777773078) (lf 3227973)) (node (lf 3246879176145877778440) (lf 35738222026781) (lf 778271) (lf 10469531676)) (node (lf 1318945) (lf 1876173) (lf 68727060930637) (lf 868398)) (node (lf 11342766217) (lf 114912858267791) (lf 66528440393785) (lf 133055269191766)))) (node (node (node (node (lf 13355786375) (lf 16913309820) (lf 13355786375) (lf 13355786375)) (lf 4094009357) (lf 132505178595529) (lf 68727329366109)) (node (lf 5570256915) (lf 16443220149) (lf 5973286937) (lf 3342711)) (node (lf 102815008792731) (lf 139101174472877) (lf 1089996469384528034) (lf 113260301500446)) (node (lf 88521357598865) (lf 7047094345) (lf 1974385) (lf 113262583201856))) (node (node (lf 10403029131) (lf 35737416622125) (lf 133605361377491) (lf 909375)) (node (lf 99516339626131) (lf 66524816023593) (lf 14698504347) (lf 9664544784)) (node (lf 8043618171440365453450) (lf 4722659250934311747616) (lf 128108608643271) (lf 1597475)) (node (lf 1368227) (lf 120410416455883) (lf 63228563054643) (lf 1597541))) (node (node (lf 918820095555379338) (lf 132504104607889) (lf 14295916693) (lf 3260709)) (node (lf 118207768879239) (lf 279256166205571098) (lf 121510733389981) (lf 15369175064)) (node (lf 1302559) (lf 1630403) (lf 108807751488355205353373736) (lf 1335416)) (node (lf 10847144904496058220550) (lf 13758980237) (lf 112434676557187076642734132) (lf 126457662455886))) (node (node (lf 927820697673220230) (lf 1482805) (lf 119311441748119) (lf 3162443)) (node (lf 119309428007061) (lf 68723839311925) (lf 6376054863) (lf 119857237147676)) (node (lf 35736342749209) (lf 56630687948871) (lf 139104396091597) (lf 16912449582)) (node (lf 15637815465) (lf 114363102478478) (lf 66528306077785) (lf 15369715802))))) (node (node (node (node (node (lf 1335431) (lf 14630715482) (lf 1335431) (lf 1335431)) (lf 32438747504683) (lf 5436465225) (lf 4722911483303528431672)) (node (lf 97316511015049) (lf 3825639445) (lf 118761685827734) (lf 3162467)) (node (lf 7969822186296669536392) (lf 95509714816837451367415836) (lf 8657805393) (lf 131951865233436)) (node (lf 2214830105) (lf 127008023109831) (lf 1135037413527748780) (lf 119859250413626))) (node (node (node (lf 13355901063) (lf 138553901154406) (lf 13355901063) (lf 13355901063)) (lf 12684992653) (lf 1080978823360118984) (lf 16980484317)) (node (lf 14161191059) (lf 12416508055) (lf 119311240331416) (lf 86871082516496)) (node (lf 120407060603019) (lf 9298010295745849426076) (lf 958565) (lf 126454441230366)) (node (lf 106113677893777) (lf 13490512009) (lf 4722875450107926020144) (lf 126456722931776))) (node (node (lf 11476885643) (lf 62126769446959) (lf 8929188018558074372242) (lf 1056893)) (node (lf 954862087519248530) (lf 12953526453) (lf 8389369947) (lf 85772107743256)) (node (lf 103914386186389) (lf 106115288670369) (lf 1044962122311188646) (lf 14362632278)) (node (lf 1384611) (lf 981896882577490058) (lf 16443662515) (lf 16107044931))) (node (node (lf 43432789811215) (lf 1080969475564830864) (lf 14832803989) (lf 3162419)) (node (lf 10671546503) (lf 12550824107) (lf 995415378645057692) (lf 10201530392)) (node (lf 87421577519247) (lf 1646787) (lf 495455339820105802) (lf 1597486)) (node (lf 3288670247) (lf 8707854109071898132620) (lf 8121147495) (lf 138552290541646)))) (node (node (node (node (lf 1597579) (lf 868453) (lf 1597579) (lf 1597579)) (lf 94569476931722) (lf 5436448785) (lf 2072795)) (node (lf 114910844690577) (lf 12685058227) (lf 5973401673) (lf 3244397)) (node (lf 32437673631771) (lf 139101174472891) (lf 576512435524599840) (lf 10603487262)) (node (lf 35736342700049) (lf 7896134315035445444742) (lf 7584210991) (lf 12483117114))) (node (node (node (lf 84122371432583) (lf 16912449642) (lf 84122371432583) (lf 84122371432583)) (lf 61026184060971) (lf 63228026216531) (lf 1056879)) (node (lf 12013756563) (lf 12349489302) (lf 423388948615217178) (lf 105562780467216)) (node (lf 102815008776331) (lf 4228341807) (lf 2007269) (lf 10604183582)) (node (lf 864779649745617040) (lf 15638143177) (lf 132506789224625) (lf 12885884992))) (node (node (lf 86321394720907) (lf 62126769446929) (lf 6241820755) (lf 8658034753)) (node (lf 87421443301523) (lf 12416524441) (lf 6241820701) (lf 102264782405656)) (node (lf 121508719730837) (lf 106115489988768) (lf 66528037642343) (lf 1876131)) (node (lf 1482921) (lf 7315497035) (lf 16309182643) (lf 983107))) (node (node (lf 113809185431691) (lf 12148170899) (lf 65426915254355) (lf 3162431)) (node (lf 7895918115861830975622) (lf 1548349) (lf 778331) (lf 10469359644)) (node (lf 87971601793166) (lf 1745097) (lf 1941613) (lf 827438)) (node (lf 7046897705) (lf 4058707078566841466894) (lf 7986798679) (lf 126458199326806)))) (node (node (node (node (lf 2617368583) (lf 16242221170) (lf 2617368583) (lf 2617368583)) (lf 4094042157) (lf 101553901283135817486237712) (lf 1794235)) (node (lf 7674638256168252850316) (lf 12416622741) (lf 8120901717) (lf 3252619)) (node (lf 50031738740763) (lf 106115557138589) (lf 63229100089443) (lf 105563719991326)) (node (lf 88521357631641) (lf 5436416071) (lf 7449927759) (lf 138550948364346))) (node (node (node (lf 900812294652502150) (lf 16241328242) (lf 900812294652502150) (lf 900812294652502150)) (lf 4058562945784431820814) (lf 133605092925651) (lf 974943)) (node (lf 1220629) (lf 1515577) (lf 14698569931) (lf 119856431841296)) (node (lf 120409073868939) (lf 1581121) (lf 4353927054535982596134) (lf 12483584058)) (node (lf 352291) (lf 58829979623499) (lf 132506722107568) (lf 14362894422))) (node (node (lf 112711552835723) (lf 106114751733905) (lf 14564368595) (lf 3350935)) (node (lf 10671562903) (lf 1531963) (lf 139103053766869) (lf 117657945423896)) (node (lf 8117414157133615939724) (lf 614467) (lf 66528037642281) (lf 16241279011)) (node (lf 1876149) (lf 14027432139) (lf 68727597867123) (lf 117661569302606))) (node (node (lf 113810124955787) (lf 16308986035) (lf 4353854988144777674774) (lf 3260741)) (node (lf 84122774184073) (lf 68723839311931) (lf 6376087639) (lf 13087506460)) (node (lf 18144022470673) (lf 1876181) (lf 68727060930605) (lf 16107044910)) (node (lf 15637749927) (lf 113813078204559) (lf 66528440295513) (lf 14362280022)))) (node (node (node (node (lf 10134610055) (lf 15435907174) (lf 10134610055) (lf 10134610055)) (lf 7315365933) (lf 114912858284177) (lf 576529479565672540)) (node (lf 5570453523) (lf 16443154581) (lf 8120901657) (lf 3187075)) (node (lf 120407194837147) (lf 139101174472861) (lf 1876069) (lf 117658348077086)) (node (lf 106113677910169) (lf 7047159881) (lf 62129856716849) (lf 117660629778496))) (node (node (lf 13624254603) (lf 62125695688749) (lf 120410953375891) (lf 778303)) (node (lf 99516339658901) (lf 66524816023577) (lf 990912328639266970) (lf 131951059927056)) (node (lf 8043618172539877081226) (lf 4722659250934311682080) (lf 128108608413863) (lf 1335363)) (node (lf 1400995) (lf 113813212455051) (lf 531488535422451794) (lf 1876163))) (node (node (lf 918828891648401546) (lf 864788446778294416) (lf 14832836821) (lf 3309861)) (node (lf 14429659287) (lf 279255615845777434) (lf 139103053766813) (lf 126454038577176)) (node (lf 34636696870935) (lf 1663171) (lf 132506789404873) (lf 16912769148)) (node (lf 11342766215) (lf 14832771277) (lf 1135041812513980596) (lf 13825294414))) (node (node (lf 927828394254614662) (lf 3825639475) (lf 119311441649815) (lf 3244369)) (node (lf 119309428072601) (lf 68723839311917) (lf 6376054815) (lf 10469810204)) (node (lf 2214846489) (lf 118211393167559) (lf 139104396091565) (lf 105565599039546)) (node (lf 12416524425) (lf 114363102445710) (lf 66528305946681) (lf 126458467762266))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20f6124824f0ec5 0x20f435582470d5d 0xd541ad8534907b 0x6d40dd8536907f) (w 0x21061d483788a6f 0x210e20083a107f9 0x2116410858f0ee5 0x21142c585990eed)) (q (w 0x211e0328234908b 0x1b7a424c2450681 0x127c371484b893e 0x10c03d484d9066) (w 0x212e4258824909f 0xde2428c3a9094d 0x179c30148538946 0xafc1a048558a9e))) (q (q (w 0x216627a851090af 0x105435d485b830a 0x162c320485d9042 0x21860fb856490bf) (w 0x2102431c01f07fd 0x219e1ff886587ae 0xe241bc83bf0029 0x107c1bc486986fe)) (q (w 0xefc1bc486b8836 0x21be1bd847090db 0x15ec33a86970d1d 0x100c288457b86ca) (w 0x21c612383408d1f 0x21ce40184c90e0d 0x21d619e82f50df9 0x180a43bc4910c0d)))) (q (q (q (w 0x64428848798a9a 0xcbc3b1487b882a 0x21fe06e848690fb 0x22062f385e90fdd) (w 0x220e27784f10fd1 0x220441285ef0fed 0x1dec2f4876a9103 0x219e4338400910b)) (q (w 0x221e27784f50e41 0x1d82444c2090469 0x1bea445c32b0652 0x1fa436b84c9032e) (w 0x14442878491093e 0x18042d4488d82ea 0x22461a08511111f 0x9ac32c869f0ccd))) (q (q (w 0x3ac0b9426b838a 0xe9429f85628ccf 0x10641df83f89127 0x225e17b833a912b) (w 0x16ca44cc2990bc5 0x169244dc5b707c2 0x121a121c2430aae 0x7922abc3a10752)) (q (w 0x14e244ec0290706 0x14e62f385910a9e 0xde244fc54f0c11 0x22861d083910832) (w 0x762451c32d067d 0x3640b648a585a2 0x5b2453c7130ed6 0x1d1c00a48a981ae))))) (q (q (q (q (w 0xca419f48ab8f6e 0x22be12c8350915b 0x52458c4f50a1d 0x52459c123024e) (w 0x523a5c7bb0e96 0x5245ac75f0faa 0x5245bc79b0e76 0xc9a39bc7810e6e)) (q (w 0x195c33d48b98442 0xfe245dc66106ca 0xb4c45248bd870e 0x214e2508852914b) (w 0x22fe3a580770fb1 0x1d1c3eb80770029 0x230627984f10f6e 0x1daa461c4f10f3d))) (q (q (w 0x2c09c48c589e2 0x13fc3cf41398276 0x1d3c00a413b8e2e 0x52463c3790e9f) (w 0x1ff2464c12d0262 0x13bc40448cb89de 0x1fe42f4883a919b 0xb3406b8100919f)) (q (w 0x136e26d837891a3 0x71433486a10cb5 0x234e03b816e8cd3 0x1d1e3f6874703b1) (w 0x76246ac67106c9 0x1e523afc81d0ebe 0x23663c288d78bd2 0x236e38f85e90e5d)))) (q (q (q (w 0x23762c785990ab1 0x195e0e286570cc1 0xa1e1b282870cf6 0x4ac330c0cf02d9) (w 0x23460cf88d091bf 0x1e12470c4ef0e95 0x10fc24248e389e2 0x239e03b88b691cb)) (q (w 0xad2474c0770ed1 0x1d2a475c1bd0382 0x23b6099812f0256 0x1222473c8e70f39) (w 0x1eb2477c35d06c2 0x1eb2478c7af0bca 0x5b2479c79f0bda 0xe1c1ff48f5825a))) (q (q (w 0x23e621784ac91ef 0x1eba47dc64d0e5d 0xd3a47ec6550c9a 0x240618e88ff84a6) (w 0xa6c233814f018d 0x240e022807a829f 0x1dca482c3ff07f2 0x241e3bb87750a72)) (q (w 0x1dea050c0a1029d 0xcc43b0414f920e 0xcbc38a43318e26 0x1fb2198c3310666) (w 0x1c4a3f6c81b0bd2 0x1ca2483c7690a02 0x1c32484c71d0b26 0x1c0a485c2f705ea)))))) (q (q (q (q (q (w 0x1df2486c78d05ea 0x1e72487c6ef0602 0xcac38949118b36 0xccc3b149138e2e) (w 0x152a489c913065a 0xd0248ac35d06c6 0x19a41624917865a 0x1d9c00a42c59032)) (q (w 0x23ac00a46698e6a 0x1d0c00a48eb91de 0x13d438f47438f66 0x13d4393491989e2) (w 0x1cb428b87289237 0x31a48fc4f5123b 0x13d439249218522 0x249627a87109247))) (q (q (w 0x16da493c333046d 0x16042d849299142 0x1212450c3791142 0x24b6250892b8872) (w 0x158a0f2c1bd03c9 0x24be2da85b30756 0x171e14985c704f5 0x24c62f785eb0fe9)) (q (w 0x24ce328864d1065 0x34449ac275055d 0xea41d785b6926f 0x20a42ca87769273) (w 0x163c2c487749277 0x12443bd493b9276 0xdcc215493d8ed6 0x175c303493f86de)))) (q (q (q (w 0x250e1c583fe9283 0x251617d820905b9 0x15a24a3c4950c0d 0x65c0b649498ae2) (w 0x181a4a6c0d91297 0x15c430f494f893e 0x254e08c816c92a3 0xc9a1d9c2010765)) (q (w 0x8ec11a4955852a 0x105412485a692af 0x3a4071801492b3 0x2576296858692b7) (w 0x8e24afc2fb0c49 0x18fc31d89618412 0x1c5403a86ac92c7 0x175c39749658f06))) (q (q (w 0x25a611d823692cf 0xd24b5c2ef0c45 0x259c398496d8762 0x18ec122823492cf) (w 0xbec311496f8c7e 0xbbc312497189aa 0x25d62eb862292e7 0xffa4bbc5710c49)) (q (w 0x18fc16e4979804e 0x25f6193834a92f7 0x8243bd497f84b2 0x13cc3f349818f2a) (w 0x13bc27987d89307 0x261e20e8378930b 0x5c24b8c63112e1 0x13c43eb498980f2))))) (q (q (q (q (w 0x105412485a89317 0x1c724c6c63b0c62 0x136a4c7c4f309ea 0x13cc4c544d789ae) (w 0x5427a871a89b7 0x11842f04925924a 0x264627a87129317 0x1d0a4c9c4f50e51)) (q (w 0xb2c1a5499589e6 0x266617782dc932f 0x8d2289c4150a25 0x1e0a4cdc63f0c76) (w 0x13bc45f499d89e6 0x22fe4c283e900f2 0x16c24cfc4ef0f0d 0x13bc3ff49a18ade))) (q (q (w 0x269627788009347 0x19c4340c69f0d01 0x19c434f867c934f 0x1f9a1ddc3650776) (w 0x1e4334467d8bae 0x26ae2a686089353 0x1afa4d6c12d0e6d 0x91c4d7c777048a)) (q (w 0x26be41e89ae9363 0x3224d9c2fb12ed 0x26d605a829708c6 0x22dc27d83c30f41) (w 0x26de07580e50e2e 0x5cc21f83f70911 0xf0c4db88c9002a 0x13d43d0879d0e2e)))) (q (q (q (w 0x1cec3cd84ef09e6 0x26e61bf8486936f 0xffa4dbc9b71185 0x122422b88650042) (w 0x944618029090e 0x26ee3d2879b136e 0x1c5c3d084b902e5 0x1e724dec50109f2)) (q (w 0xa424489bd1376 0x230c4db8021004a 0x26de01480210802 0x1c5c3d084bb02e5) (w 0x26dc3ce850109f2 0x8401280290912 0x15c42d349b79186 0x26f630b877e9377))) (q (q (w 0x185c3d489610efd 0x23240b980630ec6 0x1cec3cd863f0c76 0x230c07589b703b6) (w 0x7940f982ae936f 0x27061c38400937f 0x26dc4e1c4ef0f41 0x26dc27a8716936f)) (q (w 0x271617d86f2936f 0x271e01280290911 0x12144e4c45f06f1 0xfea4e5c3df0aae) (w 0x1e724e6c0210052 0xdfc1fc49cf89e6 0x1e7403c88e693a3 0x274e096817291cf))))))) (q (q (q (q (q (q (w 0x158a4eac4b70905 0x275e2d885b503fa 0x1243cd84bd078d 0x4f405782b493b3) (w 0x276e02489b7077a 0x27644ed84bd0791 0xaca4ecc0490f36 0xe2424449db856e)) (q (w 0x47c459813b13bb 0x22ce39d879b0972 0x22cc38b85010f39 0x1c5a459c9c3023e) (w 0x1e741e485010266 0x22da4efc0490f36 0x4cc09a813b13ba 0xffa09dc0490972))) (q (q (w 0x1e7c38b812b10d2 0x13dc27d837307ae 0x277c09d87a1078e 0x1e943cd88b313b2) (w 0x1c5a09dc0490e76 0x4ee09d84f502e6 0x239a434c2690569 0x13d43d08717087e)) (q (w 0x230c24488b389de 0x4ee09d83e907ee 0x273a4ecc1cd05a9 0x239c200413b8276) (w 0x13d421f879d0e2e 0x4ec461848909e6 0x9a416f49c39386 0x18162eb8604939f)))) (q (q (q (w 0x99613381cd04c9 0x13740d880ff0565 0xdfc4db845f06f2 0x22cc0b6848500ea) (w 0xe2446487a502e6 0x1e6c39d84f50e2e 0x13cc3ce84ef0f42 0x22cc25f88c31386)) (q (w 0x1c5c1c488c902e6 0x13cc27a87a10f3a 0x4ec4e188c309de 0x1c5a09dc73b0f36) (w 0x4ee09d84f501d6 0x159a133c54f0b49 0x4ec461473b8a2a 0x22ce0f981e48277))) (q (q (w 0x2bc461c9bf0569 0x26de070816d1193 0x1b2e36986cb0029 0x1b4e1a88295069d) (w 0x5ba0e3c1c70029 0x9dc15a49c380da 0x2786124823693bf 0xd3245dc8bb0389)) (q (w 0x146a4f1c3510442 0x13cc3ef451b8a52 0x279e279876893cb 0x27a632386550f61) (w 0x13a6274837309d5 0x1002275c4150a21 0x1dc0b849eb8092 0x21fe429887e93db))))) (q (q (q (q (w 0xaba4f7c2f51159 0x179432049f184de 0x27d6323864093e7 0xb0407a49f789de) (w 0xe842a4402d805a 0x193c19e40f58756 0x161e1f2858693f3 0x11aa4fdc6530c81)) (q (w 0x16ca235c48108fe 0x10241f649fd84b2 0x15c42b349ff8b1a 0xe9c01b4a018b12) (w 0x7fe0ff801d803a 0x12ba501c1a50699 0x4442574a05822e 0x8942c34a078772))) (q (q (w 0x15b2504c5b70b62 0x16041bc4a0b8772 0x283e49c85b3141b 0x1822508c40b0a21) (w 0x1222509c54f093e 0x131c2574a15870e 0xffc0108904942f 0x12402083fc9433)) (q (w 0x28762cd86409437 0xffa50fc5e70c81 0x10442d14a2180ea 0x47c0b745518aa2) (w 0x1b40ce81689447 0x2896065847682d3 0x19c513c40b07d9 0x28a6264850c80cf)))) (q (q (q (w 0x1bba515c76d0dde 0x5fc0c387130236 0x7842b08544945b 0x28c62038510945f) (w 0x1432519c49f0a19 0x153429a4a35898e 0x28e60f881e4946f 0x1b3251dc31f0699)) (q (w 0x13542864a3d82fe 0x77c16782b2947f 0x29061868a0283bf 0x5ca33dc67b06c9) (w 0x100c2874a4380ee 0x22964528350948b 0x291e17d811305b5 0x1212524c4030b45))) (q (q (w 0xfe2525c483004e 0x142a526c3fd0046 0x7c2004a4f8806 0x1002528c9dd0712) (w 0x1d43894027804e 0x29341c94a538d56 0x10242d3439387f2 0x295e245850a94ab)) (q (w 0x143252cc5ef0c81 0x940f24a5b8916 0x11da52ec2ad055e 0x13bc2554a5f819a) (w 0x1a1c34f867094c3 0xed4255467186ca 0x298e0fc82b28d0f 0x1aac366825d1149)))))) (q (q (q (q (q (w 0x6140c1817f0ec6 0x22963b8873502ea 0xab2532c9130c81 0x24f42864a678596) (w 0x29ae204850a94d3 0xd92536c0ad055d 0xa41c746758cea 0x152a537c5430a8a)) (q (w 0x21842a54a718716 0x45c16e48618a86 0x29d62638a6094e7 0x143a53bc10d0959) (w 0x28f43894a79898e 0x544ad80d3147b 0xb7a53dc7670e6a 0x18343be4a7d822e))) (q (q (w 0x2a06422864094ff 0x120c24480df094d 0x19e633c83649507 0x153c2f3864b0c05) (w 0x14ec0f5855c950b 0x654529455d8a6a 0x1c400a4a53830a 0x46c4ad81710232)) (q (w 0x229c38986ef0d56 0x5d40c2818d032a 0x1cd623687670e6a 0xd924adca370b61) (w 0x97435549a7934e 0x2a1e0c281830ec6 0x12ba544ca450b69 0x15d42d14a8b8226)))) (q (q (q (w 0x2a3e2f38a80951b 0x244a548c1850a19 0x4cc4454a9381d6 0xe1c2414a959226) (w 0x2a661bd83ee952f 0x146a052c0a51241 0x70413d451b8386 0x11161b0844484f7)) (q (w 0x14722f0c52f0bc1 0xd741c7451d8386 0x11261b08448871f 0x83a106c1bf0419) (w 0xd84223420f837e 0x112e1b0844a888f 0xe42449c52b1125 0x14bc2ef439186ba))) (q (q (w 0x226629788988bbf 0x8422f1c52f0bc5 0xd7c1e34211837e 0x16162968584878f) (w 0xf221e2c35f0789 0xd7c43243c986be 0x1596295856490cb 0x158a2c1c52d0b05)) (q (w 0x7042e345638a56 0x248619b89ae8b8f 0x26a245fc8bf110d 0x14bc4c549a980ee) (w 0x26be19b8a929317 0x2272549c3371529 0x148c2ac489d837a 0x216e32a885a8ab3))))) (q (q (q (q (w 0x17722adc5230ab5 0x14942bc45dd8a4e 0x10c61ac84308af3 0x772219c3590865) (w 0x6ec28c41dd836a 0x146646089188377 0x24b2460c52311b9 0x36c0ef48dd81a6)) (q (w 0x77e2778a1681b7 0x90a43dc65110f5 0xca444b42438c96 0x24b632884ea912f) (w 0xb12135c1b904d5 0x23bc4e542c58eb6 0x2236441888c9397 0x143250bc4f108ed))) (q (q (w 0x13cc2884a958caa 0x2a762778a349537 0x12b254fc58b0b45 0xd744944aa189de) (w 0x284e3268a129253 0x2282327c64f1121 0x1944289489183aa 0x196632c81c48a27)) (q (w 0x71232dc65b0389 0x197c0e2465d8cba 0xcd63378334838b 0xd9232fc67306c9) (w 0x1a642f843658cee 0x19ce34d85f08cdf 0x198a2f8c69d0be1 0x1a7c19a46638d3e)))) (q (q (q (w 0x196e350865a866b 0x19d232fc6a10cbd 0x1a4c32e46758d2e 0xd9634983648cbb) (w 0x5233bc6850cf1 0x72c00a41bd837a 0x70e0e180148397 0x520d9c1b30029)) (q (w 0x70400a41bf837e 0x7260e480148383 0x5233cc73f0029 0x1c4400a46858e9a) (w 0x1a5e3a880148d27 0x5234cc7590029 0x1bb400a469b8eaa 0x1a7e3ae80148d3b))) (q (q (w 0x52350c7530029 0x1c0ec40158d52 0x3600681d8800f 0x762008c01103b1) (w 0xd6c0dd41d98e82 0x1efc3a741bb8a42 0x146e1b1851a86b7 0x224a28ec5290a39)) (q (w 0xd8c0e146a983ee 0x6ce39e81b28387 0x1a121a9c3530cf1 0x1efc0ec46798f7a) (w 0x1a1638d869283b3 0x1a62349c7c10d2d 0x1f2434d46978f9a 0x1a6e37b869c8d33)))))))) (q (q (q (q (q (q (q (w 0x1a8234ec7d10d3d 0x1ac400a469f8f8a 0x90e2c78242802b 0x2512350c649112d) (w 0x13cc4ff46b1865e 0x13ee27d8a048ddb 0x2a7237bc64d1119 0x13dc47c47118c8e)) (q (w 0x1cfe2f38a128e7b 0x16da3a0c35d1121 0x257411281cd0ac6 0x3400381c08e9b) (w 0x1d462c886408e9f 0x1d562f387538eea 0x22ea3acc3b90955 0x155445d475d8736))) (q (q (w 0x22cc15a45538aa6 0x1405688c28aab 0x1f2617b88ac8f7b 0x19a2446c3b90961) (w 0x164c3204891877e 0x225e49d86409127 0xfe4450c045078d 0x8944ae48f987fe)) (q (w 0xcf24a2c5b10b6e 0x28043bb49ff857e 0xbfc32b4a058eea 0x224e44987749427) (w 0x54a551c8850c81 0x2a9608d816f0076 0x1da2553c31b069d 0x2aa61da83b9117a)))) (q (q (q (w 0x19a2555c10d02ad 0x34556c011000e 0xb4c1688253155f 0x2ac63b8834d069e) (w 0xaba559c0050279 0x2ade13c8ab581c2 0xd3a55cc38d0911 0x1b3255dc23b05de)) (q (w 0x16ec2564abd859a 0x44c17d8623148e 0x39c07086688b77 0x2afe4d4816e948f) (w 0x1a42560c58d0c81 0x19a22bcc5790cee 0x1c40b84691808a 0x2b162eb8a849587))) (q (q (w 0x19a2563c2b70681 0x39c0b84ac9949a 0x164c1dc83ea9597 0x2ab618b8aac87d7) (w 0xd441a682570442 0x9645564acd8ee2 0x1dc41a8834d04a6 0x2b3e2eb877c955b)) (q (w 0x15d62bb85751175 0xd441a6822104c5 0x94c185834e95a3 0x2b562f6864095a7) (w 0x132c2dd4ad78ed6 0x1ef605987bc8b77 0xc3456cc2cd1405 0x574489833115b7))))) (q (q (q (q (w 0x2b7e011848895bb 0x1dec570c5e51125 0x2abe3b88aae95c7 0x2aba572c18d1529) (w 0x269c2194ae78442 0x2ba60f78558934f 0xde2575c0d90909 0x12aa271c4e109c6)) (q (w 0x2b843bc4aed885a 0x2b863bd877d0c1a 0x1b32577c5d70c3d 0x10b42414af18e6a) (w 0x2b42244af386f6 0x1d8a57ac4870906 0x150a39ac7351562 0xd3a57bc3830abe))) (q (q (w 0x1bbc18f8af984ba 0x6440c387630d56 0x2bc257dc1750326 0xb445574af18326) (w 0x10ce04e843295fb 0x2bfe2da83ab0b65 0x1a0c0ef84330955 0x1dbc30f857306ca)) (q (w 0x1dd457083b90eca 0x124424d88930be6 0x10ce3bd8ae3092e 0x9742db457394d6) (w 0x187c2be877c8d07 0x1d9c226845106f2 0x2744d3856f0ee2 0x1d943b784af0956)))) (q (q (q (w 0x27439d8af6813b 0x15bc2858407080a 0xee42f486350866 0x1dec2f387730eea) (w 0x15cc3bb8893110a 0x2bc43b1409d95c6 0x1aac28685b504ba 0x27428584030816)) (q (w 0x15cc3bb8893110a 0x131c53f409d8866 0x27604e8ae30ef2 0x1442219c0df090d) (w 0x2ba4303445182ea 0x15ce32f86890c06 0x17042df809f0861 0x1cee18b800c8863))) (q (q (w 0x29ec07480dd1479 0x29ee0768ab8947b 0x224c2f286130ef1 0x27604e876d0ef6) (w 0xcf2346c6570d19 0x5d439a4893830a 0x25462eb89508e6b 0x41a101c0310405)) (q (w 0xe942a24ae1814a 0x10242884ae38a96 0x2bc615b833c95d3 0x19a2580c38d090d) (w 0xaba581c0dd01a6 0xebc4a24b05815e 0x2c262ff8622960f 0xd3408480a10215)))))) (q (q (q (q (q (w 0xdbc1c18af48143 0xdb42af89448217 0x2c3613b82ac9617 0x1902587c3b907d9) (w 0x13542874b118bd2 0x2c5608f86ee9627 0x2c5e26e84d906f1 0x2c0258cc25d06a1)) (q (w 0x17ac3204b1b81d2 0x2c7e204850e963b 0x1b3403681910d55 0x5b4453816f147a) (w 0x229e0ba876b0e26 0xad4159828d04f5 0x2c8e07381e31643 0x1db2592c48b0a21))) (q (q (w 0x18c54c4b278c1e 0x219254cc173090e 0x3b4580486588ae 0x117c1ef88409603) (w 0x2ca613a82b49083 0x2aba595c0310211 0x16da596c3210646 0x100c2da4b2f8806)) (q (w 0x14342858a871663 0x2cd60c98a949667 0x6ea59bc11703bd 0x88c0ad41bb8ce2) (w 0x187c20189a08ce3 0xd2a4d0c4c70a16 0x6640b74b398616 0x2c544534b3b80ea)))) (q (q (q (w 0x2c560bf81870e26 0x5c259ec3870a85 0x1aac5168075147a 0x5fc0c88713114e) (w 0x1d40b748a782ea 0x1c4c37786ab023e 0x5d40bf81870322 0xe601c83ba945b)) (q (w 0x1b321ddc42f08e1 0x11b44534b3f8322 0x152a453c6cd0a1a 0x218c2434b418a3a) (w 0x1bc20048638712 0x2d161c384329687 0x2d1e039806f0cd1 0x16fc2e182830bb9))) (q (q (w 0x10540c5850e8507 0x218c34883fe8bbb 0x1dca348c387117a 0x214c4534b498ea2) (w 0x2d2e43783f8914f 0xe1c34880ad090d 0x100c52b4691952e 0x2d3651e848694af)) (q (w 0x2a0a4d0c8791341 0x1141e3837315da 0x22f41ff8aa9075e 0x2cf41c387750d22) (w 0x2743b487670a3a 0x1b32554ca4f0eda 0x122c24f848701be 0x2d460728a14969f))))) (q (q (q (q (w 0x841bc8669086a 0xffc1d783bd0786 0x1dc43b38691117a 0x2aa45278b53870e) (w 0xe1c59e854b169e 0x1da43b3851d0ef6 0x10bc3434aa9813a 0x10bc04e87691696)) (q (w 0x1a1e52785e50eda 0x2ac25aac5e5112d 0x294c366876312d6 0x175c2868175145a) (w 0xff45aa860f0efa 0x1dac343809d0ed2 0x175c43c496b8ef2 0x1794307877d128a))) (q (q (w 0x2ee05d80b496af 0x25ac1de8b5716a9 0x1dac343809d0ed2 0x2aa449e8a4f0ef2) (w 0x10b424446878ef6 0xed402284ab147a 0x2d324b5c3f907fe 0xfe41de83c310a6)) (q (w 0x2c5436687710ece 0x17945a44a3d88da 0x1a1c3bc87750ef6 0xc7418c8aae8d0f) (w 0x92c12686569553 0x9360678abe8497 0xd3255fc3b507f9 0xf644e44b15834e)))) (q (q (q (w 0x142c201896a969b 0x2743b483870a1a 0x2a8e49d8aa292d7 0x25ac3b985e7112d) (w 0x1a1c309876d1546 0x394242496b8ef6 0x2d143b94aa38882 0x17f42d14b458bce)) (q (w 0x1dd449d85710c3e 0x1da434884030eee 0x29fc49e848b013a 0x1b345a286408bfb) (w 0x1da4245893d093e 0x25ac2fe8845013a 0x1b322fec77b0d0e 0x25ae0c889a9019e))) (q (q (w 0x261a3a9c7530ee5 0x10744e849878832 0x2d16220848494ff 0x172c33480210a95) (w 0x22545818a150882 0x1dc43b3838710ce 0x25cc39a489586e6 0x22544eb856f0a1a)) (q (w 0x1dc41b68373094e 0x122c04e87690bfa 0x22841ff47358d0e 0x229a44ac387117a) (w 0x1da43b887670e6a 0x293c3be848b013a 0xdcc25247358916 0xdec51248a186da))))))) (q (q (q (q (q (q (w 0x1aa430482b70566 0x1da44a2854d11f2 0x5ba453c613013a 0x229a4b9c4010092) (w 0x122c2fe868714ae 0x1cd445088850ed6 0x10dc4c347358ef6 0x1dc43b38a970d22)) (q (w 0x28961bf88f8914f 0x1da445387550ee5 0xf6c3a64755813a 0xc5c05e81508e9b) (w 0x1c4c3778aaf1352 0x45c089856104a6 0x12bc2d885b5021a 0xed41ed83dd0ec6))) (q (q (w 0x5d41ff83f914a6 0x226414e834c817b 0x46437745e38bc6 0xff40c589a902da) (w 0x2a1c1ed86ab0e26 0x5d444d85b10d06 0x22942c08b32914f 0x1aac4b583fc94af)) (q (w 0x16c434188a707b6 0xd441478ae6914f 0x94c2da496b869a 0x25ac1468aaf0b02) (w 0x229c2b0853d0ba6 0x178e1b981750bc6 0xff40b880cf1121 0x1d8c0c98a530d9a)))) (q (q (q (w 0xe2c52b87130bc6 0x18543b0893d017a 0x178e0ba86130eda 0xd3a448c5d51341) (w 0x2abc12985b50452 0x5ba453c96b051a 0xff438983c71436 0x229c3b18a53030a)) (q (w 0x158429e88910ba6 0x5d42f1894511f2 0x221404e87690a1a 0x184c3b6877d127a) (w 0x1db405e88f88a7b 0x14f4216850d10de 0x1da430a86130ec2 0x24f4442876b013a))) (q (q (w 0x14f63a689d6817b 0x1dc43b380bd0726 0xaba05ec09d0ed2 0x293c05e439381ae) (w 0xe944a240bd927a 0x10741b6861311f2 0x1cd43aa80bd0bc7 0x2743b485fd0d0e)) (q (w 0x2f6343860d0ef6 0x1d8c377831f1561 0x1b340ba81950316 0x94457e45fd95f6) (w 0x15345248b528d0f 0x1cd61c38b3d0a96 0x28142b485510071 0x2743b2876f0a2e))))) (q (q (q (q (w 0x1dd43bb85711276 0x27439a87688073 0x15c401c877315ae 0x134426687771276) (w 0x2f4263876d0eea 0x1d362f2877a8e6b 0xef429a854d1289 0x14d61ff83fd06f6)) (q (w 0x1d5624483f7097d 0x16443b988791679 0x1dd43bd85d70c82 0x1d9c3be851d0e9a) (w 0x221604e87690ef2 0x10c2448c387169d 0x1a0444887730a2e 0x1dec2eb849b11aa))) (q (q (w 0x1dbc3b5874d110a 0x1da426884cd0eca 0x2f42638775013a 0x285a218c77d0ef2) (w 0x1dbc2b986030732 0x1dea1ccc59d0eca 0x21c01a468190f2 0x2abc16480bf020e)) (q (w 0x22841de858107fa 0x100c4a285b10b6e 0xe041c581e10a22 0x1b3434085430a8a) (w 0x1dcc1cc80cb019a 0x1dec2eb86410b22 0x135437784d1099a 0x1cd43ba809d0ed2)))) (q (q (q (w 0x2f4263876d0a3a 0x17b4236877d0ece 0x11b449e87790862 0x22443bd43818862) (w 0x180c1ce85728733 0x15ce2eb84318a22 0x26a4071843f0ea9 0x225a340c11f0cce)) (q (w 0x1dc55647358bda 0x14c42b9877a90f3 0x16742f687650ede 0x1c4c340876b0e6a) (w 0x130426a86ef0702 0x1de43b6809d0ed2 0x2f426384cd09a2 0x17b43ba8b490efa))) (q (q (w 0xe0438986810ed6 0x1da426084d50dde 0x131c3bc876d013a 0x5b22b9c77d017a) (w 0x124c3668197049a 0x1304340876b0ae6 0x1c4c08f809d0ed2 0x1bbc263876d0702)) (q (w 0x93605e877d09aa 0x9321c0c1e314e1 0x1df4263876d0c26 0x1d343bc424d817a) (w 0x1a0622b84488ae7 0x114334801f142a 0xe1c45e869107fe 0x121c0568a968d23)))))) (q (q (q (q (q (w 0x15cc44b4735870e 0x5640538a82910b 0x225434883dd06e6 0x2a5a053c387117a) (w 0xde4315845b08c2 0x2cb405384190b56 0x152c2a18af703ee 0x1dc43b388850a3a)) (q (w 0x1324377824d0982 0x1da41c380bd0eda 0x2852053c76b013a 0x1a42448c0b10152) (w 0x1dac05388910d1e 0x15cc3a9809d0ed2 0x1dd41cc8b48814f 0x1da43b58573014e))) (q (q (w 0xebc43040a7813a 0x175421843998a86 0x15842be8b2d0c56 0x1d943b7854311f2) (w 0x167429887670a3a 0x1bbc260886f0ef6 0x131426188970992 0x17b43b6842f017a)) (q (w 0x1da412680a70ef2 0x1dd45a4868f013a 0x24f43bc80a70bda 0x93430780a708da) (w 0x10c61ed83f8814f 0x1aaa2b9c40310b1 0x18340534691925a 0xe1c51e40a7849a)))) (q (q (q (w 0x17c59d8712849b 0x54c0aa8227114a 0xf0c1de83790182 0x5d43b88767097e) (w 0x2b223a9ca2d0d9a 0x1dc650d8123097a 0x1d4c21684b71695 0x2c2c126876b0ee2)) (q (w 0x135437785050982 0x1db405387790e9a 0x1da405e877d098e 0x26a2126c885013a) (w 0x5bc0b68753015a 0x1aac0c18713023e 0x22141268421083a 0x1bbc05381750982))) (q (q (w 0x1df4263876d09aa 0x93604e8769017a 0x2abc38982d310f1 0x2ac418b831b114a) (w 0x10760ba8a530ec6 0x1aac0c18a230e25 0x164420e85350842 0x1dcc2f580390a2e)) (q (w 0x13340ba8775049a 0x1b3426a86ef09a2 0x131c3b680a7145a 0x1de404e8769017a) (w 0x131c3b686130efa 0x11d201cc0bd0efa 0x1a1c366424d885e 0x5fc1a781f9083b))))) (q (q (q (q (w 0x1d8c389831f159a 0x4640b5450580ea 0x294c03785048d0f 0x7ec596450582ea) (w 0x13c0ab80970126 0x1834442474d9436 0xa7c0ad47538072 0x96c5968aaf0c56)) (q (w 0x15f41ee85b504aa 0x14141fe874d078e 0x1bbc3a9842102ea 0x130401c876d0992) (w 0x29c04e8769017a 0x29c3a985fd0d56 0xe601c860f0072 0x5b204ec8810c81))) (q (q (w 0x17b41dd40a781c2 0xeee24a877a817b 0x12ba24ac64d0ef5 0x10bc25545058992) (w 0xe624a80388bfb 0x2c4a24aca190a95 0x1aac377874d882a 0x185c19881a10336)) (q (w 0x1d4e0ba80390c66 0x1db23b8c23b0695 0xe43198753146a 0x66c186833090df) (w 0x221651f86ee90f3 0x114243cc17510f2 0x135431144518c66 0x1a460d386909143)))) (q (q (q (w 0x5d443748a582ea 0x5c2437c48b069a 0x2cfc49648a781ae 0xacc35588d581ae) (w 0xcc455781f104ae 0x88401c830d062e 0x1bbc26a862492d7 0xd443ba857112d6)) (q (w 0xbbc24580390c66 0xe4319886f10f2 0x25dc3ba486f8916 0x21be437877690f3) (w 0x21ec55782510d55 0xe456e86cd058e 0x3f40ad496b83f2 0x21ec28586cd0982))) (q (q (w 0x94411186ab082a 0x18cc4a049a1955e 0xb1c4d049418c72 0xd3c0fc848b0c66) (w 0x107435549a18072 0x1354286818b030e 0xd3c0fc89a10dde 0x107624580390c66)) (q (w 0xa5418d82cb155d 0x275e31989749343 0x268437784d510f1 0xe4319841d05de) (w 0x5d42458690883b 0x10740ba8885083a 0x21bc24580390c66 0x15d220ec77d0eee))))))))) (q (q (q (q (q (q (q (q (w 0x1b322bac5db0bb2 0x5fc55e4691914e 0x1d40c3869090df 0xc2418b83310dde) (w 0x1da43558257155e 0x14342858409082a 0xd341a882210c66 0x117425f46918072)) (q (w 0x19a45528045018a 0x5b405380d7003e 0xc5c1988a23023e 0x13543b686ef061a) (w 0x143a43cc4c1098e 0x5ec442c6ab082a 0xc3455786ef04ae 0x18cc38983310612))) (q (q (w 0xd3443c83510442 0x21c5684a058072 0x364084817103f6 0x1dec49e849f0d9a) (w 0xd3443c8691140a 0x21e3bb803906a2 0xe4348c6330a19 0x10740438a0582ea)) (q (w 0x124c3b54a178efa 0x1b340d48884945b 0x18cc50b877b093e 0x21c0ba87770072) (w 0x1db2442c77d083a 0x21c44284c70ea6 0x21e20e877d0eee 0x94420ec2c7155d)))) (q (q (q (w 0x7e428584150d56 0x1d4e01c8633069e 0x1d45578227012d 0x1aac366876905a6) (w 0x61c20184090e26 0x1434285886f0316 0xd0c14a89a10dde 0x1d4e01c86330ea6)) (q (w 0x55c111808504c5 0x25ac389811f1446 0x1db4377834f03f2 0x130426384d510f2) (w 0x1d4e3bb80390ea6 0x1d4c3bd849f1579 0x1df40438a050ea7 0x135445286ee90df))) (q (q (w 0x21c3a9877710de 0x127c3bd47538efa 0xb34366875310df 0x2b40de4087810e) (w 0xe242434753804a 0xf4c22a828690f3 0x50c0a081ed0432 0x50e26a8a948283)) (q (w 0x143a10cc2470c9d 0x12e420042878992 0x219a1e9c9dd0712 0x27741c4848708ae) (w 0x12e62c489ba88ab 0xcfa305c5590c15 0xbf419e464f848e 0xa2431148858576))))) (q (q (q (q (w 0x2b92144c2fd067a 0x9040e248a58992 0x184c47c496b847a 0x132455048f986e6) (w 0x281648588a09377 0x65450bc2450f91 0x2926309851c947b 0xf1a529c09f04d5)) (q (w 0x102c54d4a5787ae 0x2a1e169835094e3 0xb441a64a9584ae 0x9445534aa5862e) (w 0x2ab61978640954f 0x56a558c3170699 0x121a051c1570146 0x28d255ec1710046))) (q (q (w 0x17b41264ac98c8e 0x2b3608986b0849b 0x1caa56bc3b9095d 0xde42a68419131a) (w 0x155c2a486a71322 0x7c0108073086a 0x1004020892514a2 0x248c44888bd070e)) (q (w 0x1c6c443898f1232 0x62c375498d89ea 0x2184562891a94a3 0xfcc241848b0e5e) (w 0xde421a872b131e 0x183c39889191246 0x221c309851d0e5a 0x215448d4add8e36)))) (q (q (q (w 0x12fc3978967131a 0x248c318848b1082 0x1cba42ac71b110e 0x2a5c48d8a9f0a9e) (w 0x1cb42b88add10aa 0x183c30987311326 0x10841bc872b086a 0x18c4201841b083e)) (q (w 0x221c4c789191246 0x184c396441f8e36 0x48c17d86ea90ab 0x1c54104892512f6) (w 0x264c0868a4d1436 0x263c44384bf0c2e 0x1c544d9899292f7 0x1bac44386310c2e))) (q (q (w 0x26444bd84c1162e 0x221c491860f0e62 0x274420f872b0e36 0x25ee20f898f1232) (w 0x15bc4c6c2090ad1 0x263c03783fc9367 0x1cc1fd49d1883e 0x247c51b4a9f8712)) (q (w 0x18ec30984bf1412 0xdec45e891b0c6e 0x24644c783f90c1e 0x264a51bc923110e) (w 0x48c38a86eb0d62 0x1cc451b810d026a 0x10fc4bd860f1322 0x25ee48c841f110e)))))) (q (q (q (q (q (w 0x2a7c4bd89d11249 0x25ee20f898f1232 0x27461c4807307fd 0x14d631b863b0a69) (w 0xe1c48d8613123e 0x263c20f83ff0c1e 0x152a51bc8871232 0x1c5429e896303b6)) (q (w 0xde447c851d0c2e 0x264c58383bd0e36 0xef4241899100c6 0x10fc51b83f71246) (w 0x246420f89d1124a 0x263c443897b0786 0x249247cc8870c1e 0x258e48c80e501da))) (q (q (w 0x280251bc60f110d 0xe1c48d8613123e 0x263c44383b51232 0x23e43958a370e62) (w 0x215254fc97b1326 0x120c245872f158a 0x27444924855887e 0xf0c20f891910aa)) (q (w 0x1cac4bd898f110e 0x2a7c51b873111f2 0x1cd4524839890ab 0x246449189d1124a) (w 0x246a524c887131e 0x23e454f8a4910aa 0x263c20f897b0786 0x122220fc71b110e)))) (q (q (q (w 0x12fa42ac91912c6 0xfe420088410082 0x248c42a88f98786 0x120c38d8887131e) (w 0x259c4b848559232 0x1c5439686eb1237 0x12fc30b86130246 0xe244928731110e)) (q (w 0x25c648c8855131e 0xbec4bb895b0e55 0x184c48f86170e2a 0x2c5c1bc86eb07ca) (w 0x25c426089cb08be 0x18dc31d863108fe 0x1cc438d88871246 0x21541bf837b1326))) (q (q (w 0x121223fc98f1232 0x11fe48c847f12c6 0x2c5c375891b0e61 0x221c48c898f06fe) (w 0x1c54396871b1246 0x221c42a86130c2e 0x1c5435889909237 0x1bac39888870c2e)) (q (w 0x246c25f810d024e 0x11fe4c9888708fe 0x14d64438535131d 0x247c29a8a010e55) (w 0xed41f983f70c26 0x221c4c7885508fe 0x26421fbc9930e62 0x1cc431884b90492))))) (q (q (q (q (w 0x107c35384151326 0x15bc2b4441f8e56 0x26444d983e688ff 0xff452689250076) (w 0x107c53f83790832 0x185c25984b70e2a 0x1c6c4c789230c76 0x247c21a843f1326)) (q (w 0x246444383f7087a 0x121a1fbc8870c1e 0x180a20fc4830ea6 0x107c245872f12ce) (w 0x14742a1854b0a9a 0x1c6c31b86310e5a 0x24641fb8727070e 0x263c44383c3146e))) (q (q (w 0x2d02259c8870c26 0xe1c44386130e36 0x263c1fb87271232 0x1c544b089928a6b) (w 0x18c31d863f0c2e 0x12cc2008991110e 0xfdc3938919070e 0x13d429a81db131e)) (q (w 0x12ce07189d287ef 0x121a29ac0eb07ed 0xe244ee88558d02 0x246605581c0910f) (w 0x121a48dca5707fd 0x23d2432c3ff10ca 0xe8c1c848f581c6 0x248e2448485123f)))) (q (q (q (w 0x2652492c0ff094d 0x26141fb8131025a 0x93e12787c892b7 0x25ca4b0c3c5097d) (w 0x38c3a5496380ee 0x224445f497181d2 0x258c4b8817102da 0x220c4c2838707ee)) (q (w 0x22fc03c88c892c7 0xfdc075817102da 0x13bc4b18883130a 0x258e0758170917f) (w 0x121a4b8c18913dd 0x25ce1c489dd08ae 0x152a4bdc0791595 0x3ac0b6498f871a))) (q (q (w 0x264e17782d89323 0xad415982c704f5 0x8c25d8488932b 0x5b24d9c95b02ce) (w 0x29c28c49d381c6 0x59e1fb816701d6 0x1f224f7c3870a95 0x5ba500c2450c62)) (q (w 0x9c4554a378262 0x5c4098812d097a 0x4b4053402782de 0x9c03c85191493) (w 0x22fc27883f709b6 0xfdc03c8166804f 0x9141a7813a8a33 0x72c4cd83270476))))))) (q (q (q (q (q (q (w 0x5b4477811f0392 0x1a7c00a82090a32 0x1dc03a80790e6e 0x23d430786171352) (w 0x18c1fb88bf004e 0x22fc4d983f68a33 0x59a28cc519004e 0xfdc28c816d003e)) (q (w 0x9e1fb802712c6 0x59e098812d11d5 0x73c0f9827b055d 0xe1c28ccb2103ca) (w 0x238409780490802 0xfdc013816102ce 0x68409d48bf8b72 0x1ac430688cc9337))) (q (q (w 0x13bc3b6810d1002 0x4bc3c3811b0dfa 0xfdc013816102ce 0x13bc45f880509de) (w 0x9c0b0816711c2 0x2244464416787ee 0x9c1fb816102ce 0x23bc465845482cf)) (q (w 0x9c1fb816102ce 0xfdc0b0816707a6 0x13bc35b4161804e 0xf4e277876c82cf) (w 0x14a42958b3d1019 0x27044328a14917f 0x11ec4334865870e 0x13bc401486788ae)))) (q (q (q (w 0x26ce277880491c3 0x4ea52bc2531671 0xe1c2a44a9f8336 0xfdc0b086669597) (w 0xebc1d2848682c3 0x12ec4e38b2095bb 0x5cc099895b0c26 0x12cc1fb8161130a)) (q (w 0x5860b0898507ee 0x582259c20905b1 0x13cc37c41618a6a 0xbdc17d813b0336) (w 0x247a29ac02707ee 0x256e24484850046 0x2b9628c80211641 0x18c409d89db10e1))) (q (q (w 0x8c2a549db8c7e 0x21a416c4ae78042 0xfdc01381650c7e 0x8e216cc99d0a6a) (w 0x279410482d903b6 0x183c4c18617133a 0x584031863b0c7e 0x276a16cc9e7130a)) (q (w 0xfdc013816502ea 0x23aa29ac16107a6 0x1e403b802702ca 0x260e1fb816105b2) (w 0x117c1bf89250565 0x10fc3aa8489090a 0xb64013816502c6 0x26164c183f702c2))))) (q (q (q (q (w 0x186c4b78a9f09d1 0x26761e9802707ee 0x2cc4edc4a70909 0xb6403c81651186) (w 0xfdc0cf898302c2 0x3fc24249e5804e 0xacc4f280b30362 0x1d401381651186)) (q (w 0xfdc0b082d900f2 0x117c24249e59306 0x138c4f249e78872 0x260c4f388cb11de) (w 0x9c1fb816102ca 0xdb42ab8a2493cb 0x26744f288cc8aaf 0x155c03a816700c6))) (q (q (w 0xfdc0b0816505b2 0x26941e98209004e 0x9e446148cd930a 0xb6403c802702ca) (w 0x18aa4cec3f702c2 0x18ec0d8834508fe 0x16da23fc02701fe 0xb5447081f90402)) (q (w 0x262c23f819b0a6a 0xfd44ce89a500ea 0x2cc24280ff04de 0x260c16c80791186) (w 0x5840b289850566 0x129a23fc02707ee 0x2cc461453586e6 0x267430c847f0912)))) (q (q (q (w 0x1e40138165119a 0x260c1fb816105b2 0x26941e9820905ae 0xa7c064447f930a) (w 0x9e42e980b508c2 0x25bc09d819b033e 0x145c4d98441090a 0x58c031820908fe)) (q (w 0x146c4c1802702ca 0xb6403a816707a6 0x26944d183f702c2 0x10c42da40c9930a) (w 0x8ec12488e10832 0x9d4461429f87a6 0x2614064899f0863 0xb6403c802702ca))) (q (q (w 0x3264c183f702c2 0xa7c470893906f1 0x232c477823b0492 0xb6403a816707a6) (w 0x594243848908ae 0x59e01383f702c2 0x28542a585cb0a39 0x59447780c9070e)) (q (w 0xfdc0b082d9004e 0xb641c381668193 0x18c31d863f046e 0x5841e980c903b6) (w 0x14ec28b89a482cf 0x268c0ed86370c76 0x12241bd82791366 0x6f40b388c30166)))))) (q (q (q (q (q (w 0x23bc03c80770192 0xb6401383f702ca 0x8dc0a7416782c2 0xc9c1a5813b1242) (w 0x7dc0f88929162e 0x9bc0e681d103e6 0x279c1bd837f1186 0x28543aa848903ca)) (q (w 0x59c21f86170c1e 0x1e406481db037a 0x23bc16c807700ea 0x584031816302ca) (w 0x9c1fb863b0c7e 0x28020a7c8c50193 0x22aa0b0c02702ea 0x1fe20b2c0e701c2))) (q (q (w 0x185c44141678972 0x266c35a429f8192 0x1fc216cc249048e 0x1ad420a860f02ce) (w 0xb6444186310342 0xfdc013814f09e2 0x5940b941678192 0x5d431888ac87a7)) (q (w 0x1fe223fc13b004e 0x4ec23f82f70c1e 0xb6414f88e302ce 0x220c01383f709e2) (w 0x8c20b3c14f0192 0x100c55f429f83b6 0xab4073891885b3 0x13c43f9447f8566)))) (q (q (q (w 0x25f20b3c1670192 0x7940e781cd03e2 0x18de15782ad01ce 0xff425e83c307a5) (w 0x1ad225ec0750842 0x136c0b384bd02c2 0x13c430787f907ee 0x324441861711c6)) (q (w 0x175c4a7414f829e 0x18c44ba87f682c3 0x238c17d86130fea 0x66c37d84d50c2e) (w 0xfdc013814f0276 0x220c30784f10ff2 0x1e44a140278192 0x4ee122833e8193))) (q (q (w 0x320a7c1db10d1 0x46c0b74167845a 0x12f628b85c087ef 0x136e034806b0d4d) (w 0x136c38e80650d65 0x1706483803889b7 0x1aba318c65115d1 0x1c1a31dc7170306)) (q (w 0x1d563c8872b021e 0x21a63f38a3f0df1 0x1a5a282c63f0a09 0x220e40b800d000e) (w 0x1e2c00680070e6d 0x232e1dc86ec918b 0x233631f86330a1d 0x1412470c0111189))))) (q (q (q (q (w 0x3434245058772 0x1c940088725000e 0x3400888b691c7 0x244a483c7a5000e) (w 0x21f43bf4929859a 0x25be26a89d6929f 0x16cc2db83e112b9 0x260e30a894e92fb)) (q (w 0x266e2eb89858f5a 0x2676067812b02e5 0x12f2302c54f0c09 0xad225ec7ad0bae) (w 0x102c287499f81ae 0x1dfc4ef84bc9347 0x35c31c8763065e 0x2bac07f8170897b))) (q (q (w 0x267c13484bc934b 0xb343d389290f5e 0x266e166899a897b 0x18f431c837d0a75) (w 0x26ce31c85be933f 0x12244e3891f15d5 0x267c3cf89b3085a 0xfa40ed87a70a2e)) (q (w 0x12f449480d7130a 0x1e7a48fc2cd1336 0x3fc575887790ee 0xb3415b86390c66) (w 0x26240f249859252 0x26ce01081e4933f 0x132c4d98a7702e5 0x65c4c286f3085a)))) (q (q (q (w 0x18fc48f879d133e 0x12f40f9892901ae 0x253a48fc2cd1336 0x26cc06b81730266) (w 0xb34494891f0f42 0xb343d784bd03e6 0x4ac09788b6897b 0x247c197877e923f)) (q (w 0x266e0f189858ec6 0x18fc31e840b161d 0x239c39a8876933f 0x1e842eb899f0f3a) (w 0x1dfc30a86170f5a 0x67407f832f0d5e 0x5cc0b6876300c6 0x18cc4cd80d70f5e))) (q (q (w 0x24a416682b70c72 0x9d43bf4877897a 0x239c3b182b5065e 0x2914064898493af) (w 0x18cc3ce89d702e6 0x13544d184d50c7e 0x67407c86f30d5e 0x18fc3198175032e)) (q (w 0x21dc25e8929059a 0x3e6571838e8193 0x152c011891f02d9 0x3243cd89df0a3a) (w 0xb3449484bd10ee 0x29a1c7c2cd0efe 0xe3a25ec2b5015e 0x24a406b82cd10fa)))))))) (q (q (q (q (q (q (q (w 0x32649480c9114e 0xe3e3d3837d0f3d 0x32616680c90f51 0xfc243bc19d1585) (w 0x253a43ec63f0c7a 0x3243d889858c22 0x116422240c9859a 0x1de42eb88a093af)) (q (w 0x184430a877d121e 0x1bbc3bd888b0c66 0x24a40b681970656 0x267c41749e58192) (w 0x27924f3c8090fce 0x2a824f2c92901ae 0x10543f04a01885a 0x13243864a258816))) (q (q (w 0x14143c34a77898e 0x2a7e3c787830de2 0x2afe086812f0262 0x434095812d153d) (w 0x1cdc28288ec953f 0x2a7c34f87430d36 0x256a476c10d157e 0x1dac5008a9f94f6)) (q (w 0x277c3bc84c90e7a 0x35c08680790042 0x4bc3348a930eda 0x222c08e86ef0256) (w 0x32419589e51252 0x29a406b89a49403 0x132431f8633085a 0x1bbc0c68a930eda)))) (q (q (q (w 0x2794494888b023a 0x132455080c90656 0x1db408e86ef1402 0x3241958a931116) (w 0x32649489e5021a 0x1dd2494c4c90e79 0x1db437787690a0a 0x269631f892c8a0b)) (q (w 0x141419786ad0f22 0x1bc4514878693cb 0x28aa500c63f0c66 0x18fc3198a01065e) (w 0x1bbc0c386cc9403 0x1b3c0c386f09527 0x122c5008a93065e 0x324242812d0232))) (q (q (w 0x280607588eb0162 0x3ac445899b1185 0xe1c4614abf8546 0x129a57dc3730852) (w 0x26ec3c34afd88ae 0x2704282832f0de2 0x2c0e075810d1186 0x2c1e385849f0d8d)) (q (w 0x2cb6403849f0db1 0x46c024842d1605 0x280402082a30262 0x27042db89e49607) (w 0x1aa42538afb1186 0x1214244848b0746 0x2afc1a381a11606 0x12408680c90546))))) (q (q (q (q (w 0x5c40ba81310236 0x27960758a010082 0x434476832f0a09 0x222e445894e8a0b) (w 0x2804098811b0a09 0x1e5424f8a288a0b 0x18cc36786f10f0e 0x2c4a476c0c90c7e)) (q (w 0x15fc50d877d0806 0x132424f85130eee 0x1bbc36686ab045a 0xcbc557877b0eda) (w 0x6841a2850511da 0x18cc44582cb068e 0x46c02380c90c7e 0x5c40ba8131007a))) (q (q (w 0xad41468a010082 0x158a282c0eb13ca 0x18cc508451395ba 0x44c4dd48ed8c7e) (w 0xf1425f8618929f 0x1db44a786ee9377 0x127c47649e5865e 0x1e0c35687951403)) (q (w 0x1dc4f28a118d9e 0x2cc13d81c1087a 0x28044744abf885a 0xcbc3bd86cd0d56) (w 0x230c1c3807d1422 0x23bc2428487157e 0x10b44f248e981d6 0xcbc4d48a15087e)))) (q (q (q (w 0x1aac4768768957f 0x1cfc3bb4afb865e 0x12241fa85b71607 0x230c28987730166) (w 0x1b3457d89a9157e 0x32415b832f0ef6 0x122255fc2cb01d6 0x23ac2db80b307ea)) (q (w 0x1e1a57dc0eb00ee 0x2b9421e878f133e 0x1f43c1895b0016 0x1e3439f879115f6) (w 0x18c07588c30a26 0x284257dc7950d5a 0x21ec3c84a11942a 0x284422b84a71272))) (q (q (w 0x2afc36786ad15f6 0xd1c0d088e90916 0x222c0cd82c70596 0x1414333816d02ea) (w 0x3ac06482b70c7e 0xad42e8854a8a0b 0x2c8c0f18a7b071a 0x283a2e8c00501d6)) (q (w 0xa44e3841f08ae 0x23a63c5800311de 0x173c4ee88ed0f05 0x1e4447482b5132a) (w 0x2314356849f0e7e 0x222c16383470342 0x1407582b70a26 0x1e343ca80c90d9e)))))) (q (q (q (q (q (w 0x17460ba85050ba2 0x2792474c2cb1115 0x1da2508c42d087a 0x127c50889dd14e2) (w 0xcbc3bd86cd0d56 0x5d42e8819b0342 0x222c4ca80c90c66 0x141400280eb11d2)) (q (w 0x1b3458187729423 0x1cfc3c84a718ef6 0x2bee18d88c4957f 0x26240b885cf153d) (w 0x1415a89951422 0x265607585051116 0x17440cd84bb13c9 0x271c0b98171085a))) (q (q (w 0x3ac44589950042 0x1bc2282c50511d2 0x122c47645d18992 0x132425648e9890a) (w 0x21ea4f2c113132b 0x4644e94a11893e 0x2cce22089229607 0x21524e9c12b13a5)) (q (w 0x121259dc9c70052 0x102c46649b5936a 0x2cfe5008806919b 0x267c36a81610fc9) (w 0x32415b86390c66 0x2d0607588ea82c3 0x23aa5a4c1f305a9 0x3245a44b4b9676)))) (q (q (q (w 0x4bc0958b4a9693 0x18545a4829505da 0xa8c07585050c2e 0x1b403888ea9693) (w 0xb842824b4b81d6 0x2a7a5a7c0eb056a 0x23ac03c802310aa 0x1bca54fc12f0266)) (q (w 0x28aa5a9c7a11452 0x2d4a515c63f0c66 0x12142458a2b0656 0x1bca515c63f0c66) (w 0x2d5631f87a1132a 0xcac3b689950ddd 0x474515842d16aa 0x199c0ba810d0266))) (q (q (w 0x3ac282863f02e2 0x28ae0ac81b0932b 0x23ac097803b02da 0x117422c84870046) (w 0x11245a580eb08ae 0x151410082d496ab 0x23ac03b895b0a3a 0x185c5aa84890046)) (q (w 0x2ca41468b4f132a 0x14145a489df056a 0x265607580c911de 0x7cc10781d305a9) (w 0x2654075800b1652 0xad20f9c0c90a0a 0x10c475802105ce 0x14144ca80eb02e6))))) (q (q (q (q (w 0x14144ca82eb03e6 0xb9e30a844883e7 0x5ca175c02302e5 0x2d2648c899580fa) (w 0x26d2175c0e905d5 0x115c17349b581c6 0x8c5a7c489090e 0x185c4e980e902e2)) (q (w 0xdcc22489da96ab 0x5843f149db86da 0x279c47487d90fbe 0x23a430486c291d3) (w 0x122c15b86390c66 0x256c2a2854d090a 0x23a6477851d00c6 0x1af43708a011059))) (q (q (w 0x1f9a43ec87d0772 0x1acc3ef87e302c2 0x1ada43ec0c910fa 0x21f43ec86d9167e) (w 0x112422b848706f6 0x1dc151861111d2 0x1854176861700c6 0x23ac097820b0cce)) (q (w 0x5d428280c901d6 0x82e0f983450342 0x1ff416582c70019 0x7cc28286170e96) (w 0x129c17384848547 0x23ac006837106ee 0x12a407582cb058e 0x1414064820b0546)))) (q (q (q (w 0x1354519420b83e6 0x10e42ab84a68547 0x230c4da86170e6a 0x1f4071812b04ea) (w 0x2c09580e302e6 0x66c28280c90416 0x1dea105c1f30342 0x1b34377877d0546)) (q (w 0x5d4064863f0c66 0x202243ec1f30336 0x23a653b86fd09aa 0x143233ec67d0fc5) (w 0x1a40b049b591d2 0x1b0c41d883702c3 0x20aa53bc807105a 0x1a44cf89e70bae))) (q (q (w 0x1b142eb86c0967f 0x279c2eb880496af 0x279e5ab8069167e 0x2cfe31c86330c0d) (w 0x1b9437481610d45 0x2cfc24f86d90dc2 0x32415b8a7713ce 0x250624f894082c3)) (q (w 0x1b543f187e50fce 0x32415b861702c2 0x7cc43e86150342 0x4cc22441618a0a) (w 0x277403c89730cce 0x14282861502c2 0x139a0b0c20b01d2 0x18440b041f388be))))))) (q (q (q (q (q (q (w 0x14145aa81618a0a 0x2d0409789908417 0x14140b089d30416 0x82e10782ec82c3) (w 0x1a42273c06907dd 0x105453c45058c7e 0x127c4b38b3e8d23 0x28ca43ec72f0e5a)) (q (w 0xa8a4b3c63f0c66 0x1d724c8c63f0c66 0x85c0f6828507a2 0x1694310861f0b46) (w 0x131c31141ed8c8a 0x16962c785a88b47 0x1a123aec3730851 0x238a4f3c06f00e6))) (q (q (w 0x40a53bc25504b6 0xc3c1a54b558066 0x2d6627c89f2861f 0xde23a8c7510e51) (w 0xebc2b24b5b884a 0x131c3904b5d8402 0x2d862c7864096bf 0x168a5b1c049027d)) (q (w 0x193441d45a38c8e 0x3240824b658c8e 0x2da6014841e96cf 0x24ba1d5c3ab0ac9) (w 0x1b9a5b5c1d50452 0x1b5a5b6c4910926 0xb2c1a84b6f893e 0x12f607084bc96e3)))) (q (q (q (w 0xa4c2e480b304f5 0x4b409881bc96e7 0x2db45b787f696eb 0x2dde1dc882e96df) (w 0x6f25bcc8eb1155 0x2ac13d4b7b801a 0x18aa5bec2b3055a 0x21bc3664b7f8b0a)) (q (w 0x7ec557486f865e 0xd341a882210536 0x67c06b8b670212 0xb5c064848b1116) (w 0xb5c198886f065e 0xc6c18b88e283f7 0x96412988e290df 0x28f63238a3c96cf))) (q (q (w 0x2e065be82e10559 0x199c097812b16f1 0xf1c4214b8381d6 0x6343e4484386da) (w 0x24d60708934970b 0x42401483a70069 0x65435343a7890e 0xfc0304b87830a)) (q (w 0x2e2632885a480c3 0xb6a5c5c10f0d61 0x19025c6c2fb021e 0x16544444b8f8b2a) (w 0xbd40c6833e9113 0x14761b1851c9723 0x161a3a9c3610ea5 0x3ac0b245878a5a))))) (q (q (q (q (w 0x18ee5c3863a82cb 0x2a52552c1a51549 0xd7c5a64a958352 0x279e03a89e6969b) (w 0x12e23e4c6490f91 0x443a74b878c8a 0x25d632189748e9f 0x9324bbc64512ed)) (q (w 0x35443b4b9389ee 0x281e27c8a0690ef 0x21a2a8c58b0aa1 0x190c4424087804e) (w 0xf4e33383d2910b 0x21fa58fc651163d 0xd644d3487f8012 0x2c8e0028b22934f))) (q (q (w 0x219a127c653049d 0x6340a1486786c2 0x2e5632189f28287 0x2b02507c1d5141d) (w 0x19243114ac18ca2 0x27fe32689fe972f 0x2282144c6490511 0x14942ba48a18c8e)) (q (w 0x2e6619582348aeb 0x115247cc00f11f1 0x148c2a944558012 0x13fe27f8a5e8aa7) (w 0x1442238c4fd08e1 0xcac43844fd8c9a 0x297e277850c90e3 0x15423a7c1d90e9d)))) (q (q (q (w 0x13dc05e45518ca2 0x2d3e30b8b4e817b 0x263258fc4f3163d 0x192c4a8498d8b2a) (w 0x229627788a49737 0x285a318c4f30c61 0x164c5054a178c92 0x2b062798ac09417)) (q (w 0x27fa589c6471625 0x13dc2fe49ff8326 0x17f632a8b8489ef 0x139a438c65310e1) (w 0x139e278837d0816 0x12d602484b5078d 0x2382278c17b0e19 0x7c56f48e18f16))) (q (q (w 0x2e161808b9695bf 0x2aca5cec4cb12e9 0x8a45574ab38006 0xd3c36982cb0b6a) (w 0x2e7e201832f06a2 0x18cc15b86090ef5 0x2e860fd832f0c72 0x2e8e31f8633147d)) (q (w 0xd2c5d186290ef9 0x5d40fd86ef1742 0x16d42db854d0336 0x2e7e201832f173e) (w 0x2e8616383190695 0x2e963f3840b0d89 0x2e9e352840b0df1 0xcc25d4c2c70695)))))) (q (q (q (q (q (w 0x222a5cfc2d7173e 0x2e7e5cf8bab85ae 0x27c25d6c2fb12e9 0x18cc28549f181c2) (w 0xa3c1574baf8c7e 0x1bec58987f89763 0x1076165841c9767 0x2e7c0fd863f08a1)) (q (w 0x324549851088a3 0x7ec31f863306a2 0x11441978bab173e 0xd444d0834e88a3) (w 0x792228c4510336 0x16ca4d0c27b000a 0x1142549c52b0a5a 0x121a228cbab065e))) (q (q (w 0xb5c1984b9f8722 0x7c159445188a2 0x2ede08c80a6976b 0x345dcc1d90379) (w 0x1b3443d86aa9777 0x2ef60c386f290f7 0x2efe2a28ae30ac9 0x1a7434c889f0d25)) (q (w 0x27c64f880109783 0x2f0e413854f1075 0x2c160708b05014d 0xbec5e2c5d71141) (w 0x11440438baa978f 0x10725e4c32f0c36 0x2f2e1a8834f063a 0x2f2c0cf81a110f5)))) (q (q (q (w 0x7ec31f8bc90efa 0x1ddc16b83311756 0x28ea228c32f08a2 0x1a342ad487b8336) (w 0x28ee0fd8bae8d1b 0x2aa45d5c41d0699 0x21c0d0825704a2 0x167420a86ab1553)) (q (w 0x7c446a82b2975f 0x7ec31f841d04c6 0xcc419487630b3a 0xcbc355845105ae) (w 0x32423480c491ab 0x66c43d815b0146 0x183c3b684c90dde 0x89404384c10c56))) (q (q (w 0x23540e982210446 0x11445d78a3b1552 0xca43b182d70662 0x2e0246ac59d065e) (w 0x7c45be4a3b83e2 0x2ebe0cd8ab09553 0x13542648b270ef9 0x18fc319818b0a1a)) (q (w 0x1d8c12e86ab03f6 0x1ddc19784510652 0xcbc377832f11aa 0xcbc46a877683f7) (w 0x10745d78aae91ab 0x7ec46a825304b2 0x1d8c16b833108a2 0x199a0fdc32f0652))))) (q (q (q (w 0x20da194c0eb15ca 0x1a72197c8230a9e 0x1146003800d0022 0x3e42a548d59036) (w 0x22ac0b288ee81f3 0x1fe25e4c009164f 0xaba5e5c7f50bae 0x131c3d84bcd82c2)) (q (w 0x184430a887c979f 0x127c59f487d8d92 0x2f461dc856a967f 0x2aba5e9c4210355) (w 0x82a5eacb670666 0x1a12105c00b0152 0x28043b44bd78666 0xccc36686ab0ef6))) (q (w 0x136c1194a0182ea 0x12c4e08a010e26 0x76c31e8205109e 0xcc40e9820b01de) (w 0xab4157802503ca 0x233839e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,109412682498185),(19,95),(22,36573252854964684002082833),(28,6308741166),(48,918845935957803149),(51,4058707078016749789201),(67,138554572808238),(78,8486466114602777952318),(80,66801121396443998319747208),(81,8117414157133615882380),(82,116560246309013),(83,87971601793171),(93,64383048328715367900954771),(94,517963990832963654),(100,12416393279),(109,11342651527),(122,127007620407462),(124,8523413693231168536710),(133,8929264583050610270409),(156,981886983952629915),(157,38688024583653881232490513),(160,9135411188751258165245873797788206449078548275226),(161,563001636373930013),(167,10066747431),(176,118209916428351),(178,87421308977238),(179,4787213223945863495938016134922379),(180,5866758253904959512715),(217,80273610948643),(221,282281160255261593010564563010),(222,873790146729820294),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(226,14905419600110310195234),(227,873791246241448070),(228,873793445264703622),(229,873797843311214726),(236,107214464712872),(238,1324114368224616454),(239,68725584248858),(242,126455112851590),(246,1393954484703992034737852033073080888092729378),(249,995415378980602012),(253,516155),(255,109413823348873),(257,70124486732194071539032209),(261,6936818042713188524179),(262,12483657899),(263,11544125578),(264,12483649674),(268,2454451369739659004851612786483232),(281,2096520526561326482980796712819409562064379952),(289,544997684566941737),(293,123616834470152191827386402),(294,4243174525351855054870),(295,4612194960923368357905),(306,131954281685136),(307,38690090848701209583083568),(309,34458075442046894512341010),(317,1089973376486105234),(321,921064870356481043704182374482),(323,4722789871267766075421),(324,4612100385331395076128),(335,6161707950666083065898),(337,38690238458673795084558361),(354,4427475311459307946008),(364,113808983597131),(371,981901281160814738),(373,968383331963191431),(391,1139516821147680944),(404,73148498557335156601077906),(407,1089997561312190569),(408,12483543103),(410,14351855154360691834910),(425,80273610948675),(429,125903880405126),(434,14794739153262386675778),(448,127008761307271),(455,8486466149785069477952),(456,1035941177416278150),(457,101167016435865),(460,8855477612254001307846),(467,4381532844222440085561630317002896),(469,131957033410728),(473,65289669010057027776749704),(477,48934106284057),(482,113263389532298),(483,119860459298954),(484,119860593516682),(489,716157012677836886),(501,3948026620171965292614),(507,720663362090942603),(526,106115288629294),(527,7969961822627082592394),(536,1035930728699945094),(537,118761685827737),(546,981902380739747986),(547,1089988771796639890),(548,1089990970819895442),(549,1089990970954113170),(552,1026919682631073912),(554,8412683685340961161351),(565,73752592532275843088703636),(568,4353827965996922167366),(575,873799493921005706),(586,69823804947928686791999632),(601,3947882487940049682479),(602,121509726740635),(604,4722929494952654798896),(606,91270203826323),(619,9335079443522806939842),(621,927828394320977935),(625,9335079443521531822237),(627,4058747614811778310161),(628,138553297944732),(629,4722875441310490427409),(632,1134992876326101023),(635,517964540790104138),(637,414381198463688735),(638,544987237864570912),(639,4353827965996116467737),(642,50583440973856),(649,1049465171444301974),(652,8929260061854367105158),(653,1884387),(654,1982691),(666,119310770569368),(667,531485236149411875),(668,4464621031426389229606),(670,76171219002318438591455432),(680,62129655570505),(681,2454431560583041301546289728946210),(682,1035929631067390086),(683,981902930159935638),(684,13282160193960348811304),(685,13282196222757367775272),(686,59817693991661355734168767835734081606),(689,128108541313192),(690,131957033337000),(697,941322696770453535),(698,2535600817311215543840439949131810),(700,2271899778577775247328590166507564),(701,2515288693821595292415957181939756),(705,138554573168844),(706,131957301805228),(707,138554371711148),(721,68727262109756),(722,4722875446807511826479),(733,316950433232094832885995364381),(736,113260301369390),(739,134702658117778),(744,837755298839748666),(750,4722875441310758838289),(751,138554908754100),(752,134706416484532),(753,1135040712935071945),(760,15053083661530871677014),(766,562985691509030941),(770,316950433453563861359129321528),(773,59817856258367034182846521788709929000),(792,62128313196576),(795,623991300155740482876298485916),(797,105563720646689),(807,38689795484596856615723040),(811,15089887040847405711394),(812,14315123789751604543522),(813,14499591230488700059682),(814,14794739135668052885538),(815,14499591248083033849922),(816,720663361889706131),(817,3186983),(819,118208171557006),(820,80273610948654),(823,14757935756351518851158),(824,66497856851808571939332244),(825,14905509708941195264086),(826,14647165200672710262850),(827,14942313105852063088706),(828,80273610948709),(829,15052993570294320398402),(830,9298248997517256466510),(832,1089990971155439762),(833,1085495067505336465),(834,711649014735487006),(835,5903674262249538740366),(838,2434149150677748454006948261855266),(839,941322697173565472),(840,38690238422645002025041937),(841,1035908187906162790),(843,1089951383434608754),(844,1080944184179867760),(845,702641815480746012),(846,80273610948728),(847,80273610948714),(848,562985691509096496),(852,15637995687),(856,4612167936026263920666),(869,684627416971264024),(873,106115020226720),(886,62127709175822),(891,8043744274978979127376),(904,68725584363552),(922,1040450275608486035),(923,837749804301860922),(925,68915893012521213693763723),(926,517964540790104090),(927,544997684231471129),(928,596757225119548087985425981574),(929,927821796849270862),(931,963869287847886934),(933,981864992377716826),(934,38690238422644998065594385),(935,1026919683100868776),(936,47757292772742109233397790),(937,116009685147786),(938,8855274911783164182555),(940,3948026620722459328591),(942,959381633421082768),(943,1135006073687965820),(952,106115490054193),(990,15436767379),(996,562985691509030944),(1014,15369683063),(1054,105562780868657),(1055,531485236149411907),(1056,1026942225639678146),(1057,981898531710288010),(1058,16108011631),(1059,33247747651866065744683025),(1060,38688024583651682209234961),(1061,126454038577241),(1062,131951596798041),(1063,770202407363797126),(1064,119311240405144),(1065,8412692696941886718105),(1066,73148055835491134084399250),(1067,38690090632502035163119641),(1068,576509136184016927),(1069,48383880863775),(1070,1080990364070625361),(1071,4722897969754994884670),(1072,8855477612254001168582),(1073,972895730972352647),(1074,8523422700980246069390),(1075,8412692696942356586638),(1076,623984045235502475384292229152),(1077,8412670175645416308881),(1078,68916594069877852527411339),(1079,7121294485151041167390),(1080,508942495779250208),(1081,1080983767806247005),(1082,4421951569577268125435735216422944),(1083,87421443252359),(1084,972895730904776839),(1085,1139516820946149533),(1086,6899793935875608870942),(1087,8412683683694915035271),(1088,15436791927),(1089,8929034874177625145458),(1090,4612230989720588820512),(1091,73148055835488931839885447),(1092,3947882487389555646478),(1093,12886425663),(1094,3948026620172099510298),(1095,316949224232560298457716695088),(1096,1040449725315375251),(1097,4722659250934311747615),(1098,8523377664984039940300),(1099,1080934287232712766),(1100,138554908508345),(1101,132506722082992),(1102,968384434159288487),(1103,38690090871220856651710520),(1104,68727261855773),(1105,4722659249833994616863),(1106,50033685176349),(1107,87971601784974),(1108,87971601793177),(1109,963850593868234838),(1110,4722659249834732945440),(1111,1085473625417785504),(1112,576511335207272479),(1113,126456253702278),(1114,1134987379708313724),(1115,864771402066083904),(1116,9298010295745849467036),(1117,2028448957264014187371642338213922),(1118,1040449725382910154),(1119,125908511481958),(1120,13282155690358707970088),(1121,126455783800966),(1122,6862999537922155364410),(1123,64080595611984007657504902),(1124,1035913136513900678),(1125,508965587872505870),(1126,414374600655503377),(1127,138552827412599),(1128,869282149525782664),(1129,932333094467485835),(1130,98967590600824),(1131,102262568050746),(1132,117660227395642),(1133,117658348347422),(1134,118211795427475),(1135,842261101920067731),(1136,837768498281513018),(1137,810742502202261534),(1138,986407080079573139),(1139,7084265876919165763648),(1140,138553096110173),(1141,968356393055764614),(1142,396360202146021393),(1143,14430003350),(1144,133053792837696),(1145,1089988770453708864),(1146,986406526632845459),(1147,1040449725382910094),(1148,68916852369334729495330955),(1149,10604257310),(1150,1572993),(1151,1085473625686253728),(1152,1139543209829310624),(1153,914317595439652998),(1154,7674777888648294695046),(1155,864790096045736000),(1156,113260301770782),(1157,1134992872366907451),(1158,8486340029205837258813),(1159,1134992872366907438),(1160,927847083804196911),(1161,12886196287),(1162,15503745190),(1163,4722659247634971361311),(1164,873796744135131270),(1165,8043712772873949134986),(1166,1089957978155278366),(1167,7084391984856363483200),(1168,131951059542065),(1169,8486470663288824971398),(1170,977397680795230369),(1171,4058499894839288782862),(1172,517963990765379610),(1173,972895731307430035),(1174,508958440845213713),(1175,8892393619499202773160),(1176,133055269232743),(1177,1966209),(1178,102816686530707),(1179,102816686481555),(1180,132505715417264),(1181,1966191),(1182,14362026030),(1183,131955691233424),(1184,4612231017208446648345),(1185,1040445877024571527),(1186,1135039612819472588),(1187,38690090871222504845148185),(1188,4612194985665601749034),(1189,716158662750707862),(1190,968361341596418201),(1191,50033282474013),(1192,38690238458685345393107036),(1193,720663362091008147),(1194,9298010295746184970396),(1195,6530642832140206948366),(1196,4722875450107925749777),(1197,8486470663288824971407),(1198,138554371571884),(1199,4722929492202868924445),(1200,66499000698578074529382538),(1201,118208238706830),(1202,6862832853051513225232),(1203,544986136674828313),(1204,6530642832140206915598),(1205,122105197422654854925770786),(1206,977373487780929670),(1207,4612231017208446681117),(1208,4722659249284238778385),(1209,968391031765778567),(1210,563016481593065532),(1211,563012083009683516),(1212,936862532081139847),(1213,113810192195719),(1214,1135039612819210412),(1215,5111763965556690314089785361506460),(1216,102262635323435),(1217,133603548201023),(1218,139101106339903),(1219,8892357580805304344770),(1220,932333094467453063),(1221,134706416525492),(1222,486447590205251631),(1223,1040455773166289031),(1224,4612230988619063730201),(1225,851214418393317418),(1226,62265546468405657786728582),(1227,106115489988777),(1228,851214418393251866),(1229,69822550384657698654781503),(1230,842260551761551502),(1231,3948013102774872055822),(1232,73148498426727470214742183),(1233,4722789871817454780433),(1234,508955140632608785),(1235,282280555275775397087943393298),(1236,932332543839166510),(1237,8596759265629327523896),(1238,66195551528853929433546810),(1239,118207633956927),(1240,1080943079768596527),(1241,126455112851599),(1242,76170370118769692293922848),(1243,1035915885896949894),(1244,972895730905194646),(1245,5111766449597903710057007028584586),(1246,120409408667706),(1247,1035925782038495366),(1248,1040449725315760270),(1249,720663361889640587),(1250,7084252354570109820987),(1251,118211594215559),(1252,8412710712439907877058),(1253,8412710711340798976150),(1254,936862535503896711),(1255,806178422119546906),(1256,968388282986668167),(1257,968376734960574611),(1258,986407080080007366),(1259,995415378779332754),(1260,864792845361717400),(1261,73148055835487832462508178),(1262,968389382498336903),(1263,133603213492374),(1264,34156212967058508257304590),(1265,106115221528736),(1266,423388398255300637),(1267,932325396946477086),(1268,16913006721),(1269,932353984919879819),(1270,932333094467453067),(1271,1040455773166624934),(1272,8412544054512267288723),(1273,4722911481653858385982),(1274,563014831990095934),(1275,563014831990071358),(1276,4464404833902378024992),(1277,4353940568632795340862),(1278,1085497268139204777),(1279,544971293200973849),(1281,869298094524833945),(1282,623968932629726125686075645981),(1283,3948017612972643049501),(1284,9298244508218461757648),(1285,481939042305957930),(1286,72846525415409622799892653),(1287,72846340898429289400500397),(1288,544997683627237393),(1289,1012672734756945604285477224482),(1290,1040449725517127830),(1291,4611978784841914384401),(1292,7674777888648898789520),(1293,114363102093451),(1294,4722897959308023545903),(1295,4722911478904609554494),(1296,936862535235395729),(1297,986376289995956366),(1298,131955220422673),(1299,4058707078016749674510),(1300,4722789871268302946333),(1301,4462605538603907146411177665495180),(1302,117653717237785),(1303,132506655146153),(1304,4722789869618431860768),(1305,4722911470107777826841),(1306,4722929484506220658720),(1307,986376289995833483),(1308,126455716831366),(1309,8929075413172146806953),(1310,562985691509022737),(1311,4722929484506018873373),(1312,869297544769020057),(1313,932332544376094859),(1314,941322697173598240),(1315,87421308977198),(1316,120407261962387),(1317,118761685926023),(1318,114363102478471),(1319,941322697173598296),(1320,711654505246343185),(1321,34458075581659033186435112),(1322,4722875450107926011952),(1323,1085473625619234989),(1324,4722861935459813744702),(1325,977351494192562208),(1326,126456186683560),(1327,576511335945928736),(1328,50583642456138),(1329,97318121816214),(1330,7084261363422256283742),(1331,106114818842790),(1332,7895782975983212412960),(1333,4722875441310759321679),(1334,116010826219667),(1335,70126220951341723301773506),(1336,1080990364607119406),(1337,3357586677581343965215),(1338,68725584314442),(1339,8892141388778314014750),(1340,4722929484506220593184),(1341,127008023134343),(1342,3357586677030984171551),(1343,1085485721589465289),(1344,8855473053671543783486),(1345,968390482211700934),(1346,544999334170386520),(1347,869291496448458905),(1348,72846488287688108154781728),(1349,3468402267055859392541),(1350,38690238422653798990872653),(1351,72544035255678936546000958),(1352,4722789871818059030559),(1353,16175112368),(1354,106114214731921),(1355,1040450275608510671),(1356,4381532836666137127547448691654735),(1357,576509136184401952),(1358,576529477887787040),(1359,599227965676726780499659473039),(1360,50583642456090),(1361,133605160050835),(1362,106115020071065),(1363,869289846577012881),(1364,8929061902373264695465),(1365,8117414157133615824923),(1366,4722897968105123176495),(1367,98967590600750),(1368,869295895300276381),(1369,981886983818403975),(1370,101167016435859),(1371,133603012108435),(1372,1040449725516660871),(1373,106113609998385),(1374,7969961801734012715143),(1375,72542411910665354089005081),(1376,64878769987646),(1377,720663361621205127),(1378,4612231017211802476632),(1379,6825871803763126566944),(1380,563001636575445024),(1381,1044962121573064870),(1382,4612167953619255418909),(1383,1134973634403524654),(1384,8855306451275012636816),(1385,1085473625619144864),(1386,4722884457306241294398),(1387,3948026620722459303962),(1388,106115489833113),(1389,106115422724249),(1390,128107534688406),(1391,118211594018951),(1392,534854176828931903333271257224),(1393,127008761258150),(1394,8929260061854367105167),(1395,127008760782983),(1396,4722875441310490812448),(1397,972895731106177177),(1398,950311204596441162),(1399,4722929499351238410332),(1400,6825871803763126665248),(1401,118761684885575),(1402,8929206035155875692742),(1403,1085494518957662409),(1404,1085473625686147217),(1405,477901983772133113061960728634),(1406,119311173222552),(1407,132506990485680),(1408,127008090284167),(1409,968361891486474387),(1410,101165808476307),(1411,85772108242972),(1412,38690238458672699398389817),(1413,1135039612752363721),(1414,133603213639846),(1415,33249408066022474269712398),(1416,4722911478904005517374),(1417,563001635836788765),(1418,869298094524833937),(1419,8412710713539151020189),(1420,1085473625417711761),(1421,1040450275608092807),(1422,4722884457306845331518),(1423,62128581632032),(1424,1089973375546343570),(1425,1089998115900219527),(1426,977351494192463904),(1427,7194946341361087987798),(1428,102815478497427),(1429,65288783422205408773849233),(1430,119856968712281),(1431,132506721845329),(1432,132506990280785),(1433,73450730012249808406995078),(1434,423388948413816857),(1435,562999986166915103),(1436,869297544769175725),(1437,73148055835466941607329927),(1438,1044962122311327951),(1439,544999330814558233),(1440,968361340858089606),(1441,932356186828841099),(1442,1094493471136465043),(1443,932325396946477102),(1444,510089935692478518174243963014),(1445,968361340858146959),(1446,1026942225639629000),(1447,968382784086392978),(1448,1040449725517127827),(1449,539799891323727965489040195616),(1450,65289410570967669760229521),(1451,9298248963432396005392),(1452,38690090857708407696777278),(1453,72846193301957052991029393),(1454,131957033476281),(1455,981871588574732318),(1456,4722897969754390642735),(1457,8043694749126906568850),(1458,2064513),(1459,8892199937224012447774),(1460,7969961820426247159943),(1461,8892366575357960495272),(1462,10201276503),(1463,14362542169),(1464,106114684625056),(1465,134704335896755),(1466,8080547694432385982598),(1467,1134975281925840971),(1468,675620217716523094),(1469,564559297457987292910505312390),(1470,1089973376754548902),(1471,76473561182718136101077164),(1472,1089975026021990566),(1473,7932942212246130442326),(1474,563013731270271005),(1475,563012083009585200),(1476,508963937866612783),(1477,4612167936026263937053),(1478,4611965274043233591325),(1479,4722897966455855759407),(1480,4722659250934244573213),(1481,517963990832963606),(1482,4612231017211601076286),(1483,563013731270271036),(1484,4058576456583313965070),(1485,4612231017211802509404),(1486,4612231017210325729309),(1487,69521204589668203077222534),(1488,139101174407344),(1489,562998336161054749),(1490,1135020365459718225),(1491,927827294809628700),(1492,106115490029744),(1493,869298093719552046),(1494,4612231017210392829981),(1495,869295895300268189),(1496,103916198338710),(1497,76170222544798410382901280),(1498,101166210998407),(1499,87971601817747),(1500,54408008319316225365721222),(1501,68915413320611904489668742),(1502,864776894657339417),(1503,1080990919329906854),(1504,4868347801425356497524829350199352),(1505,1135033558256984169),(1506,563016481592803357),(1507,563016481592795165),(1508,878289348310679638),(1509,9298249001915302977622),(1510,968371787091066943),(1511,1135012665455501376),(1512,4058770143805837008938),(1513,72845492303137862524829848),(1514,596745436247974796597816180799),(1515,5829828728713109823535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8cc17681250355 0x2f5c33442338662 0x8ec119834c8e27 0x94389834b04ba) (w 0xb1c157820b055a 0xcc40e9826d0612 0x1dac088873c8417 0xccc3bc876d0dde)) (q (w 0x1c7c24885048467 0x185c47482330e5e 0x37c0d286150c22 0x5d413682af0416) (w 0xb1c1988309069a 0x8ce12c89968417 0x2f52282c0df055d 0x1c4e105825304b2))) (q (q (w 0x25be377896f0ef9 0x10744cbc33311c5 0xcc41a88ad30596 0x16da500c7130416) (w 0x18e43198bd59356 0x18fc319849f0d1e 0x1b343bd82b702ea 0x280438980c90666)) (q (w 0x2f5e0868aa09403 0xadc0648a0110f9 0x265c557487d8662 0x82c198887d1672) (w 0x7dc5c0487d8e26 0x73430a897d132f 0x21f4165834b061e 0x82e389820b0662)))) (q (q (q (w 0x206c40b85d71039 0x22d42eb8882861f 0x1c00680110d3a 0x174116430f861e) (w 0x70a389c58300bb 0x14a4003800d0022 0x21f6136874e8a53 0x170a500c0110379)) (q (w 0x19743364bd98a2e 0x131c30b87208cdb 0x18fc31c847897b7 0x2f7e26a8b1e97bb) (w 0x177631f86330bb9 0x18fe188826d05d9 0x1cba5f0c1a7069d 0x1ca430a872d1736))) (q (q (w 0x82c39581fb0e2a 0x941574b9b9226 0x1432586c277161a 0xe8c4e44be396de) (w 0x2726242848911de 0x1c525dac0211769 0x2e6a5f2c1fb0c22 0x2e6e0fd871517b6)) (q (w 0x1cc25d1c1871745 0x1b225cdcbe51736 0x9243534bdb81be 0x2f9e07282ae97cb) (w 0x2fa6021804b07f9 0xabc15981e110f9 0x2fb64ba872e97d7 0x15c432285d70c41))))) (q (q (q (q (w 0x38407386ca97df 0x3400886ca97e3 0x1b7636e80070dba 0x4400680070d3d) (w 0x1c3a14bf39022 0x2fd63ed8011001a 0x207a5fbc1fb05b9 0x1d825fcc5990b2a)) (q (w 0x1bf25fdc03903f6 0x7ec4444bfd821e 0x300628b898c97ff 0x249a601c1bd0559) (w 0x18a42d94c0580ca 0x8242ca856a8c53 0x2ff608b8bfc8ad7 0x1e2a603c3b909f5))) (q (q (w 0x84402e4c098c22 0x84603487e280bb 0x1a74605c64d13e5 0x9c2ca81fb0d2e) (w 0x23840068011000e 0x14bc14c8aaf17e6 0x27f42d9862b04a6 0x190214cc60d0c22)) (q (w 0xb1c2284c0d8c9a 0x30463268a32981f 0x1a4a609c0270d9e 0x304436e4c159802) (w 0x9c60782cd058e 0x1a6c264874a9823 0xb1c0068011000e 0x1a6c0c58014982f)))) (q (q (q (w 0x30660068011000e 0x306e0c581870d45 0x305c60882c71831 0x55401e805e9833) (w 0x151460a405f82b6 0x7644708883037a 0x34008800717e6 0x2fec60c805f052e)) (q (w 0x7e41a3825d004e 0x17e2b7852d0a3a 0x9c36e849f09f9 0x303c60b81a5058e) (w 0x303e16581751822 0x2da6001800916d1 0x1baa607c52d181d 0x1bc2608c113022e))) (q (q (w 0x8245e84c158222 0x100c6074bd18b2a 0x15f402f85b7069e 0x183c30882990afe) (w 0xd0c314405f8c1a 0x303e0fd82348533 0x142a60bc00d0029 0x130424f864d004e)) (q (w 0xb1c36e88d50806 0x16cc12989fd059a 0xa6402f86270b62 0xa66003869280bf) (w 0x189e02f86290695 0x220a314c3190699 0x19444449fd8022 0x30760328c0e9833)))))) (q (q (q (q (q (w 0xb7c134829f0559 0xa7e104859503f6 0x44c3858c0b0e11 0x16540fd8027053e) (w 0x67c51986e0853f 0x62c32684c9069a 0x1af441687050632 0x8ec306829f17e6)) (q (w 0x2fec129825d04b2 0x21ec3138611004e 0x67c609429f80be 0x1bc40c58319069a) (w 0x1e5435685d111c2 0x94c12e8259053e 0x17c43d86270c22 0x17940fd8c0c80bf))) (q (q (w 0x20143c388070b2a 0x1834307805f1002 0x17e308802717f6 0x201c14fc5951815) (w 0x21ee0138801100a 0x82c605c0270c81 0x1fc424880bc9827 0x1f7c2a18b3d06f6)) (q (w 0x304c2cd859517f2 0x3072609c64d0bca 0x1cb460fc5950412 0x1cba610c82b0d82) (w 0x304c41686c3183e 0x97411d851d1842 0x1e4c14f87949827 0x82c43d8c130f1e)))) (q (q (q (w 0x189c0138bfb00be 0x17e308860f0c1a 0xfc214fc4210b6d 0x6841a745018a02) (w 0xb6e0fd82da8c4f 0x156a43dc4611131 0x249a0f5c53303d6 0x19022adc59b00d6)) (q (w 0x91448b4c138b32 0x30961968b9a9847 0xb6a613c3331735 0xec0b34c29821e) (w 0x20f43d541678086 0x16543ef4c2b9362 0x9441a74c2d8b36 0x27660e989d8985f))) (q (q (w 0x19da618c4c102ad 0xbf45094c33899a 0x5bc08d88aa85fb 0x2a362068a8c9427) (w 0x19ea61ac50912ed 0x28c261bc4d1099a 0x13446194a318936 0x14441ce86029867)) (q (w 0x5c0ee4c398936 0x6ea00bc231046a 0xbe432b41bb8822 0x30ee24c850c85f3) (w 0x5a330c1190cc1 0x15ea00bc6590cc6 0x2c2428643d587aa 0x198e08d89c28af7))))) (q (q (q (q (w 0x1d4a2bdc57b0679 0x17d419e4c3d8786 0xf0c1fe45f58c46 0xe4a620c06f187f) (w 0x7ec53943938192 0x7ec3204a7385ee 0x311608786fa9887 0x302a4a4c5891291)) (q (w 0x7ec4494c4783f6 0x2e5a624c2f70c92 0x33c3434c4b898e 0xc5c18d87468d0f) (w 0x181e5b78606989b 0xb6a348c6450d21 0x7ec5c642db85f6 0x191c27a8a78971b))) (q (q (w 0x29e630987e889eb 0x414080801b12d9 0xcfa00dc2950536 0x19545c8429b8caa) (w 0x2e462c887ee92db 0x2f8a543c19f150d 0x1d1a627c175033e 0x91c3e44c51863a)) (q (w 0x19240fd8af098a7 0xde2578c18505ee 0xf962da893907ca 0x2e3a62ac25d053d) (w 0x1ac11c4b8f83f6 0x314618c8c5098af 0x1e121f2c45f07c9 0x2de2624c7f91892)))) (q (q (q (w 0x22a437d811b0232 0x5d40c6887701ae 0x27fc19e86b50dae 0x19540fd86a1048a) (w 0x1dac3fb878505ee 0x1a863fc8c490e3e 0x29e2449c6551125 0x614013857b098e)) (q (w 0x195417b87f70e3e 0x29e63fc878503f6 0x47c624c1971151 0x131c26a87e90df6) (w 0x1c40208b7898b3 0x65445481710d6a 0x7ec62c857b02ea 0x1e1417b8655004e))) (q (q (w 0x1fe453c8ab701ae 0x1a8415f86d7056e 0x30e461b457b8fee 0x1f24310821b0cae) (w 0x179417b865512ea 0x1d143f587b5030a 0x1fd43fb8785004e 0x1c7c62c89748e8b)) (q (w 0x15ec3fa8bcb0e8a 0xafc15e82bb0dae 0x1fe417b87f70d42 0xd94337457b8f0a) (w 0x1a862118b5a8cdf 0x1a2a3a2c6551159 0x145c4a44a799866 0x15ee2bd879e96b7))))))) (q (q (q (q (q (q (w 0x18343fa81fb13e5 0x31662f287f49873 0x1f5a62dc0d11155 0x1fd262ec6410b36) (w 0x9c61c4c5f93e6 0x1e142ca87f70caa 0x157c21285b69873 0x56c23485e0884b)) (q (w 0x1e7c61c87f098c3 0xab22bdc76b0af6 0x304a61cc28f052a 0x1a45cc4c639102) (w 0x73c00d82aa98cb 0x30bc3a3401b851e 0x15ec16382cb189a 0xd4412b8c4c98cf))) (q (q (w 0x319e2bd8c67069a 0xb2c3a38c51185d 0x3142634c57b058e 0x31a41a6835104ae) (w 0x17b441b4c518af6 0x131c4034c698bd2 0x1c444034c6b9076 0x1c443a54c6d9076)) (q (w 0x31c60658b9298df 0xd561aa835908f1 0x1902451c2451145 0x11bc2564c73984a) (w 0x19b41834c758a1a 0x19b620a8834860f 0x200a63bcb1f1051 0x16243f04c798b12)))) (q (q (q (w 0x102435f4c7b8b26 0x1772512ca250d66 0x24b440145dd89aa 0x131c20587d898fb) (w 0x1b3263fc50d0a22 0x2012640c6d10656 0x2fe43204c83946a 0x321e2bf85b4990b)) (q (w 0x1d3a644c2130469 0x297a645c25504b6 0x2f2646c7050992 0x31d43204c8f86f6) (w 0x27f640b89fc98eb 0x144252ac24714a9 0x28942874c91944a 0x32562608a5a9927))) (q (q (w 0x1f82632c24518c9 0x22da64bc59b0b1e 0x140264cc6690656 0x1ada64dc06b0772) (w 0x1cc264ec6c5098e 0x13245034b5f96be 0x1cac4018829193f 0x133c33d4ca18e0e)) (q (w 0x17ec1a04ca389a6 0x329608b8c748bf7 0x8be16e822f1159 0x17b438442dd822e) (w 0x1f6408986f8994f 0x32ae0f08b7c9953 0xb7632082f705b9 0x180a656ca3f0de1))))) (q (q (q (q (w 0x1af2293c5270a46 0xd742a14caf9112 0x44463a4cb186c6 0x1fda659c8050e12) (w 0x12443884c5f98be 0x20042488c8c996b 0x4460b4c8d905a 0x13543844c17800e)) (q (w 0xf9c0518b62996f 0x32ee2018b249973 0x136626c80c102a5 0x307a65ec0bf0201) (w 0x7dc5be4cbf848a 0x300e0e08c029983 0x105a661c1f50565 0xe5c26286750cfe))) (q (q (w 0x11d423b850d089e 0x124442c852706aa 0x20ec2638ca486ab 0x26044164397900e) (w 0x113e2f287e2882f 0x141223bc2cf1655 0x25aa293c2c904e2 0x192416e467584fa)) (q (w 0x18bc11742dd865a 0x19fe65c8156845f 0x1a92595c32b0c81 0x209265cc18d032a) (w 0x31643fb44e789ce 0x3443424c5998d2 0x1f7c2b887e081a3 0x1c008869a998b)))) (q (q (q (w 0x17b44114cc7801a 0x1bea498c9310fde 0xcac19f4ca7994e 0x1cbc2f387269993) (w 0x333608d81689997 0x3400380110d31 0x33460c686f8999f 0x1fec3a487b91175)) (q (w 0x20bc26388008e93 0xc9411381529177 0x2f662f68bd899a7 0x1e82661ccc30211) (w 0x222c3204cd59726 0x33662f38c1299af 0x29f266dc17b0de5 0x13243794a7d8412))) (q (q (w 0x337e1348a7c99bb 0x22da670c2290b65 0x2e543f34ce3824a 0x255e4ab834a99cb) (w 0x339e0bd81830d49 0x33a618e831911a9 0x23825f2cbe50e55 0x201a675cbf3171e)) (q (w 0x20b441d870b159a 0x2e2c3974ced8f2a 0x33be3ca883b0e16 0x14445d28a3f174d) (w 0x1944323883499e3 0x1e0c44487de99e7 0x13c6278873099eb 0x33de3c882091051)))))) (q (q (q (q (q (w 0x141267ccc590c81 0x2c62570c0df15c2 0x29443534cfb8352 0x30843c94a5199ce) (w 0x1ac38a4c218bca 0x17ac40f4cfd8f06 0x1f8412486b299ff 0x340e10580869a03)) (q (w 0x1902682c409050d 0x1ac11b4d07992e 0x1f9c5c686f89a13 0x311662287849a17) (w 0x1b0a686c5951729 0x163c34c4d0f983e 0x30be1858c2e9a23 0x31d2689cc8d0fe1))) (q (q (w 0x1c2a60acca5182a 0x190460a85e90992 0x31d64378a02982b 0xd2a564c1831591) (w 0x340c01c4d1584a6 0x1b8c0c987aa9a07 0x6140bf86d09a2f 0x6140c986c89a33)) (q (w 0x34003874a9a37 0x28a43854d1d8022 0x5ec3634a29900e 0x61c3754d1f82fe) (w 0x6aa68fcd1f0d92 0x34861a6834b04ba 0x1fca667c813199d 0x2082691c7d715d2)))) (q (q (q (w 0x349657484ff06fa 0x349e36a849f0fc9 0x3472650c6311941 0x3414c4d1d8ffa) (w 0x34a624f87948533 0x1a8a695c49f11a9 0x349c20586c3093e 0x189a696c50d0a1e)) (q (w 0x64435a462784a2 0x1ae460b4d2f8dae 0x1b1c0c886a49a63 0x61c6634c1b9836) (w 0xc743134d338dba 0x17a41cb88d88c4f 0x20ea1cbc46d0c6a 0x1b3a69ac6e9093e))) (q (q (w 0x13543854d299a52 0x1be426a87e69a6f 0x14342638ba49a73 0x13543834d3b8a22) (w 0x131c69a4d3d906a 0x124c3fc4d3f9a5a 0x9746674d418dd2 0x34dc41d4d4384a2)) (q (w 0x34fe69f8d3a9a6f 0x16d2689c5951a25 0x69c1a84bd397a6 0x200a6a3c2571a8b) (w 0x10244264d49963e 0x352e286850f1a4e 0x1b225f1c8e917c5 0x22ba6a6c1830322))))) (q (q (q (q (w 0x1c443af48af8596 0x17a43f44d4f9a3a 0x2b343f84d51900e 0x236467685e90df6) (w 0x1be2566cd51119e 0x1ba26a9c6d5030e 0x32740c886d9098e 0x35565b78a250a16)) (q (w 0x16d26abcb9513f9 0x356611488e9149e 0x356e3f985e91065 0x357637181870e0d) (w 0x34cc36e81870e01 0x259e26389669a67 0x139e36184e70fed 0x33163f38cc50c49))) (q (q (w 0x5440ab84670189 0x11b43098c5888cf 0x9441298a249abf 0x358e61686409ac3) (w 0x2f826b2cd5f184e 0x206c3a74be18636 0x69c12883489acf 0x13fc1bd84949ad3)) (q (w 0x2c660d38b18892b 0x35ae28e849517f1 0x309c58c8d6d8c82 0x19042ca87049adf) (w 0x19026b7cc271ade 0x16543944d71984e 0x100c6b78d711ae7 0x184c26a8d651abe)))) (q (q (q (w 0x14446138d5f112e 0x1c145f08bf29adf 0x19042ca8d6b04ba 0x100c44b8c270c26) (w 0x357c16384d50a22 0x35966138d651ade 0x184c3968d731729 0x35943978d6b984e)) (q (w 0x35be46d86409acb 0x35940bf8d7308da 0x35ce2868d65984e 0x168630f85a10c05) (w 0x15c44bb824305f1 0x17642ed867b0e52 0x142c20684110b42 0x236c3978af90e56))) (q (q (w 0x1c6438787230e2a 0x35340bf886f0d4e 0x35946b981751a3e 0x20e217cc0f108da) (w 0x1f9a206c5ed0c26 0x165441745a1943a 0xbe420686410c3f 0xc5c68e42f9984e)) (q (w 0x309c1cb4d658636 0x1f626b9c17f05f2 0x29e42ac4d75946a 0x180c0168511073a) (w 0x31f464e402d82fe 0xe5a2acc61b098e 0x5fc613861b1abe 0x29e618f8b14872f)))))))) (q (q (q (q (q (q (q (w 0x11b46b9860d18b1 0x337c4174b158926 0x209c40481e1055a 0xb2c2f78797081a) (w 0x73c6558930881b 0x2c54165840d0c1a 0xe5e2368c27072e 0x185441c86171905)) (q (w 0xe5c2f6849302fe 0x35d21cbc3970c22 0x309c17c85a1143a 0x10361cb849302fe) (w 0x20044168ac906a9 0x16862ca858f105e 0xfa42d083971ae1 0x124c0bf82f9081a))) (q (q (w 0x349217cc397019a 0xbe2206c49302fe 0x183c17c4b158c1a 0x1f645c987e298fb) (w 0x124c6138c7d143a 0x31f658a8397019a 0x20b424a808106a9 0x100c28e8bf91002)) (q (w 0x167432085110b2a 0xfa4066849302fe 0xd5661383970c1e 0x2c5417c8c7d112e) (w 0x277a17cc397184e 0x185417c4495803e 0xbe630b82f8962b 0x31f63ff8a9d104d)))) (q (q (q (w 0x1654400824d1055 0x9344184c838c82 0xbe46414cdf9006 0x3342498c27162a) (w 0x168432042f9872e 0x5fc6138613143a 0x16861cb80cd0926 0x7dc0f8897d1a0d)) (q (w 0xb2c0e681cf16fa 0x14442018d6c962b 0xd441a58327034e 0x73c249817f04b2) (w 0x168458a82cb039a 0x225c613839705f2 0x183417cc397184e 0x16841aa8d628b43))) (q (q (w 0x225c613839705f2 0x185417cc397184e 0xd5430b8c8286ab 0xe5c0668493184e) (w 0xc6c37d40cd85f2 0x1e141298b8d0696 0x248a17cc7470ff2 0xd5615984890052)) (q (w 0x2ecc11d8c4d0695 0x1fc43f98409170e 0x2ba21cbc7f90fae 0x16863eb87f316de) (w 0x2e1a44bc415170d 0x319a58ac4150492 0x95c0d54bb3834e 0x73c193834d0696))))) (q (q (q (q (w 0x2b5c3f84c67839a 0x1e143eb8117098e 0x5623ebc7e90ff2 0x320e18d834b0446) (w 0x94404a82270695 0x320e64181aa9a0f 0x34743af8b3711c1 0x34964748d4a966f)) (q (w 0x154116834702b5 0x34fc5964d5f8636 0x56c0d38a250a22 0x34d427a8b2c9adb) (w 0x2fcc1dc8b369ae7 0x31fa59bcd1d17ea 0x34fc64e8809165a 0x13940ac4c7f9a5a))) (q (q (w 0x23a45198cec9a7f 0x35de08b8aa09467 0x35da6bcc17f1465 0x34743af88e1098e) (w 0x1f9c6938d749af7 0xc6c18b8b369aeb 0x35d42ad823b0692 0xab40ed8c7f034e)) (q (w 0x35a618d8d689aeb 0x35f60bf80f118fd 0x6ac493831b0ee1 0x12223b8cad109b6) (w 0x35d45194d7f8a7e 0x28ca6bac17f01e2 0xaa463f8bbf1632 0xd2a6c0c17f01e2)))) (q (q (q (w 0x35b26c1c25319c2 0x360c692831b00aa 0xddc231845f0e9e 0x23ac1c1853f094e) (w 0x36041598489090a 0x9e42e685cf14f6 0x1f5c0788d7504e2 0x1f5e0bf80cd0c26)) (q (w 0x29ee15384810a95 0xde4243853f1135 0x75457b8253094e 0x9445f08a329137) (w 0x5fc0788c7f166e 0x2f8623085d2966f 0x1f5c692c2c7166d 0x9c459b47d78c26))) (q (q (w 0x34943eb861314ba 0x351c63f47d78c26 0x35146334d2598ce 0xb2c6924d4584ae) (w 0x184c0bf80f10fae 0x126424e89a68faf 0x29f4256850d013e 0x5fc27d84f50796)) (q (w 0x1fc41e5c117098e 0x1fa43fc87eb0f0a 0x19b26a3c5b91a4b 0x14442868c9d0ab2) (w 0x1e5c08b88088ab3 0x20b458a86c28cdb 0x35b669a849f109a 0x35d60bf80f10ab2)))))) (q (q (q (q (q (w 0x238428fc51f0795 0x1d3c68e8bf30ebe 0x36046b48a329b03 0x261c06182a09b0b) (w 0x16bc59e83630b8a 0x2cf2061c3170696 0xa8612985af0a52 0xc6c6b284f50ebd)) (q (w 0x100c06182a10696 0x21442e58a968187 0x30c1d5893f167a 0xe1c50c88bf1af2) (w 0x3c452e82ad0a62 0x3343098d4702fe 0x360a061c7d7184e 0x27bc6ba85e30ac6))) (q (q (w 0x9c415485cd1b02 0x3346a385b90186 0x30e30987d7184e 0x225445e83db0b69) (w 0xd8e210825d0543 0xd342e2c3171775 0x28cc5ddcd69034e 0x29741568531117e)) (q (w 0x28ce07280ed02fe 0x30c51982711b09 0x1f5c6a385b902fe 0x30e61380cd0c26) (w 0x20ca519c3ab1209 0x1444496885d0bce 0x213434886c29b03 0x3c469a849f165a)))) (q (q (q (w 0x36162e78a148d23 0x36140f285cf13b9 0x121a6c3c2af0566 0x30c6c34d898732) (w 0x184c0668c271a8e 0x15cc48240c38fae 0x2a5c2458b5d06c6 0xe1c4f785490b96)) (q (w 0x3b406182a702fe 0x16e430987d71a4a 0x261a2a4cc27019a 0x10b421b8d7b03aa) (w 0x1184541457386c2 0x24142b985d30906 0x1d7c27a8d1c96bb 0x100c6b988589a8f))) (q (q (w 0x174c44c8373128a 0x158c62a8b5d0902 0xb1c0bf80f10bc6 0x2d76152851b01da) (w 0x2d8e5b183d71a7d 0x56469fc3df09c9 0x1545b184010082 0xc6c2e983610392)) (q (w 0x24fc6a38899018a 0x3c44828d790806 0x19e41e54b6382fe 0x1d7c68e8bf311c2) (w 0x1540ac4d47801a 0x72450d80558636 0x11a4232893f1a8e 0x12042e9852f1132))))) (q (q (q (q (w 0x16e46928b6306ba 0x69c553452f984e 0x238428f8d469133 0x22643af8d1d17e6) (w 0x146c5ae8d790a5e 0x349407680e50a92 0x16e40668c27054a 0x1f5c06182c70c26)) (q (w 0x1fe45b78a348a3f 0x14be0bf80f10fd2 0xd8c2b98a190569 0x152650a8d85070e) (w 0x27741c485731431 0x25121c4c2b51186 0x122c25383730d1e 0x31541c485cf090a))) (q (q (w 0x3c42f185490a26 0x14bc28f87d702fe 0x33430980c3058e 0x155c2e588608713) (w 0x14c450a8387117e 0x357c02380548a93 0x1563488558808f 0x15ce3c685e70f29)) (q (w 0x129a2e5c6131ae9 0x25cc0398b691086 0x1a4615a88c30006 0x1d3c421c8991369) (w 0x121424584a706ee 0x121a2abc5570b9e 0x7fe01b81ff0762 0x7fc03780510129)))) (q (q (q (w 0x155c34841ff91d6 0x14bc1c485490b96 0x3340bf80f10a3e 0x30c16387d70c26) (w 0x22d41e5874a8187 0xe2633c869f0e6e 0x100c1f98b250905 0x32ec482451f8a7a)) (q (w 0x131c3c3452f8906 0x12ce45d84b30f2e 0x12cc28686251a69 0x14bc1fa85b50ade) (w 0x9a42e7851f009a 0x5140fb856114ce 0xd2c4be82ef0296 0x309c12c85e306a2))) (q (q (w 0xb2c6a28c6703a2 0xe2402a81cd041a 0x309c69280ed01ca 0x184c2dc80cd02fe) (w 0x30c1658d450fae 0x25f42e5405581e2 0x15415981f703e2 0xb2c0e680f11a8a)) (q (w 0x3b40e140558186 0x185402a40c381ca 0x6ac18b8ba880ab 0x5160e98ad104c6) (w 0x1d0c34f820918ad 0x1c120a5cc2d0e6e 0x20bc3ef882917be 0x1a7c5c5869a841b))))))) (q (q (q (q (q (q (w 0x20da1c4c737116a 0x127c5968b070b76 0x23a42868d291a6a 0x3c46138c7f1632) (w 0x131c68e44b382fe 0x11ac2b187410ebe 0x100c260890506fe 0x3cc288850d016e)) (q (w 0x2c7441b451f8196 0x1d7c6ab88d48a5f 0x20dc2f58a1c8aaf 0x3c424f8d271096) (w 0x17942f388228b77 0x19e642185568b97 0x14be24f852f1095 0x1cea348cc5918b9))) (q (q (w 0xd2c1a881ab0636 0x136c493823b1526 0x1d06677882c8e77 0x14343ebccb71071) (w 0x35c43a0849f0bca 0x3940a5873b1632 0x3c46138c2d0d22 0x52e02a80cd02fe)) (q (w 0x1ad45e5802d0a19 0x1fac3fb8b6f18b2 0x5fc07887f90f6a 0x2f4c18d85c4805b) (w 0x16bc2d5834b06a2 0xe1c59e88bf120a 0x334078802d01ca 0x9402a851d0196)))) (q (q (q (w 0xfe22d5c59d0a62 0x14fc114895d077a 0x97462a85b50696 0x18640a585ab0842) (w 0x52e01281db00aa 0x51464887711a55 0x20c22e2c17f01e2 0x14442f28d390812)) (q (w 0x24ec6b887411a96 0x205c2f28a1c8e77 0x33ba3b8c81b0fb6 0x836106873b093e) (w 0x3942e287711776 0x5fc0788c27072e 0x940ed8055019a 0x28cc59e40259276))) (q (q (w 0xe5e6138cf9070e 0x120c1d584b71179 0xe1c59e88bf0732 0x24ec012861919f2) (w 0xab452e85310296 0x9602a851d184e 0x100c2358a0d0b69 0x155c28880b704a6)) (q (w 0x52e2ef80cb01e6 0x52c693850307dd 0x14ac48a854b06f6 0x1304078854515ee) (w 0x24e425d84828a07 0x8ac2b183a502b2 0x94c0ea892f0b6e 0x13545d383a58636))))) (q (q (q (q (w 0x144405b8403174a 0x140c2dd80f30aae 0x2cdc26d8d2d0982 0x3c46138c2d0d22) (w 0x147406580cd02fe 0xa9c16382b700aa 0x27bc0164503804a 0xe92016c51d0a62)) (q (w 0x144405b84c10806 0xd3c0d580f30a1a 0x754129892f0452 0x5fc0788c270aae) (w 0xb45fc8cf90a5e 0x3c461385030c32 0xadc02a80cb019a 0x167401282a7058e))) (q (q (w 0x1434260814a816f 0x1d020a5c17f184e 0x52c24f84511132 0x2454571854b0a56) (w 0x52e616851d0a8a 0x22646b885cb0e81 0x30b4348814b0aae 0x165467c414b984e)) (q (w 0x2752281c7f1074b 0x158c53f837f1272 0x315430c850313de 0x309c05b825d0296) (w 0xadc02a851d019a 0x2de01282a7058e 0x1b0a0a5c0f11ad9 0x14446c0885d0bce)))) (q (q (q (w 0x32441cb85c58c82 0x309c67c80ed0296 0xe5e49d851d02fe 0x309c39d88990aad) (w 0x226469b473b9276 0x213440d8451163e 0x3c439d849f1a4e 0x17ac41b445182fe)) (q (w 0xfec00e80948e77 0x1bc02888590806 0x94444c83890786 0x24ec61385570cf2) (w 0x20b44c08b5a80a3 0x127c426884b106e 0x11444f780511a6a 0xe5c28180e501da))) (q (q (w 0x9416382a7016e 0x5fc0788c270a3a 0x2c72012c055019a 0x14642588370b32) (w 0x49c1f883b5097d 0x152c0e0837b0902 0x1ab205bc0ab122a 0x16ec288840b195e)) (q (w 0x33d469684c1016e 0x12cc34884db01da 0x5fc0788c27185a 0x147415482a5019a) (w 0x49c25f40b780aa 0x12040e0853d072f 0x100c482835d06fe 0x2ac28685110982)))))) (q (q (q (q (q (w 0x12ce2f286c288a3 0x33e4076852f08a1 0x2dc016861917f2 0x309c2ce8d2104ba) (w 0x32c066817f01e2 0x2ea411d81d7054a 0x2ac13d82a91872 0x3c410640b780aa)) (q (w 0x30fc6bc420d82fe 0x69c0768389041a 0x514281808f0112 0x30e45d4834d016e) (w 0x2ac15282a904f6 0x3340788c27004a 0x102c360402580aa 0x25a45d440ab8fc6))) (q (q (w 0x76c1578c27051e 0x2de26d8c2d0566 0x129c6c183770e9d 0x12242428af70a7e) (w 0xbe4002843f03ca 0x3346be80b704f6 0xacc157826901e2 0x2de02a851d004a)) (q (w 0xf0c45e85af1679 0x1152106c1e316f2 0x140c10681e515ca 0x75c147826f1752) (w 0x28540f2420d8a3a 0x9ec17c8005087e 0x9a41598619041a 0x14fc2d942a5855e)))) (q (q (q (w 0x2cc11481e50912 0x9ec17c8327000a 0x97458c834b051e 0xacc13482a5016e) (w 0x1540128c27055e 0x115c4c340b7819a 0xe1c45f8a19090e 0xa964778531142a)) (q (w 0x1fc43fb8d0d0fe9 0x27bc4dd42a98ff2 0xfcc25f42f98a3a 0x248c28985b70c32) (w 0xdcc3a7825305f2 0xe8c253845f06ee 0x2bc0598489090a 0x2c8415a80050016))) (q (q (w 0x122429f85b685f3 0x226c1b984350852 0xa94616855704a6 0x2bdc47780f1184e) (w 0x1a3c34143898a3a 0x1224242853f0916 0x309c2ab889b086a 0xe24477851d01e2)) (q (w 0x10fc0ff43f38c32 0x30b45f98421142a 0xe2412e83f30b2a 0xb1c17c81e30c32) (w 0x115c50741ff81e2 0xa44e38253090e 0x2fe40f285130aae 0xaa417c88ef03fe))))) (q (q (q (q (w 0x9461380b7058e 0x3c40bf80cd00aa 0x1fdc5ca87f4816f 0x2e3438541ff8ff2) (w 0x1712154c7951076 0x1c443f44389908a 0x341a1f9c7f916de 0xddc1b9874f084e)) (q (w 0x121400e889d094e 0x2c059807f0912 0x20c203fc2af04f6 0x34e2213c835172a) (w 0x10a628685110812 0x8dc0358d0b19f9 0xd2c0d3823b184e 0xabc134828f069a))) (q (q (w 0x34da0a2c2c7028a 0x8de2868429084e 0x3242228cce50fc5 0x52e0bf80b70296) (w 0x76c0f1814500fd 0x2dc49d85a10566 0x5fc0668055004a 0x127c69b414581e2)) (q (w 0x155c44c8d4b046e 0x5fc6138145058e 0x2dc49d805501e2 0x2ecc37d41458296) (w 0x2c5428686b509aa 0x1fe43f88b6f0fe6 0xe1c45f8d888297 0x14742988145046f)))) (q (q (q (w 0x15401280b70296 0x516078817f019a 0x1b0c4168b151065 0x172c320414b9076) (w 0x154613814b0a5f 0x14f60a280b71276 0x14fe3cb8209105d 0xd340d3852f0551)) (q (w 0x794002827b051e 0x24ec15782b304d2 0x14342978d368b43 0x43c358882c8a5f) (w 0x34a469a849f160e 0xb1c2ab88990a5e 0x24ec0a2853d0b42 0x3c46138025016e))) (q (q (w 0x22f2012c05502fe 0xeac54b810b187a 0x22fc59e839910c2 0x2de5df8531070e) (w 0x20ca0a2cc6f1169 0x2094416841716b6 0x2de2297c83b106e 0x8da29ecb2103c6)) (q (w 0xa428c42378a62 0x32aa2d0c7bd1642 0x2cbc28845b3839e 0x2df40fb825902fe) (w 0x15401281cf0596 0x1ab42b88c008b77 0x1af435f86c10d8a 0x309c6a283888d07))))))))) (q (q (q (q (q (q (q (q (w 0x16cc2dd817f01e2 0xe2601282cb00aa 0x16cc1c4849f00a1 0x3c461380250596) (w 0x2c644da402580aa 0x14630b8c7f0c2e 0xb1c2ab884318fd 0x185c0bf8c2700a2)) (q (w 0x146078802500aa 0xb41c4c2a70b55 0x32c02a859d019a 0x185c1b181fe805b) (w 0xa9468a87468b57 0xabc159826d05c2 0x7fc15289ee8b77 0x309c02885ab005a))) (q (q (w 0x9402a851d019a 0xd8c1c482a48b57 0x165461687f113de 0x33428e86170b56) (w 0x34721c4c02500aa 0x9b46a745ab8e22 0x147a348ca5d14ae 0x7fc0bf867901da)) (q (w 0x1542ef8c27019a 0x172c39d88248a3f 0x14661680508bbf 0x147c28982530b6d) (w 0xadc16381ff0aae 0x185c28886910806 0x309c1c4805117f2 0x9402a80cd02fe)))) (q (q (q (w 0x7fe30b89b480a3 0x150a1c4c4510fc9 0x109c41944518a56 0x325c1c48ae9084f) (w 0x5fc02a8051184e 0x185c05b83f28a3f 0x8dc1f946798a3a 0x19e4348c51d0c2e)) (q (w 0x3340bf80f10a3e 0x147e028802500aa 0x217435f8b571509 0x177c320473b8d86) (w 0x147c3dac8450ee3 0x14602a8c2700a2 0xd2c0e781e11701 0xa7a28fc2cb04b2))) (q (q (w 0x147c2ef8d63132e 0xd2c1a8830d0356 0xb2c0e78c2704b2 0xe2420484268357) (w 0xe262f28832853f 0x113c3f247eb9062 0x10a621487ea889f 0xc342148a1d10d1)) (q (w 0x309c64882570696 0x27bc30b83f28853 0xb2c0f0851d0852 0x210e2f588208853) (w 0x33461384290f69 0x15401280510356 0x31fa028c0f102fe 0x31fa0d5c6171632))))) (q (q (q (q (w 0x6ac16385571132 0x5fc6938c9f160e 0x16540788617165a 0x121a0d5c49f105a) (w 0x6ac1c38363005a 0x3c4613861716de 0x154028848b004a 0x177c6098824805b)) (q (w 0x154613802d0357 0x2cb2016c051093e 0x34d458f84c70c2e 0x3c44198d270853) (w 0x14424f802502fe 0x116c57a485d805a 0x121a22dc387152e 0x2dbc33c8869870e))) (q (q (w 0x1540bf80f110ba 0x334028848b004a 0x309c01687b5005a 0x177c609402d80aa) (w 0x3c4613851f1096 0x19e6016805100aa 0x1f9442ec51d13dd 0x7845b788330852)) (q (w 0x127c01686790f6a 0x309c02a802500a2 0x3452012c17f01e2 0x3074361402d863a) (w 0x165453c823b00a3 0x105c4168a290696 0x180a02acce90f2a 0x130431585d51842)))) (q (q (q (w 0x29e411d85ad0a1a 0x17c2a68d210696 0x7640038a008853 0xc645c085d5801a) (w 0x147c01680550852 0x15602f852b0c1e 0x15fc1298b3110b1 0x326c402442991aa)) (q (w 0x30b42f2844f1056 0x27bc28146798c12 0x152c1bd84290cf2 0x15415b82c7054e) (w 0x183428f851d184e 0x15602f854d0c1e 0x16b4315800f09c5 0x2ea41498b791a42))) (q (q (w 0x1d3c0f1831904de 0x14ac01682af0566 0x16d2214c05f0abe 0x23542bf82530d1e) (w 0x27f422b889a913b 0x152c243848911de 0x18241bd8c590bca 0xa9233cc51d0cf2)) (q (w 0x1822152c9ef06c6 0x227433c82a518b2 0x15421482b7058e 0x147c307805f0a9a) (w 0x17a02ac60d0a3a 0x2ea4149862b0b5a 0x177c64242938632 0x183461380550853)))))) (q (q (q (q (q (w 0x3c40bf80cd004a 0x343a02ac0250c22 0x34841a58a790476 0x113c1bd83ea8b5b) (w 0x29ec3208483152e 0x349c1bd8c9a8cf3 0x100c33c82a5090e 0x23542bf82530b6a)) (q (w 0x33a459685ad058e 0x122c613851f0c1e 0x1474416859516de 0x157457982828b5b) (w 0x197c1b286890d2a 0x145c2b68569079e 0x20dc2d6884b0bbe 0x186c69484170c1a))) (q (q (w 0x1f3c5b7848b0b3a 0x184441685951032 0x15424c849d093e 0x348a02ac02501e2) (w 0x3414385428382fe 0xf3e3f28833100e 0x121424483a3094d 0x1e5455f878c8747)) (q (w 0x157630680248a2f 0x28722b4c409089d 0x14422b6c7e10fd6 0x325c2b686410ad2) (w 0x157402a817f184e 0x16cc05b8cf88ad3 0x15b628e893b184e 0x15b416582a7177d)))) (q (q (q (w 0x157402a85690a3a 0x161422c862a8ad3 0x276c22481d30632 0x15b60598b7304f6) (w 0x16160e9831916fd 0x1fc0578c8315a1 0x117c2c2827b0e9e 0xddc1b9846108c6)) (q (w 0xabc2d984850746 0x15b203fc2b303c6 0x3c4157807f0c1e 0x9414185690aba) (w 0x1f8a03fc0cd00aa 0x22641e78ca113e6 0x2fd43188cce8507 0x325c613828288c3))) (q (q (w 0xb1c30784611922 0x1540bf807f0596 0x140a03fc0250aba 0xa0e28e8c27046e) (w 0x1574066856900fe 0x2c3c596407f80aa 0x10243078d2700d6 0x3c44268d27105a)) (q (w 0x2dba230c49f1276 0x14742d98283016e 0x2dbc05b82368507 0x1fc23082830596) (w 0x9406680f10a3a 0x1dc203fc55d00aa 0x15442280cd984e 0x1e1a02ac07f0aba))))) (q (q (q (q (w 0x184402a407f8ba2 0xb2c4374025804a 0x21ba02acb1915f2 0x2b02141c34d1a8a) (w 0x226447144618bce 0x25f2231c2c70596 0x140e0e682590ac2 0x1cc43888d6b0e41)) (q (w 0x1576012872f093e 0x347c6a680550d4d 0x94078855d02ea 0x13f40dd894880ab) (w 0x82428684d1099a 0x1c8c38c85b90e52 0x14c4395872f0e62 0x1cbc5ca87308377))) (q (q (w 0x30cc11f81c48abb 0x187420882c104ce 0x13f428686090bb6 0x1c9c2f3854f150a) (w 0x309c2ae872d0376 0x1cc4391870f0e32 0x1cac2c7872f093e 0x1a9c23182828377)) (q (w 0x6ec0ba8d1f1a9a 0x3c4012871500aa 0x27cc39640558c1a 0x1654613872f0377) (w 0x15602a80250e52 0x1cb211fc58f1729 0x1ca42ca8b950c2a 0x154398872f184e)))) (q (q (q (w 0x9602a8611004a 0x1e444148c190d7d 0x2e2c3524055984e 0x1b12141c92d0d5a) (w 0xc6c6674463925a 0x1ac4383455d954a 0x1e44414855d0eaa 0xc6c5f94569906a)) (q (w 0x1c122c2caa50adb 0x16b64178585147e 0x1b1403282491111 0x347a141c2830f2e) (w 0x1b6218bc6dd062e 0x97430986a31592 0x1a8c0d386c68ba3 0x17443718b151716))) (q (q (w 0x1746370834d0696 0x28d430ec6130db1 0x26d232fc0250dd2 0x1a2650186798c26) (w 0xc6c6b28a350ebd 0x197c34489b5154a 0x264c2e8465f8c26 0x1b3c37486e10412)) (q (w 0x7841568269184e 0x95c30985588ba3 0xc9c0d2835104b2 0x73c0e685d10d12) (w 0xc5a2e8c0250cbe 0xd4411086a31a8a 0x305a18bc175069a 0x60c67386b9154a))))))) (q (q (q (q (q (q (w 0x1d7c61a8b868cbf 0xbbc55285850aba 0xd341a882210476 0x2c4437d455d82ea) (w 0x309c193870b0a4e 0x197c12e855c8d13 0x5d41a683510442 0x1ad42f48b8e8abb)) (q (w 0x52c35e86ad01be 0x78412c82570566 0x88418b86890aba 0x5ec0c1834d06a2) (w 0xc5e01285d102ea 0x20045648cfb0d79 0x24ec30986e1105e 0xc5e01283170b2a))) (q (q (w 0x98a2aec2691719 0x2e2c38545d1844a 0xc9c1a44689905a 0x1a562f68cb28693) (w 0x1b8c372858f13e5 0x25d4384470f8dce 0x27cc37347198e16 0x309c37286e10b2a)) (q (w 0x1d562ca89f28e47 0xc6c5f989fd11aa 0x1c223f5caa51406 0x179428287930aba) (w 0x20e22aec64118b2 0x1432444c55d13e6 0x2f1c382489d9a6e 0x187c3c7882b105a)))) (q (q (q (w 0x222444e461f8b2a 0x1fac30f8a510fd6 0x94613872319f6 0x1b72444c3170b66) (w 0x1b1c6b481a71562 0x1b8458a8b8b0d46 0x227636786e90dc6 0x118a141cc270505)) (q (w 0x24ec11d80550aba 0x15a202acc270296 0x1541a585ad0506 0x309c012889d0fd6) (w 0x141462c8d7080ab 0xd441288327051e 0x24ec02a81a9069a 0x94444889d0fd6))) (q (q (w 0x15661383170b66 0x8ec4ba85090971 0x1c2c382870905de 0x13c41a683510e0e) (w 0x1fac02a817502f6 0x946138889113a 0x1b9a02ac3170b66 0x1ba437186e5047e)) (q (w 0x8dc684844e847f 0xd2a141cc5901be 0x82460f823b1332 0x327c6934317822e) (w 0x1a8c58c8363160e 0x1b8436c8b6f062e 0x14121b1cc270d9e 0xc5c62686b90e9e))))) (q (q (q (q (w 0x23843af84c7194a 0xc6c6b285950cbe 0x118e5528a030b0a 0x141425cc5cf0909) (w 0x3054403450981be 0xc5c3c2455d8922 0x15a63f886b50fd2 0x12442ae85951059)) (q (w 0x118c52885090ad2 0x184c281836319f6 0x1542458025184e 0xe9e06f83a686c7) (w 0x1c8a231c7550dc1 0x2b82284c363004a 0x2bdc2428035086a 0x1e122aec0df1602))) (q (q (w 0x1bec3fc8c450d62 0x1d042d6c4910fe2 0x142467d87eb0aba 0xd8c2d9851d0c32) (w 0xd8e02a848b184e 0x41a284cb611065 0x157613d80350522 0x1214082845d0149)) (q (w 0x1fe2052c0df0a0a 0x2c54351465f962a 0x1c8e37486e30dc2 0x1fc435a865f0fe5) (w 0x69401a8ae08cbf 0x10dc0f083a70706 0x2c0424282b3090e 0x1244391865f01be)))) (q (q (q (w 0x22721d3c48b0296 0x1541b183a71a8a 0x17cc3104741804a 0x333c46a85710c82) (w 0xbbc12b8bf30ebe 0x24ec5528a0306a2 0x1e523aacd690352 0x2942d6883b0d12)) (q (w 0x1d040d48755014b 0x122c0128c27074e 0x15721d3c36300aa 0x121c24283830166) (w 0x197c06f85051602 0x122c0a587230922 0x27cc372414b8b66 0x24ec61386e70abb))) (q (q (w 0x2942d987ea8b5b 0xe9c0a585ad0352 0x309c02a848b06c6 0x9242d24055804a) (w 0x1542052c54f082a 0x19ac32e83650aee 0x18242ec85db0586 0x179c2a78a8d150a)) (q (w 0x73412b83488297 0x26845be42c3839e 0x179c5c7434994ba 0x1b8436786e706c7) (w 0xd9602a80250dbe 0x23841d3c3631019 0xc6c46a874f0aa3 0x1aea2bbca030b0a)))))) (q (q (q (q (q (w 0x2084413881f162a 0x16962b882668b0b 0x16b652e82710aed 0x17663568b8f0d79) (w 0xacc06f8a590cbd 0x161612c81f10b0a 0x16b40d28bf906a2 0x95c2bb8a5c8b5b)) (q (w 0x15de0d28aa506a2 0x359c3a7855117e5 0x16b22a8ca5d04e2 0xd9402a8c270aee) (w 0x209c5c687028aef 0x287c15445ad8f1a 0x15dc52e82690b5a 0xaa602a8bf9184e))) (q (q (w 0xc9c5fc85850695 0x309c15481cf039a 0xaa62bb836500aa 0xd341a882210aa1) (w 0xaa40d482c30352 0xaa61b280550aee 0xaa402a8bf90199 0x3365ca86e680ab)) (q (w 0x95c39588970d4d 0xd44437823b16ce 0x1b240d28aa51406 0x1543948731004a) (w 0xaa64bb872a834b 0x1c7406f8d850a09 0x12bc32083b911b6 0x1ca430987211822)))) (q (q (q (w 0x16540d286eb09aa 0x943648c270e52 0x69602a87150e62 0x9436485b318e9) (w 0x2fb2161c055034a 0xb0c37584d505f6 0x1c5439881a50e5a 0xd8c39741a580aa)) (q (w 0x69439387150e52 0x27c4d3405580aa 0x29f40ef84ad076e 0x45c65284970936) (w 0x18742ca84c71592 0x1b841a786a302ea 0x1b6c61382531132 0x1b3c37486e70d92))) (q (q (w 0xb2c16386dd0636 0x16e40128055059a 0x1b7444c8722813f 0xb3404f82cb058e) (w 0x1b8204fc02500aa 0x9461380cd0b2a 0xb34374809f0dca 0x1b8204fc055004a)) (q (w 0x27c363810f0d62 0xb3436486cf0dd2 0x1b9202ac02500aa 0x309c373860d08c6) (w 0x15204fc055004a 0x2b6404f40cd8c1a 0x331a0d2c055063e 0x1c0418c81df84ae))))) (q (q (q (q (w 0x339c1a6835113c6 0x201a161c17502f6 0x1e5436183170c1e 0xd8e1668cfb105a) (w 0x1a542f684c91009 0x15a40d48c5086cb 0xf3a0d4cca706ca 0x183c0d480df046e)) (q (w 0xd8c49d851d059a 0x3341b1893b1ae2 0x309c02a81a5013e 0x309c1b18a808353) (w 0x27c06681a90bbe 0xc5c36041a980aa 0xc5e3c9882b100a 0x32343f880df0549))) (q (q (w 0x17943208595185a 0x309c67d860f062e 0x6a404f82cd034a 0xa9606680550a3a) (w 0x1414104810f139d 0x31643c9882b0e12 0xa9449d86410bca 0x27c16681a5184e)) (q (w 0x3212152c1a9019a 0x309c0d482a50b96 0x69402a82c3019a 0x6ea04fc09f059a) (w 0x1ca42ca872f0c1a 0x15604f8055184e 0xe9204fc0250dcd 0x147c43e882d0a0a)))) (q (q (q (w 0xb3430a881b14ae 0x76c11d8282819b 0x2fac15981a59672 0x206c6138c5901be) (w 0x15449d851d059a 0x185461380cd0a12 0x15204fc055013e 0x309c0d580cd8c2a)) (q (w 0x18542ae409f813e 0x15461386e10b2a 0x6920d4c025013e 0x37c5f582b314ae) (w 0x18d42f28c59102e 0xb3430a851d184e 0x35c402a809f0352 0x147c06f85ba834b))) (q (q (w 0x30b464687f119f6 0x185c0d285951276 0xb3402a8a410c2a 0x7f42a241a58352) (w 0x28e41a541ab83c2 0x121c15982e10052 0x124462f80df0a0a 0x2fe4474850d0916)) (q (w 0xb345208c270c2e 0x69406680550352 0x1c04663409f813e 0x1cec20a8d3c819b) (w 0x29420d2c50d0a22 0x6a404f82cd1482 0xc2c0ef41bb80aa 0x1c041a683510612)))))))) (q (q (q (q (q (q (w 0x5d40dd817b15b6 0x1540d482cd013e 0x10545268014813f 0x184402a41a98806) (w 0x37c6b7409f813e 0xb3452b872517d6 0x6ec58e87268377 0x1cb461387290b2a)) (q (w 0x15401286c90c2a 0x17943974025813e 0x1cac2c786410377 0x18543968c27004a) (w 0x1c7a012c09f00aa 0x1d3c15740558bda 0x34bc0c880eb0d72 0x235424f85e90a1a))) (q (q (w 0x1b743af84c70c82 0x2ebc1a6831b1aca 0x140c30980250336 0x1d3c1bb83a2813f) (w 0x3ac15782710b9e 0x360c2e78d7e83bf 0x3ac0ef82af0566 0xd342ca856c8507)) (q (w 0x940cd8baf013e 0x306c5f1409f8a06 0xa0c309809f054b 0xd3204fc0250a06) (w 0xa0e0cd8baf15f6 0x1e1c3ca819112cd 0x7ec36787970d5a 0x359a04fc613013e)))) (q (q (q (w 0x2fcc52e874f074e 0xd4418d825911c2 0xb0e0cd8baf069a 0xc5da813d07a5) (w 0xd54159843d03ca 0x27455b846d01d6 0x2f8c6c181de862f 0xc5c2f186130ac6)) (q (w 0x27c1618c1b17f2 0x7344bf41df804a 0xd8e24988ec862f 0x1bc43cb84d51511) (w 0x2314129834b0452 0x9c418b8ab703f6 0x77c01282c30c6e 0x306c31b8271062e))) (q (q (w 0x27e012809f0586 0x220c626859515a9 0x5b418d80eb17e6 0xa0c08f834d03f6) (w 0x77e0cd8bb7175e 0x77c62c861f0c81 0x27c012851f0c32 0x34dc2f287d68507)) (q (w 0x83421f827a8587 0x836236851f142a 0x30b469682c30c81 0x3ac15782b3041a) (w 0x18640ef8c1b0506 0x83604f80250a3e 0x1e5c37889910f29 0x834141c1fb0d9e))))) (q (q (q (q (w 0x147c30c81df1836 0xd220efc09f004a 0x66c5d7835104b2 0x34d426a8b06841b) (w 0xb0e60d8cf11a5a 0x83460d82830ee1 0x77c5fc809f004a 0x77e62188e0813f)) (q (w 0xd4453385cd0355 0x66c04f8ad103c2 0x28443c841ab804a 0x83636786ad0f2a) (w 0xa0e37184930fe5 0xc5e35284150e0d 0x15221a4c9771005 0x943098be301d6))) (q (q (w 0x3ac25c82ae86cb 0xd94648848b16de 0x6ac60d809f004a 0x1bc43a687908357) (w 0xe960fd87970d5a 0xe9e5128d550a21 0x26921dbc11b11a5 0x7ec36787910322)) (q (w 0x2dbc44085d90c82 0x2b440f882b301d6 0x2114012819b06a2 0x1e121e7c09f0356) (w 0xc5a1e9c6cf0926 0x20d2231c511147e 0x12b623186c509d6 0x13ae60d84b996de)))) (q (q (q (w 0x211441d8a1f104d 0x10f44f28b2c8a07 0x122c5838485085a 0x3ac281820d08c6) (w 0xf3c60d809f09d6 0x306c1d280250356 0x2b420d5c09f079e 0x66c5d783511552)) (q (w 0x8360d5809f004a 0x213424f80a50d45 0x118a1d2c5091096 0x105427e43cf9836) (w 0xf3c362883b106a 0xe1c69643cf9836 0x2dbc26a80eb090e 0xf3c2458d35160e))) (q (q (w 0x27c1068c1b004a 0x2134052868288c7 0x118c0d2852f1096 0x27c0d5820d1836) (w 0x46c5da8c02813f 0x23bc052c16d02e2 0xb0a0d2cbb701d6 0x39c60141ab846e)) (q (w 0x762052cab7014a 0x2941a88baf04ae 0x2960d08d690cc6 0x286a106cacd1581) (w 0x1d40b7813d149e 0x2f8c6ae820d1aa6 0x1bc2231c8e916de 0x7ec36787971746)))))) (q (q (q (q (q (w 0x2dbc309846388c6 0xc9c13882af01d6 0xd341a8825104ba 0x27c0528ab70342) (w 0x1b451b4271804a 0x300c0f1847e8a07 0x14160738ac288ff 0x14346ae820d1aa5)) (q (w 0x151a106cb6f11d2 0x1a4c2a685b31776 0x1a742eb8a850c06 0x2ecc1ae85ed0926) (w 0x70c34b81a51806 0x198c1ad8b190d32 0x1b2c0d08bb70a0a 0x14145db8663116a))) (q (q (w 0x9c4012809f0342 0x1a6c5e2869c8a13 0x1c32297c697116a 0x8fc28681870e32) (w 0x1e1a11fc8e916de 0x1e4c3ca86f1173a 0x140c11f81fb0f2e 0xc9c5d880eb0a5e)) (q (w 0xd44177825104ba 0x6845828505069a 0x9404f82710a12 0x1a6c17d852e813f) (w 0x258a11fc737116a 0x2b046a942719696 0xd2193c50d1aba 0xdac25281091986)))) (q (q (q (w 0x2ed460188eb06ce 0x5b40b88041156e 0x41201ac19f01ae 0xa441b3836b094a) (w 0x2ed460181a504f6 0x5b40b88041055e 0x6960cf8bb701ae 0xd341a8801b1171)) (q (w 0x35c0cf8035034a 0xd6309813c8037 0xb6a052cab7014a 0x1cdc45a869b04d2) (w 0x1040868b05055e 0x2940d2816d02e2 0x5c4020801b10ee 0x27c0cf80d702da))) (q (q (w 0x28d43a5401b804a 0x127c0c888b50c26 0xb34365869d002a 0x940cd8bb70036) (w 0x184c54983a6813f 0x119c1a1831b001a 0x3ac03b803b16de 0xb1c08d816d02de)) (q (w 0x66c5db82cb059a 0xd3c6b0850a814b 0x354400384c70636 0xb2c16388cf0fda) (w 0x39c0b6811f1312 0x940cd80a5013e 0x69600d82cd16de 0x1e1c3c1899f0f1d))))) (q (q (q (q (w 0x26246b181fb0d5a 0x5c4031816d023e 0x29404f80e70336 0x6960d280250036) (w 0x1c18d8671069d 0x3141b6837109ca 0x121c56f8437094e 0xb2c16682c7034a)) (q (w 0x8c0b6811f176e 0x27c0cd80e702e2 0x27e012801b014a 0x19e2052c5170d9d) (w 0xb345b7809f1836 0x184c5f140c58036 0x3ac06241a59836 0x15045f04291804a))) (q (q (w 0xad41a1c4890746 0x23ac13c84411546 0x27c1668613054a 0x1a6a152c2910036) (w 0x1b2c34e88b50546 0xa940f282b504f2 0xb3404f8c1b0596 0x2192151c2910036)) (q (w 0x2a4c63f82a580ee 0x27c60d80250c26 0xa4400d8347059a 0x16da252c0c50546) (w 0xd1c1668c1b148a 0x23a414882cb0a26 0x6c06284a50c26 0x184c63f40c5813e)))) (q (q (q (w 0x27c60d8365094b 0xd96062801b059a 0x20b2281c5cf1245 0xb6c58345098bce) (w 0x199c08685591a6a 0x13ac309850300ee 0x79415a8269014a 0xa4415180c506ca)) (q (w 0x306c16582b7004a 0x29600d82cd013e 0xc03c803502e5 0x39c60d84a5000a) (w 0x6c1668025014a 0x33841a74035813e 0x1403e40a584a6 0x5c4020813d1122))) (q (w 0x184c5f180eb02da 0xb3404f8c1b004a 0x23aa062c0350036 0xa46020807d1122) (w 0xa8e00281e50979 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,149741191130553662249109534473439156699170),(13,76169447916704784244785199),(14,109412682498185),(18,869281598091804719),(19,95),(22,1139543209829400749),(26,5111768917316847352008299365777455),(28,6308741166),(35,584374196584054767858239045771),(40,356563003147327393031738703903),(42,963857189662777374),(46,4787153802824199158615353953747082),(47,139104396050625),(48,918845935957803149),(51,4058707078016749789201),(63,981886983817895994),(67,138554572808238),(78,8486466114602777952318),(79,5111768917316847333993900856295471),(80,66801121396443998319747208),(81,8117414157133615882380),(82,1085495066498539680),(83,87971601793171),(85,1089984369185931345),(91,599235523086714624582649970839),(93,64383048328715367900954771),(94,517963990832963654),(97,124808999395466),(98,5111768928801901005354299143471151),(100,12416393279),(102,810742502202245148),(104,5829860261057596014622),(109,11342651527),(122,127007620407462),(124,8523413693231168536710),(133,8929264583050610270409),(156,981886983952629915),(157,38688024583653881232490513),(160,9135411188751258165245873797788206449078548275226),(161,563001636373930013),(162,76170370073739196262711328),(165,11693407059937574676070605173269330517835431297048),(167,10066747431),(176,118209916428351),(178,87421308977238),(179,584376614251204040031361687691),(180,5866758253904959512715),(210,623995229939282355933628334174),(212,62569364307267558145138769),(213,343044507381975750974080451386032136388702),(217,80273610948643),(221,86869405491230),(222,873790146729820294),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(226,14905419600110310195234),(227,873791246241448070),(228,873793445264703622),(229,873797843311214726),(236,107214464712872),(238,1324114368224616454),(239,460568102622480757045483913310),(242,126455112851590),(245,13282196230454150496295),(246,1393954484703992034737852033073080888092729378),(249,995415378980602012),(253,516155),(255,76169226420637122301722656),(257,70124486732194071539032209),(261,132504104452159),(262,2810220602312906447640081328333817182507483183),(263,11544125578),(264,8929151935873978343439),(268,2454451369739659004851612786483232),(279,274842336053589672308068581402),(281,132504104698025),(283,8855477611153751400598),(287,76171255697608615826374790),(289,544997684566941737),(293,123616834470152191827386402),(294,4243174525351855054870),(295,4612194960923368357905),(306,131954281685136),(307,38690090848701209583083568),(309,34458075442046894512341010),(312,968361891486384273),(317,1089973376486105234),(321,1080981568514555993),(323,4722789871267766075421),(324,4612100385331395076128),(328,69823398880836945225834630),(329,9335137989766461956275),(332,69521647153881291303305318),(333,292768064666468384),(335,623994928667283300997499854910),(336,72846304009446391815987376),(337,1035920284010668179),(338,69823878766430176404488331),(340,72541378911013826168586270),(353,76169927396925120759988318),(354,4427475311459307946008),(364,113808983597131),(366,2535593382718844513869897874538527),(371,981901281160814738),(373,968383331963191431),(380,343044839891771551910716026085870698430614),(382,123617277192009961460531234),(387,2515266397298923014271456770277404),(391,9298248983227028275317),(395,1080949682140225564),(403,39881018436209064592303505928237023294),(404,73148498557335156601077906),(407,1089997561312190569),(408,12483543103),(410,14351855154360691834910),(417,4929197527577664518605302784000150),(420,72543592520302671315025980),(425,80273610948675),(426,8486470663288825249942),(429,125903880405126),(433,3210089287832788213777),(448,127008761307271),(452,131949382230128),(455,8486466149785069477952),(456,1035941177416278150),(457,97867206434879),(459,8117553796212875042955),(460,8855477612254001307846),(465,968390482211307670),(466,39881505204133614066471409204523941935),(467,41875550185336268657890036941127925848),(469,131957033410728),(473,65289669010057027776749704),(475,932333094467510411),(477,48934106284057),(482,113263389532298),(483,119860459298954),(484,119860593516682),(485,11693407050408671278441107832009423443672713912345),(487,623994321105077313613809303640),(489,963872585039945786),(490,2515288693821595332952751874785324),(498,72846193342493847952310448),(501,3948026620171965292614),(505,9298140915526326206496),(507,720663362090942603),(518,4868347795984452259329521981055001),(523,12483231787),(526,106115288629294),(527,7969961822627082592394),(530,1085494517279621265),(531,76171255940778804032290878),(532,8929260029964771115055),(536,1035930728699945094),(537,118761685827737),(546,981902380739747986),(547,1089988771796639890),(548,1089990970819895442),(549,1089990970954113170),(551,133054732361806),(552,127008962789574),(554,8412683685340961161351),(557,74055635715979087561023695),(560,544997684231659582),(561,1544935114429357432142266483744431353209341715220659896367),(563,465519862336850895076083253388),(565,73752592532275843088703636),(568,4353827965996922167366),(571,7969754636150751019153),(575,8523269561547263983754),(586,1094477524929470599),(598,623994321105041276018415566880),(601,79172824096784),(602,121509726740635),(604,5111761496022365347526633918808096),(606,91270203826323),(619,9335079443522806939842),(620,66196547657538609962229900),(621,927828394320977935),(625,9335079443521531822237),(627,69521130482889049655337007),(628,138553297944732),(629,623994323244917644961747304542),(632,1134993977985957921),(634,562999986569347103),(635,517964540790104138),(637,414381198463688735),(638,544987237864570912),(639,4353827965996116467737),(640,4058639521273291726862),(642,87971601719431),(644,7986823271),(649,1049465171444301974),(652,8929260061854367105158),(653,1884387),(654,1982691),(655,1090003616478535849),(659,133605092663449),(660,124806650757288),(666,119310770569368),(667,531485236149411875),(668,4464621031426389229606),(670,73148535320199122744590422),(671,1135009369000632363),(681,2454431560583041301546289728946210),(682,1035929631067390086),(683,623994926453520921651934117950),(685,355810761995763743),(690,131957033337000),(693,486447588594638895),(697,126456320417850),(698,2535600817311215543840439949131810),(700,2271899778577775247328590166507564),(701,117660630597718),(705,138554573168844),(707,138554371711148),(720,8929260075601551114390),(721,68727262109756),(722,316950433453541340611810746416),(725,65893098771575328733855776),(736,113260301369390),(738,4868347800820524544730955803770912),(739,134702658117778),(741,133056342990967),(744,1080994214576455824),(746,1026919682631073959),(750,563012080056377361),(751,16242229367),(752,134706416484532),(760,15053083661530871677014),(762,2596457950851631942132952361041952),(765,316949224453826638554708967456),(766,562985691509030941),(770,316950433453563861359129321528),(771,64683139736108349227171896),(773,59817856258367034182846521788709929000),(783,9298248986524488949807),(787,1139516820207952017),(788,1139516820946329760),(792,62128313196576),(797,105563720646689),(799,842272647530389658),(807,38689795484596856615723040),(811,15089887040847405711394),(812,14315123789751604543522),(813,14499591230488700059682),(816,720663362091032723),(817,720663362090967179),(819,118208171557006),(820,80273610948654),(822,9298140900131283918875),(823,19940833825797732897540601842516951106),(825,14905509708941195264086),(826,122108185952827929656680482),(827,14942313105852063088706),(829,15052993570294320398402),(830,9298248997517256466510),(831,321263112565330333312722423503567937839244),(832,1089990971155439762),(834,711649014735487006),(835,5903674262249740066958),(838,2434149150677748454006948261855266),(839,941322697173565472),(840,41875590804629975661572097639084376096),(841,1035908187906162790),(843,1089951383434608754),(844,1080944184179867760),(845,702641815480746012),(846,80273610948728),(847,80273610948714),(848,8892357580805304238225),(852,15637995687),(856,4612167936026263920666),(869,684627416971264024),(873,106115020226720),(878,810742502202212376),(886,62127709175822),(891,8043744274978979127376),(903,599235520171687641642873249816),(904,68725584363552),(905,41875550150666088433361839619449159818),(922,1040450275608486035),(923,837749804301860922),(926,517964540790104090),(927,544997684231471129),(929,927821796849270862),(930,292766965087731744),(931,963869287847886934),(932,539769061058762446553242501160),(933,981864992377716826),(935,1026919683100868776),(936,47757292772742109233397790),(937,116009685147786),(940,3948026620722459328591),(942,959381633421082768),(943,1135006073687965820),(952,8929260029965845119038),(986,8929305122038419800126),(990,15436767379),(996,562985691509030944),(1054,105562780868657),(1055,531485236149411907),(1056,1026942225639678146),(1057,1080990362393010288),(1058,16108011631),(1059,33247747651866065744683025),(1060,38688024583651682209234961),(1061,126454038577241),(1062,131951596798041),(1063,770202407363797126),(1064,119311240405144),(1065,8412692696941886718105),(1066,73148055835491134084399250),(1067,38690090632502035163119641),(1068,576509136184016927),(1069,48383880863775),(1070,1089998117846769830),(1071,4722897969754994884670),(1072,8855477612254001168582),(1073,972895730972352647),(1074,8523422700980246069390),(1075,8412692696942356586638),(1076,1040450275608486038),(1077,8412670175645416308881),(1078,68916594069877852527411339),(1080,508942495779250208),(1081,1080983767806247005),(1082,4421951569577268125435735216422944),(1083,87421443252359),(1084,972895730904776839),(1085,138554908549305),(1087,8412683683694915035271),(1088,15436791927),(1090,4612230989720588820512),(1091,73148055835488931839885447),(1093,12886425663),(1094,3948026620172099510298),(1095,316949224232560298457716695088),(1096,1040449725315375251),(1097,292768064666533919),(1098,8523377664984039940300),(1100,106114483200145),(1101,328070587754519916946920093889168177037462),(1103,38690090871220856651710520),(1104,68727261855773),(1105,38688024574639534145527825),(1106,50033685176349),(1107,87971601784974),(1108,87971601793177),(1109,963850593868234838),(1110,4722659249834732945440),(1111,132504104542368),(1112,576511335207272479),(1113,126456253702278),(1114,1134987379708313724),(1115,864771402066083904),(1117,138553095700573),(1118,1040449725382910154),(1119,125908511481958),(1120,13282155690358707970088),(1121,126455783800966),(1123,64080595611984007657504902),(1124,1035913136513900678),(1125,508965587872505870),(1126,414374600655503377),(1127,138552827412599),(1128,869282149525782664),(1130,98967590600824),(1131,102262568050746),(1132,117660227395642),(1133,117658348347422),(1134,118211795427475),(1135,842261101920067731),(1136,837768498281513018),(1138,986407080079573139),(1139,7084265876919165763648),(1140,138553096110173),(1141,968356393055764614),(1143,14430003350),(1144,133053792837696),(1145,1089988770453708864),(1146,986406526632845459),(1147,1040449725382910094),(1148,68916852369334729495330955),(1149,10604257310),(1150,1572993),(1151,1085473625686253728),(1152,1139543209829310624),(1153,914317595439652998),(1154,7674777888648294695046),(1155,864790096045736000),(1156,113260301770782),(1157,1134992872366907451),(1158,8486340029205837258813),(1159,1134992872366907438),(1160,927847083804196911),(1161,12886196287),(1163,4722659247634971361311),(1164,873796744135131270),(1165,8043712772873949134986),(1166,1089957978155278366),(1167,7084391984856363483200),(1168,131951059542065),(1169,8486470663288824971398),(1170,977397680795230369),(1171,4058499894839288782862),(1172,517963990765379610),(1173,972895731307430035),(1174,508958440845213713),(1175,8892393619499202773160),(1176,133056343752823),(1177,1966209),(1178,102816686530707),(1179,102816686481555),(1180,132505715417264),(1181,1966191),(1182,14362026030),(1183,131955691233424),(1184,4612231017208446648345),(1185,1040445877024571527),(1187,38690090871222504845148185),(1189,716158662750707862),(1190,968361341596418201),(1191,50033282474013),(1192,38690238458685345393107036),(1193,720663362091008147),(1194,9298010295746184970396),(1195,477901681466575922854413811726),(1196,4722875450107925749777),(1197,8486470663288824971407),(1199,4722929492202868924445),(1200,66499000698578074529382538),(1202,6862832853051513225232),(1205,122105197422654854925770786),(1206,292768064599359517),(1207,76168082564871416445370414),(1208,4722659249284238778385),(1209,968391031765778567),(1210,563016481593065532),(1211,563012083009683516),(1212,936862532081139847),(1213,113810192195719),(1214,1135039612819210412),(1217,133603548201023),(1218,139101106339903),(1219,8892357580805304344770),(1220,932333094467453063),(1221,134706416525492),(1222,486447590205251631),(1223,1040455773166289031),(1226,62265546468405657786728582),(1227,8929273574304798638249),(1229,69822550384657698654781503),(1230,842260551761551502),(1231,3948013102774872055822),(1233,4722789871817454780433),(1235,282280555275775397087943393298),(1236,932332543839166510),(1237,8596759265629327523896),(1238,66195551528853929433546810),(1239,118207633956927),(1240,1080943079768596527),(1241,126455112851599),(1242,76170370118769692293922848),(1243,1035915885896949894),(1244,972895730905194646),(1246,120409408667706),(1247,1035925782038495366),(1248,1040449725315760270),(1249,720663361889640587),(1250,7084252354570109820987),(1251,118211594215559),(1252,8412710711340798935190),(1253,8412710711340798976150),(1254,936862535503896711),(1256,968388282986668167),(1257,968376734960574611),(1259,995415378779332754),(1260,105565532823704),(1261,73148055835487832462508178),(1263,133603213492374),(1264,34156212967058508257304590),(1267,932325396946477086),(1268,16913006721),(1269,932353984919879819),(1270,932333094467453067),(1271,1040455773166624934),(1272,8412544054512267288723),(1273,4722911481653858385982),(1274,563014831990095934),(1275,563014831990071358),(1276,4464404833902378024992),(1277,4353940568632795340862),(1278,1089970077414260850),(1279,544971293200973849),(1282,623968932629726125686075645981),(1283,3948017612972643049501),(1284,9298244508218461757648),(1285,481939042305957930),(1289,529886699713699103678827380822),(1290,1040449725517127830),(1291,4611978784841914384401),(1293,114363102093451),(1295,4722911478904609554494),(1296,936862535235395729),(1297,986376289995956366),(1298,131955220938833),(1299,4058707078016749674510),(1301,4462605538603907146411177665495180),(1302,117653717237785),(1303,132506655146153),(1304,4722911470106905747488),(1308,126455716831366),(1309,8929075413172146806953),(1310,562985691509022737),(1311,4722929484506018873373),(1313,932332544376094859),(1315,87421308977198),(1316,120407261962387),(1317,118761685926023),(1318,114363102478471),(1320,86871888756769),(1321,34458075581659033186435112),(1322,38689795687284129890050095),(1325,977351494192562208),(1327,576511335945928736),(1328,50583642456138),(1329,97318121816214),(1330,7084261363422256283742),(1332,7895782975983212412960),(1333,4722875441310759321679),(1334,116010826219667),(1335,70126220951341723301773506),(1336,1080990364607119406),(1337,4612095881731566288927),(1338,68725584314442),(1339,8892141388778314014750),(1342,32342123261368361407602719),(1343,1085485721589465289),(1344,8855473053671543783486),(1345,968390482211700934),(1346,544999334170386520),(1347,869291496448450713),(1349,3468402267055859392541),(1351,72544035255678936546000958),(1352,4722789871818059030559),(1353,16175112368),(1354,106114214731921),(1355,1040450275608510671),(1356,4381532836666137127547448691654735),(1357,576509136184401952),(1358,576529477887787040),(1359,599227965676726780499659473039),(1360,50583642456090),(1361,133605160050835),(1362,106115020071065),(1365,8117414157133615824923),(1366,4722897968105123176495),(1367,98967590600750),(1368,869295895300276381),(1369,981886983818403975),(1370,101167016435859),(1371,133603012108435),(1372,1040449725516660871),(1373,106113609998385),(1374,7969961801734012715143),(1377,720663361621205127),(1378,4612231017211802476632),(1379,6825871803763126566944),(1381,1044962121573064870),(1383,1134973634403524654),(1384,8855306451275012636816),(1385,1085473625619144864),(1387,3948026620722459303962),(1388,106115489833113),(1390,128107534688406),(1391,118211594018951),(1394,8929260061854367105167),(1395,127008760782983),(1397,972895731106177177),(1398,950311204596441162),(1399,4722929499351238410332),(1400,833234654902837279),(1403,1085494518957662409),(1404,1085473625686147217),(1406,119311173222552),(1407,132506990485680),(1409,968361891486474387),(1410,101165808476307),(1411,85772108242972),(1412,38690238458672699398389817),(1413,1135039612752363721),(1414,133603213639815),(1417,563001635836788765),(1419,8412710713539151020189),(1420,1085473625417687185),(1421,1040450275608092807),(1423,62128581632032),(1424,1089973375546343570),(1425,1089998115900219527),(1427,7194946341361087987798),(1428,102815478497427),(1429,4722897968105123225647),(1430,119856968712281),(1433,73450730012249808406995078),(1434,423388948413816857),(1437,73148055835466941607329927),(1438,1044962122311327951),(1439,544999330814558233),(1440,968361340858089606),(1441,932356186828841099),(1442,1094493471136465043),(1443,932325396946477102),(1444,510089935692478518174243963014),(1445,968361340858146959),(1446,1026942225639629000),(1447,968382784086392978),(1448,1040449725517127827),(1449,539799891323727965489040195616),(1450,65289410570967669760229521),(1452,38690090857708407696777278),(1455,1135026963468754974),(1458,2064513),(1460,118761685573767),(1461,8892366575357960495272),(1462,10201276503),(1463,14362542169),(1464,106114684625056),(1466,8080547694432385982598),(1467,1134975281925840971),(1468,675620217716523094),(1469,564559297457987292910505312390),(1473,7932942212246130442326),(1474,563013731270271005),(1475,563012083009585200),(1476,508963937866612783),(1479,4722897966455855734831),(1480,1035945569489346646),(1481,517963990832963606),(1482,4612231017211601076286),(1483,563013731270271036),(1484,4058576456583313965070),(1485,10603716638),(1487,69521204589668203077222534),(1488,139101174407344),(1493,869298093719552046),(1494,4612231017210392829981),(1496,103916198338710),(1498,12349202567),(1499,87971601817747),(1500,54408008319316225365721222),(1502,864776894657339417),(1503,1080990919329906854),(1504,4868347801425356497524829350199352),(1505,1135033558256984169),(1506,563016481592803357),(1507,563016481592795165),(1508,878289348310679638),(1510,968371787091066943),(1511,1135012665455501376),(1512,3984978655114472939567),(1514,596749969572003694444901236792),(1515,85218325913682),(1516,4243233078744013488178),(1517,968360791436935192),(1518,391858252256108566),(1522,8855148803289835233310),(1523,118209849475219),(1524,114363102224523),(1525,8523422685585539956886),(1527,4612231017211802509372),(1528,716155913770188824),(1529,98967590600810),(1530,927840490828922958),(1531,32989308600346),(1532,15435948079),(1533,12483018798),(1534,981870484633411611),(1535,481917598943272974),(1537,873799492578656390),(1538,4058499894839288782865),(1539,3948017612972643278879),(1540,16980418618),(1541,70376663924798),(1542,545000433480613950),(1543,4058549434985549742094),(1544,711654509138894875),(1549,85772108693537),(1551,3947868970543292342289),(1553,38688024556625135636045841),(1554,10603733055),(1555,10603716655),(1556,270248416590946333),(1557,1080969473349263407),(1558,13825335343),(1559,869297544030847121),(1560,6936696433977169379421),(1561,14942425704639981224002),(1563,15053106169082238533698),(1565,4722789871817857433625),(1567,986402681496125579),(1568,986402681496150155),(1569,576525630872207419),(1571,70376663924795),(1572,87421711761561),(1573,563013731203162172),(1574,7896075762190894997590),(1575,64684652517762072505466972),(1576,9335016373882610393174),(1577,4612194960923368480800),(1580,16242098295),(1581,7895895597313065795670),(1584,606663767379337187894574162060),(1585,69521130410822108694691887),(1586,4058639516323945988113),(1588,16241320023),(1589,138553095815261),(1590,1135026960918577184),(1592,680106771759169623),(1593,5829747652923090518081),(1595,1080922190859853856),(1596,1080983764786307162),(1597,131955220668523),(1598,76170813119850638757003296),(1599,623987673857743840524303581216),(1600,105563317329944),(1602,8486078799536191946799),(1603,1139543210835968173),(1604,33247747710413410991972366),(1605,8892357563211104788625),(1607,896279553872953431),(1609,72543149884024840212152352),(1610,995414823251197984),(1611,131955220668463),(1612,864771402066083903),(1614,1135026962529230864),(1617,15052993575241854238749),(1620,8043708243427744768027),(1622,460560847444055917306306838560),(1624,15571148995),(1626,563016479982411808),(1628,85771571175457),(1630,55617266144289887205113992),(1631,3947895998188370518033),(1632,8929273572655531196585),(1633,7969822195093433688214),(1634,76171182000688916748419132),(1636,4722659249833994739744),(1637,126454441369630),(1638,5866771764703841624203),(1639,1080962878159519856),(1640,927827290380312609),(1641,41875144472763757057525538908229812372),(1642,65893541236683935987531798),(1643,7084387464211822657630),(1644,4722911475055714615343),(1645,864776894657339423),(1646,864776896603971648),(1647,599235522606585801780241293334),(1649,58035339130936131205513280),(1652,1139516821281767544),(1653,460568102622480757045483782191),(1654,9298140900133432131631),(1657,16913399937),(1659,1080966172666880043),(1660,8929187972371807191102),(1662,7600896314764337471503),(1663,126451824091242),(1664,8855364976073895190575),(1665,1135013219573415982),(1672,8855094756801476681775),(1673,65894353078092755773022240),(1675,1080969473886650401),(1676,105563317084191),(1677,86871619674145),(1678,981883686357368922),(1684,102264782659642),(1687,963853892805378081),(1688,810742502202146832),(1689,6641602578040793268257),(1690,138548666663001),(1691,138548935065693),(1693,623984044792780617615464398880),(1695,1135028616763703505),(1696,1135024764043100249),(1697,7121253957702868148336),(1700,8855418990682926866464),(1701,72543149920053637231116320),(1704,119861129699418),(1708,41875570467738315416477807222708748376),(1709,131955757604976),(1720,5829747652923090518063),(1723,414381199000559647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5b40b880410279 0xb340d280eb0c26 0xd406282a3013e 0xd6012801b0596) (w 0x23544be85e91355 0x27e12e8899189a 0x2dbc04f8d5912a9 0x27e12e8af9056e)) (q (w 0x4424486a90149 0x3ac1388441097a 0x9745498613013e 0x6c16582cd058e) (w 0x27e01280350342 0x70c44c8bb9177d 0xb2c1638bb70cc6 0xda052c1a10a0a))) (q (q (w 0x3160488097075a 0x38415381c3177d 0x1e1c4658964834b 0x8340fd87910f1e) (w 0x6940b8806300ea 0x684282808102ba 0x9401a80a50c26 0x6c16682cb013e)) (q (w 0x6940058462834b 0x184c0d082cd16de 0x27c0128035014a 0xd0c25e40a58036) (w 0x9c413c84411546 0x6c16680a501d6 0x29601280350342 0x9443af8d330b55)))) (q (q (q (w 0x198c0b7803d018a 0x220404f8bc100da 0x294151827116de 0xd40d085050c26) (w 0xb3416382b7004a 0x2e5201ac01b0596 0x1a7439b88b503f6 0x100c5ea409f8d2e)) (q (w 0x29628685111a6e 0x1e5c3c989410f29 0x2920d2c1fb0d9e 0x66c1a38b6f18b2) (w 0xb3401a8175004a 0x1f2106c01b056e 0x272450a84bf008a 0x2dea16dc373086a))) (q (q (w 0xb6c1d1889b087e 0x147417c8b7502e6 0x186407588ef1646 0xb341638a93041a) (w 0xd400d83470596 0x14740d542db804a 0x66c16d84b901d6 0x6c166803502ea)) (q (w 0x2c44ca41ab804a 0x11b4591853d0e6a 0x2da216dc0eb090a 0x22cc4e389b310ce) (w 0xb2c16382f90586 0x6ac1068a9301d6 0xb3401a80250336 0x12b2106c01b068e))))) (q (q (q (q (w 0x6ac2ef820d074a 0x940ba819b034a 0xd400d82cd056e 0x27c2ca869e8357) (w 0x147415380f900ee 0x2c8c511811f02da 0xc6c47f40f9976e 0xa9c4f681bc841b)) (q (w 0xdec2cd854b17ea 0x1d1c68e80bd172a 0x2edc5918b6f01f2 0x1d7c46a89fd03b2) (w 0x2f647081fb0a52 0x14f407cc11b02d9 0x83405e846d01d6 0xb2c16682c7176e))) (q (q (w 0x155c12980a4817b 0xb1c5b78c590c3e 0xd460d81a50596 0x29600d82b7059a) (w 0x3ac0b6829102e1 0x6c05e80a48587 0x6ac01a8b230586 0x344404f42f9804a)) (q (w 0x23840fd85568687 0x1dc2338c970636 0xd0c08d816f0076 0xbe41e7831b976e) (w 0x9459182c316de 0x6c16582cd058e 0xa62161c1ab006a 0x7ec3208599101a)))) (q (q (q (w 0x945db820d11c2 0x177c0d582cb058e 0x29400d80350586 0xa8c5728170814b) (w 0x47c1d3429981d6 0xc6c073898902da 0xa645b780a509d6 0xb1c01281ab0586)) (q (w 0xd400d82cb059a 0x6ae6168cf8814b 0x6ac13888f50c31 0x89c0628075034a) (w 0xb3415b80bd12aa 0x141401a801b0596 0x97401281a115f2 0x166434940bd814a))) (q (q (w 0x14145db8663013e 0x27c5b58954813f 0xb2c57c825d017a 0x2940d080350036) (w 0x141418d409f804a 0x1d419340bd8342 0x29c096817111d2 0x2f40d281a101c2)) (q (w 0xb1c16580a5013e 0xb345b782b7004a 0x6ae01a801b18b2 0x9446a1858f0aad) (w 0x1b40b7803d018a 0x68428281ab047e 0x29404f80bd034a 0xd401282c70596)))))) (q (q (q (q (q (w 0x31600d82b7059a 0x325c245829f0a15 0xa640588891090a 0x9c40b688f511d2) (w 0x2f40d280c501d6 0xd405281a1013e 0xadc16382cd0596 0x1d2a00dc0250036)) (q (w 0x32c34b8165049a 0x1a43f2403581c2 0x844360409f8d86 0xad41748172814b) (w 0x313a05ec1e315ce 0x66c00d861711d2 0xe1c63f40c5804a 0x3ac286848b090e))) (q (q (w 0x5d430b88e9018a 0x6c012819f0336 0x6ae1ec84b4834b 0x2fc2108c0eb1799) (w 0x95c6a1422781ae 0x9360fd82de847f 0x2f22128c1fb0669 0x11b45c1429f801e)) (q (w 0xb0e27c83ea8547 0x198a16fc1970d0d 0x17a44a342f98332 0xc9e2798a308637) (w 0x2122133c64b04cd 0x2a4c49743358656 0xd9614a8bb08687 0x15e21d2c5230d19)))) (q (q (q (w 0x14941ea43a78a4a 0xf3e2cd8a54875b 0x228a1eac59b18c9 0x60461143eb8302) (w 0x12962cd823488c7 0x139a19dc32b0675 0x13bc14344ad8b36 0x12d631685f4850f)) (q (w 0xc9a14fc013053d 0x162c13343278c9a 0x12e627c8ad684cf 0xf3a273c0b314d9) (w 0x7ec53e43cf8ca6 0x13ce0fd896c89df 0xf9227cc32d1125 0x18f411743e59526))) (q (q (w 0xa1e0bd8286845f 0x69225ac6390969 0x1d1a0d2c0250342 0x5b44fe8d1d18e2) (w 0x140e30b82e30612 0xc3c2ca8b3f1729 0x1b743af89fd11aa 0x147c15b82c717e6)) (q (w 0xd3228bc61515a6 0x147c5b785170a06 0x69456980250c2a 0x4bc47545038036) (w 0x3ac4e9816d017a 0x5b4171834c817b 0x2f428180d7059a 0x6c30a851d034a))))) (q (q (q (q (w 0x12b43f240bd804a 0x12b61b7875c834b 0xd2c5da825903c9 0xabc17482e102e6) (w 0x58432042e18566 0x3140758bf905c2 0x6c30a80bd0bbe 0x2f1406642e1804a)) (q (w 0x9643af89fd11aa 0xd44177830d0612 0x181a066cad3069a 0xb1c16688d5061e) (w 0x177c06682b70596 0xb845698615017a 0x2a7c0b840bd8036 0x3ac066c9d302da))) (q (q (w 0x9430a82e1017a 0x19f454240bd8036 0x28ea170c7e10fba 0xd341a88ad10612) (w 0x140e06280bd0036 0x1b406b8b6f0069 0xd6282816f02da 0x1a6445a89510d2d)) (q (w 0x4bc095869d0d3e 0x145e4748505006a 0x185c1a682e30069 0xb8e006847e806b) (w 0x6c01280350a05 0xd600d8615018a 0x119c1a7822304c5 0xb2c08e830d176e)))) (q (q (q (w 0x2f427582cd058e 0x6c0628035059a 0x185c28b447f804a 0x119c042834e89d7) (w 0x4741868bb702de 0x6c012847f09d6 0xb3416380c5017a 0xd600d8615006a)) (q (w 0x6f403b861718fd 0x11b414f8667176a 0xacc0cf81a102ea 0x21607582af04ea) (w 0x58c0998b3b0545 0x9d404280c581d6 0x21607582b3055e 0xec021822d0aad))) (q (q (w 0x2d3c2c182eb16f2 0x199c075846d13b6 0x1f434888c282c7 0x11b4002800b04ea) (w 0xbac30b816285d7 0xb1c16580eb0cce 0x155a0b1c93b02c2 0x276c15a82e50e26)) (q (w 0x4cc097812b018a 0x5d4075893b02c6 0xb2c0cf81a10336 0xd140b08347058e) (w 0x2f400d8025010a 0x8c42a4085806a 0x21406640bd95be 0x9401a80eb0036))))))) (q (q (q (q (q (q (w 0x1a9200dc01b0c2a 0x24b401ac6b70992 0x6a042c50d10e6 0x310c03f40cd8c22) (w 0x3343078d130a1a 0x2dbc0cd817518b2 0x58e00d8025033e 0x5d400d860f0109)) (q (w 0xd42172c1a10336 0x77c1a683191476 0x6c1a68319063a 0x24ec066816318b2) (w 0xd16630862a85d7 0xd3c13185d10446 0x13043078085063e 0x189c0ef40858a1a))) (q (q (w 0x24ec62c808503bf 0x644367408596de 0x293434c43478d5a 0x142c2018a250352) (w 0x46c1a284c10356 0x98c2e8822308ce 0x306c18f8bb7069e 0xb345b7808503be)) (q (w 0x24ec17582cb058e 0x3164066801b004a 0x964675408582c6 0xd3401683510632) (w 0xb1c4808cea8353 0x58c04281a90596 0x216066801b18b2 0x3360ec89f105c5)))) (q (q (q (w 0x18a20b1c25716e1 0x183404241a9858e 0x28545a440858036 0x9ec00580af0166) (w 0x6ae17280248167 0x10b4307894f1659 0x122c5838d29090a 0x67c0cd80eb0356)) (q (w 0x9400d80850c22 0x73c1658cc08357 0x1834308805f0a26 0x21401280eb0356) (w 0x2bf416d41d98036 0x77e07582a5142a 0x1aa44ed81f3090d 0xacc4f880cd0526))) (q (q (w 0x66c07582af005a 0x183428f860f033e 0x1222066c05f0a56 0xad4354848715fa) (w 0x2b7406682c70166 0x764306805f1646 0x3ac00d81ab0c22 0x684042846d053e)) (q (w 0x2c12059c025033e 0x5c414c8ae50596 0xddc00840cd81d6 0x189c0b182cd0746) (w 0x14f41488b050162 0x11b430880cd1646 0x5b40b880410352 0x2ed447540cd81d6))))) (q (q (q (q (w 0x5b40b88041160a 0x183406641ab81d6 0x9400d80850166 0x18245ca8bc28037) (w 0x21600d8086804b 0x1e12059c2750381 0x9419740cd8922 0xc2c55740258c12)) (q (w 0x2cfa0eccbfb0612 0x1ccc2eb86590582 0xc0c18287790ede 0x175c450803904a2) (w 0x1de43be86cd0dde 0x340a0f9c33702ba 0x7cc3bd4223833e 0x6c68182230336))) (q (q (w 0x20ac2c8882283e7 0x20bc2c888268447 0x98e5c887f084a3 0x9ee3bc896f0071) (w 0x2eaa012c025084d 0x2fea0ecc8af03b2 0x7cc04281d915a6 0x32b43cb40858036)) (q (w 0x6c30a8bfa83b3 0x16443c64085810a 0x164438241f38f1e 0x164440042918e06) (w 0x16943ba42938ffe 0x1ddc3bd877d0ee6 0xd741b58a828533 0xb0600d8bfa853f)))) (q (q (q (w 0x27bc11b81f7016d 0x46c5bc40b7967a 0x2c8c0758bb702da 0x321401c41f788da) (w 0xb6e6428bfa846f 0x772171c2c71561 0x196c13586650002 0x14944c640018372)) (q (w 0xa040f380010a42 0x13bc5fb8239042e 0x1654000c20917fe 0x1d4439341b9822e) (w 0x79e2c987dc83bb 0x1002135c44116a1 0xd74007835f00f6 0x15c1f342e58012))) (q (q (w 0x336066879480af 0xdec2e1814f0a75 0x53e2428487085a 0x6e2175c0690949) (w 0xc16035830383f6 0xb020dcc06b0371 0x2f9a160c0850c22 0x5840d5430b84ea)) (q (w 0xd9c1b0829e8633 0x213430286e4853f 0x9424f884b1a6a 0x394472432f8bbe) (w 0x1eb45628cde868b 0xcac3cf87a70f62 0x8ec42286170532 0x1b409781730196)))))) (q (q (q (q (q (w 0xb0464c891304ca 0x1b2c15f887084cb 0x9214cc8b70d32 0x5bc387891f057e) (w 0x109e5b788810582 0x99404ec8450139 0xafc365426596de 0xb040368025116e)) (q (w 0x346c38b44679102 0x384532447f9a32 0x28e413282750556 0x99642288810582) (w 0xcac3d5892d0d5d 0x1d8c15f8a708557 0x1bca275cc810556 0x9ea281c7b1147e))) (q (q (w 0xbe4281832b121e 0x1aba13dc91309d6 0x6440c9816f00da 0x244c097827b02ea) (w 0x171213dcc991902 0xbe40ff44eb96de 0x25402781ac83ff 0x10345af41ad8132)) (q (w 0x185c44083f30e1e 0xb865b7806f05c2 0x1eb20fac1f503c9 0xaca1f9c7b1158a) (w 0x100c17081ad03ea 0x7fc27e850d01de 0x99442284eb0532 0xb045b7827b0072)))) (q (q (q (w 0x7fe0c886ae835b 0x1c3c2338025057e 0x6b40ba847f084e 0x2204160827b0072) (w 0x244a0d6c84516de 0x27413a82c1156a 0x314c368409d835a 0x1e9c1f987aa835b)) (q (w 0x1b7c56286e484cb 0x99415f86e30dd2 0x2114445802504cb 0x9ec0708b28804b) (w 0xcbc45982c11226 0x2114012809d056e 0x965b788810582 0x2763bf81930d9d))) (q (q (w 0xa6613b89bf13bd 0x1cfa012c6150049 0x1e443c686cf057e 0xb8616081fb0efe) (w 0xbdc4ff43f39502 0x109e0cc80a6881b 0x211401282e10c81 0x9d413d40259102)) (q (w 0x3204489849f0422 0xcba012c0250582 0x394461426584ca 0x7b2233c27504f7) (w 0x14dc36d86e10ae2 0x212c69a884d107e 0x18042ff849f092e 0x177c422832f04ca))))) (q (q (q (q (w 0x9630a82c1004a 0x103436f41ed87e6 0x15cc2f388270f4e 0x9417082c103da) (w 0x1df42ee8776804b 0x65c15586ab0dde 0x244c097816d02d2 0x7b449a8c9883db)) (q (w 0x7b648980d70192 0x5c40b680411931 0x35c0f6817511be 0x7b616080251226) (w 0x289430b8aeb0ded 0x65c063807708ba 0x330c083816902e6 0x9b40f281f5025e))) (q (q (w 0x24dc15782b31932 0x244c06b848b0192 0x31e01282c103da 0x237a083c5df13f5) (w 0x31c3da4169833a 0x79606f8b78818f 0x1ed2063c615018d 0x7b606382c11116)) (q (w 0x1ea20fac2f70f25 0x1ec40a582430ae2 0x1e643d187390f4e 0x90e62988268297) (w 0x52c4fd85730bce 0x15d2132c2c101e2 0x2a1413385a90822 0x99e2a7883f0a6e)))) (q (q (q (w 0x1c9c4db82f90d25 0x229a136c7030d76 0x1b1439882ab80ea 0xaf420482670fce) (w 0x179c2a7889f0b52 0x6340ca818504da 0x52c123826502ea 0x21145fd82c101e2)) (q (w 0xb0401280c71116 0x99617c86988297 0x222c0a58a8f1041 0x14e20a5c0c70582) (w 0x1e34159878f03b6 0xdec0fd80c90f22 0x1e9a133c0df090e 0x312c3ff426d943e))) (q (q (w 0x15cc2f385f305ee 0x179c41342e193f6 0x211413689fb05c2 0x99c06f8485087a) (w 0x52c24584910af6 0xb0401280c703da 0x179c42289f684db 0x9b441a88211006)) (q (w 0x37c242843d04ce 0x52c24584910af6 0xb0401280c703da 0x1bca063c611004b) (w 0x31c445414b9252 0x48467140c78582 0x247c38b817b0de6 0x7b606f8c5a82f7)))))))) (q (q (q (q (q (q (q (w 0x1a6a068c0d701a1 0x1b42133c12b023a 0x22a44e181ff83fe 0x68c080426d82ea) (w 0x18342e541018172 0x5b2012c0250c82 0xb86365868501a2 0x1bcc06b81870da1)) (q (w 0x1040ba811b02e2 0xfce66d8716865f 0x230c10482690499 0x4b40b288ea849b) (w 0x2a40f686ca82cb 0x46c06b86c683db 0x2a406886ca8823 0x125e15f833481a3))) (q (q (w 0x13ae1a085f90b51 0x1b2a281c0e51651 0x31c01241e583ca 0x14442cf8340804b) (w 0x964228024818f 0x71c0e580f105a9 0x11b414f81e51806 0x79666e87a081e3)) (q (w 0x1baa063c0c70c81 0xfce1f9818d030a 0x144e3ce81850e39 0x145e3d381850e4d) (w 0x1e72170c19305c1 0x147e3d487a1111a 0x484290c1850d09 0x22da291c3f302f6)))) (q (q (q (w 0x185408345218a42 0x20cc19588250b16 0x314c41d41078ef6 0x1dec195885e8a4b) (w 0x14be16087af1066 0x177a29bc41717ed 0x1e54292852f0c1a 0x20943bd82c10f5e)) (q (w 0xb043d781071066 0xb644584107804a 0x201c3ca872f09f6 0x1496306883a85b3) (w 0x21ea16cc2d9098e 0x1a72297c5d30c1a 0x1b0c3978bb705f2 0x6340ca81850e16))) (q (q (w 0x943d7810702ea 0x31c40b940258582 0xe3c238410780ee 0x1e7c21781070f3a) (w 0x1eb43d0879f0922 0xcac6898c0c820f 0x27ca1c7c88114d2 0x1bbc38482910656)) (q (w 0xa4c59544718992 0x22041c784710eda 0x2e4c3b5438f8c2a 0xcac64245398ef2) (w 0x65c0658b6f0a72 0x220403b83f702e6 0x14e63088d3a87ef 0x185408383f7071d))))) (q (q (q (q (w 0xbe429c82c11102 0x41c1c78c4916de 0xfde16088810c2a 0x1adc15f83350ed9) (w 0xbe462483f70db2 0x22041608107071e 0x2e6c0ee41078c2a 0x2e7a083c881020e)) (q (w 0x776224836f08ae 0x3ac03b829912b6 0x53a14cc00b0cce 0x1434245849f17b6) (w 0x1cb4394891d0b22 0x2d7a0a7c7271996 0x41c14c814f0c22 0x244c11b41078c2a))) (q (q (w 0x177c0ae82c1029f 0x1e9c2c887a8846f 0x185411b8106871f 0x32640708430820f) (w 0x3c211bc2c11226 0x8dc3b843f788ce 0x184463e4539820e 0x14e42cc87ef0922)) (q (w 0xb0411b803907ee 0x164434f4107820e 0x185408342378d26 0x10a4160888a820f) (w 0x248a214c10717f6 0x239c33341dd83ba 0xb0466b45398e2e 0x14ee0838bfb17f2)))) (q (q (q (w 0xf2c29ec60d104d 0x3ac06f8ccb0dbe 0xf2e405846d0b72 0x131c2a2c2f70969) (w 0x179c3d3853d0a93 0x41c160853b0ae6 0x1dc33344298852 0xc6e15f831a8a77)) (q (w 0x180c310821b0aa5 0x175c17b87c9110a 0x144428683d1099a 0x1ffa10dc5e703f6) (w 0xa4c3c381fb143e 0x41e08384290527 0x222c16d43d18c2e 0x222c2ef82da8853))) (q (q (w 0x146216dc2c107a2 0xbd45fb43d18f7a 0x79e0f3881e8a7b 0x41e083861305b5) (w 0x53a16dc98707f1 0x53e2ef82c1025e 0x5160a281211369 0x98c2a8c32b0ee1)) (q (w 0x514248893d0f3e 0x53c08382c107ee 0x177c1608429020e 0x22dc1808bc4828b) (w 0x4dc34d8697116a 0x1dfa094c129026a 0x1bca09ac1fb184a 0x76209bc7b109aa)))))) (q (q (q (q (q (w 0x49c5fd8bf91886 0x7ec4d68134829f 0x1a4c0d9821a83b3 0x1a5c45a88b706a6) (w 0x175c50241b38e6e 0x9440f9838f0522 0x6cc09186410446 0x53e094814f03b2)) (q (w 0xb0409ac1350ee1 0xbdc26a8b968367 0x7cc1c782910bae 0x49c0d9822304a2) (w 0xac20ecc2c10262 0x22d445b868515e2 0x7b40e081bd0e6e 0xa7c1a281d902ca))) (q (q (w 0x122c248849f0af6 0xb040a28129029e 0x1844094c5df020e 0x3c607888aa828b) (w 0x14340a284710525 0x310a0a7c2c116a6 0x53c08d8737046e 0x53e0a285df020e)) (q (w 0x1f7a0d9c1450366 0x7660f385910b2e 0x6cc0ec868f1435 0x514083814f027e) (w 0x15ec0758518829f 0x5140a781350922 0x2fe45fd41358582 0x232209ac145026a)))) (q (q (q (w 0x2a608381350152 0x4d6236813102c9 0x2a6094860f0151 0x220421441298c2a) (w 0x10a20a2c1290582 0x9320a7c2c10252 0x15cc2f3881f0796 0x514083810d029e)) (q (w 0xa4c5fd82c11116 0x2f9a083c1290152 0x184c08341298a5e 0x64c64040a98152) (w 0x244c136816d01ae 0x64c351410782ea 0x35c4e18145832a 0x32620a7c17504da))) (q (q (w 0x5d44898107014e 0x53c17088b6820f 0x5d40ae80a702da 0x29dc0c28906829f) (w 0x63413341658c76 0x10420bdc17b025e 0xcbc0b8818d0326 0x148a0d9c1750082)) (q (w 0x145a0f3c3f3024a 0x7ce16081ed99b2 0xe416080a9029e 0x41e05482c1020e) (w 0xdf41f883b90d3d 0x5c403189e70e86 0x64c2cc801501a2 0x22dc349874b032a))))) (q (q (q (q (w 0x6cc4db8bfb01e2 0x5d4160815d02f6 0xe40f980a881a3 0xb0408380d11226) (w 0x63434d40d18152 0x6cc45b811f01e3 0x5d4524814f020f 0x244c0f680388367)) (q (w 0xb0405480d10366 0x1bcc0c586ae8153 0x6143d240d19972 0x2dbc5c941b38e4a) (w 0x1dc0b980cb01ae 0xca20d2c7f7034a 0x201c41b81a50532 0x696054877b0d3a))) (q (q (w 0x18543ca87c90a49 0x53c3618245034a 0xb0405487af0ef6 0x2dbc2648b34829f) (w 0x674333870b0dce 0x53c4e1806d05f2 0x1a7440382c10f5e 0x15443d7414f8152)) (q (w 0x20943bd85990582 0x155455b41a58152 0x53c07081a504f2 0x53c30981a4829f) (w 0xb043d78c73029f 0x696412877b0b32 0x6920f6c4211881 0x20b20d2c0a90bbe)))) (q (q (q (w 0x7ce3978245183e 0x7cc361806f05b1 0x1e54403872f030a 0x9041408a5283e7) (w 0x2fdc27784b1042e 0x20b420b83b917fe 0x1ac3ca81171032 0x18540f987e50ef6)) (q (w 0x1ebc0a7872f100e 0x2a43bd869d0582 0x69430981a50b72 0x9ec631882483e7) (w 0x7cc0d282790ef6 0x53c16087af184a 0x14742a540a98152 0x6960028886829f))) (q (q (w 0x1e5205ec0050179 0x7ce361883b142e 0xfe210bc04507fd 0x120a10dc35d06be) (w 0x2e62111c36106ba 0x35c16a42378412 0x6f40e08c03056a 0x16c2126c1cb038e)) (q (w 0x16d2128c52b0a5a 0x11441cc42638b0e 0xd9c1ae886084cf 0x9b60e1835b049a) (w 0x1cd420f81c313dd 0xf6444a427b870e 0x3a45614281917a 0xa4e0718b448523))))))) (q (q (q (q (q (q (w 0x174a14ccacf0ef1 0x100214fc45908ca 0x3a455e42b1878e 0xb8617b897685b3) (w 0xbaa194c07902e5 0xcbe36287e70a7e 0xa7a1a9c4b90f1d 0x20a21adc9190386)) (q (w 0x20021b3cc7b0b1a 0x82425243498692 0x8c00f84868733 0x1e3c50386f08797) (w 0x20221fbc7870f06 0x1cc441787e7180e 0x173c35482b48823 0x12e220fc485090e))) (q (q (w 0x5e435244299822 0x93c38b44518302 0xbdc4ff87e4849f 0x11960fd879d0daa) (w 0x1ea4416840d0dc1 0x3ac20f447183f6 0x148e01387588a33 0x199c24383cb0721)) (q (w 0x1464504439181d6 0x34fa28cc60d04a2 0x66428c8525895a 0x98a2a8c60d09d2) (w 0xd6a131c20d04ba 0x116417c848501c6 0x14641ef84e5095a 0x1834274855105b2)))) (q (q (q (w 0xb6414988b486b7 0x37c20f44ad85f2 0x18341288a09083f 0xb0228cc35b035e) (w 0x1834292851916ca 0x10343644519804e 0x15460fd87170e5e 0x301c40385450f41)) (q (w 0x11c42c985511816 0x18ec30689e903f6 0x130420f8465083e 0x14941288a0906b6) (w 0x82460745538c1a 0x155612c823b17e6 0x170461684db05c6 0x154c10685870b6a))) (q (q (w 0xd6c0fd84e90a32 0x19a28cc60d0a4a 0x202436285930772 0x1464398882f0fce) (w 0x1466013835b0c1a 0x1e822a9c1850f51 0x107c2a84557830a 0x156630682511412)) (q (w 0x201c3d0840d0db1 0x7ec2388c07081b 0x107c2608465083e 0x156430682511412) (w 0x7ec206425186b6 0x10346038464881b 0x121406f84710aa2 0x9441ef84e508b2))))) (q (q (q (q (w 0x9461ad860d0982 0x1d3c1ef829f118d 0x1c294800d15fe 0x25f410082630022) (w 0x69c54986d30b0e 0x183412e88991632 0x80412884108403 0x13a4260835b0a32)) (q (w 0xbdc66242518c1a 0xa7e4f482638f3a 0x1a621adc0271925 0x66417c82d9163e) (w 0xd6e4f4829f06b6 0x10363ce81950d65 0xbdc0ca89770d7d 0x1eac41e8b868823))) (q (q (w 0x6543d044118822 0x65435e44658d6e 0x289420887a908e3 0x22dc170869e8823) (w 0xb6420882f90d32 0x1304149835b02ea 0xb86306825109d2 0x1caa1adc0270a1d)) (q (w 0x10461ad8409180e 0x27a414f8c771a92 0x614154429f8c1a 0x13ec38b42a985ee) (w 0x1c82154c3b90552 0x154c39445198aae 0x1464154c2a90a53 0x1304170829f0a26)))) (q (q (q (w 0x12b4398429f84a2 0x5d40ca81850d8a 0x20d43d8840906b6 0x13044f4829f0fce) (w 0xa7e128860d09d2 0x28945fd8d01170d 0x1f7c3f0874305f2 0x99451242e1804e)) (q (w 0x191c28742658812 0x99428744ad804e 0x66c16c82e10c8e 0x143e01386150526) (w 0x69c171816317e9 0x1f6427a8a251132 0x130420841638e3a 0x200c20484ac85c7))) (q (q (w 0xb8e32384c105c6 0x2004414840909e9 0x143c0b182e30e52 0x58e30684e90982) (w 0x185414982d905c1 0xc416980a085c7 0x2a9444c8bf50143 0x5fc0c186d50d66)) (q (w 0xb8e0ba82e30e3a 0x1afc06c81910dc5 0x1a6408d82f902da 0x2aec4bb441182ea) (w 0x1b82256c5710b4e 0x5b435e80d90322 0x12b434f811b05f2 0xb6432382650822)))))) (q (q (q (q (q (w 0x6461b381750526 0x12b2132c4fb0e55 0xee4132850f8812 0x200a132c64702ea) (w 0x191c0ba82650a1e 0x22640508bf284cb 0x60c37086bd154a 0x644132872902fe)) (q (w 0x58c0ba82e306ce 0x28630684e90982 0x1b143be8249065d 0xa4c16c88b505f2) (w 0x1cc20b1c6150c1a 0xd6c0ba816309f6 0x20d467983b90812 0x28441787e71012))) (q (q (w 0x13040fd8251053e 0x1cda050c60d09d2 0x58e0cc82f905b2 0x646205819506b5) (w 0x58e30a829302c5 0x12ac08a8c3b134d 0x1e242dc846d0972 0xd6c20384050772)) (q (w 0x1ab40b18715030a 0x1e0c3c784e90322 0x13043cb86470f0e 0x185405086cf0c1a) (w 0x28430a877f004e 0xd6c2018a09083e 0x1ab40b18715030a 0x13a4260877f0322)))) (q (q (q (w 0x1e5c32387830f16 0x45630a860d0142 0x161c47082590b69 0x5d41a3820d154a) (w 0x1ab4292840b06b6 0x13a426081150402 0x2843cb86470f06 0x1dfa08ac6150c1a)) (q (w 0x12b45c389770672 0x1e44204835b02ea 0x1e5c3238593022a 0x130405087830f1e) (w 0x1bf2050c6150c1a 0x2a2a08ac72102f2 0x2a942534163804e 0x2024603873082f3))) (q (q (w 0x9c4f48c948323 0x65443b86bc84a3 0x2fec5ff87a90d3e 0x5b4031811b0232) (w 0x9c0ba80d902e2 0x1ea40c986e084b3 0x94412c84a684cb 0x117c272836d09d2)) (q (w 0xa4e0138a5a84a3 0x18541f2823b04a1 0x28422f84e507be 0x98c3f342518c1a) (w 0x9c286426393d2 0x1e8417b8348853f 0x1eac43b892085b3 0x18c08c86ed0822))))) (q (q (q (q (w 0x36412c817102da 0x29ac68b425982ea 0x96601383b904b2 0x21dc06c89530d3d) (w 0x64c35e86e105f2 0xb6412c87a9032a 0x966245829302ea 0x98c12c8a6b1069)) (q (w 0x122c30a84c104a2 0x18344f480a109d2 0x149c0b24251804e 0xa7c31d847f04aa) (w 0x183424581fd13d2 0xdd42608a0907ca 0x28422f84e507be 0xa7a0b2c2510c1a))) (q (q (w 0x20ba12cc2d90552 0x59413182590322 0x183426089e904a2 0x520b2c0a10916) (w 0x44006820905d6 0x5e45fa8bf3000e 0x8340fe823b17f6 0x18541008a0907ca)) (q (w 0xf7c1ba836d03f6 0x13a40cd845f09ca 0x28920c8c0270c1a 0x4645c382e110ee) (w 0x66c25380d902da 0xd3a106c7e10fbe 0x36411d816d0292 0x117c3f384a7041a)))) (q (q (q (w 0x2a1c66741498336 0x129c44c8aa5047e 0xb02106c409144a 0x834285423f804e) (w 0x13040c88cf30292 0xdb4274848b0c2a 0x28422f860d09ca 0x15520a4c02702ca)) (q (w 0x170461684db02f2 0x7ec10083e504a6 0x13941ef836d09d2 0x594050845f0c1a) (w 0x33cc11f41498292 0x52630681650292 0x333443b81190e6d 0x65406c86ad02da))) (q (q (w 0x14343bf8175013a 0x28424584c109d2 0x5243cb877f0c92 0x27601386150c1a) (w 0x28424584c11521 0x18343cb877f0c92 0x185404e81490e2a 0x5e4274409d804e)) (q (w 0xebc0fe825311c2 0x117c3068a0907ca 0x59630a878b1082 0x102432285930959) (w 0x5943c884e90336 0x1e3c30687970982 0x19c35641658c2a 0x1e2c42083e504ba))))))))) (q (q (q (q (q (q (q (q (w 0x1e3c2c987870772 0x1e0c04e81650e2a 0x9c0a486150142 0x1bb467e8bfa82f3) (w 0x2740b281790f22 0x1e1c3c1878f0772 0x9c30a80a10292 0xdac1b484e4813b)) (q (w 0xf5204ec60d013a 0x9c4d140a18412 0x1e742c987a88293 0x143458484f882cb) (w 0x2bb42424179804e 0x7f601389f48323 0x8063d785e70f4d 0x83663d83670fbd))) (q (q (w 0x1d7a128c2f90d3d 0x96644c8a95154a 0x9c2131c5e71041 0x10244014293976e) (w 0x179c38542a98fb2 0x207a160c90d05ea 0xe1443f42d98a12 0xb8e0138d4a85c3)) (q (w 0x40a131c2631065 0xb02175c0b901a6 0x63437e42c185ae 0x5140ff432f8f42) (w 0xce632687e483ff 0x1e721a3c64d11a9 0xcac327434999a2 0x19e013806686cf)))) (q (q (q (w 0xebe3ce81490d5d 0xf960278059041d 0x277a0c8c0270321 0x2532208c1e301da) (w 0xbe4365441f823a 0xdd41bb84e488bf 0x1bcc50387a88957 0x1bac0c486a6895b)) (q (w 0x136e0c687068313 0x642274c1850e5d 0x11440c444f98772 0x1f942c9882c8313) (w 0x1f9c2c9882e88a3 0x1426013851089f7 0x11e2257c027095d 0x9c23a4479804e))) (q (q (w 0x12c601384b088eb 0xfb2239c02708e5 0x9c1f743ed804e 0xfc601383f087df) (w 0x2e52285c0271259 0x9c4f9450d804e 0x14460138a988a1f 0xe2292c0271625)) (q (w 0x9c0a14039804e 0x149e0138aac8287 0x2fea27ec02709f9 0x9c5c74551804e) (w 0xb7601382dc8aa7 0x6a2aac02713f5 0x9c513401b804e 0x15660138a3e8aaf))))) (q (q (q (q (w 0x2122aec0271ae1 0x9c28f4085804e 0x9601380248a3f 0x862063c027018d) (w 0x9c0544219804e 0x2a65ff8792804f 0x158e1dc84cb02c5 0x15a61be842f08f1)) (q (w 0x2f2291c4cb0a45 0xdec1f740bd803e 0x201430788388adb 0x15de20583ee8aeb) (w 0x1a5a2bcc04f02a5 0x5c40b680b10082 0x126424e867a8b07 0x161e26381488b0b))) (q (q (w 0xcd22c8c3670071 0xe2c0a74335831e 0xffa2cfc1e30b2f 0x23dc3f145a580de) (w 0x24aa2d3c06300d6 0x91c3d645ab81ca 0x12122d6c62d0036 0x10b423787f501d6)) (q (w 0x286c29d446f8916 0x2a8229dc8630d2e 0x6c01c45b388de 0x170607688788b77) (w 0x61431c85fb106d 0x1cb4316801b0f5a 0x171603583ee8b87 0x2b1a02bc58100ad)))) (q (q (q (w 0x1eb22e5c6390c5a 0x173e31c862d0b76 0x174607680e50d2d 0x37c396847f122d) (w 0x173c19b862d01d6 0x17660758c588ba7 0x16b42eec5c30a11 0x16b620184211062)) (q (w 0x3ba2f1cc690fe9 0x1b922fac0030016 0x6140c9872d01ae 0x176439645f98b9e) (w 0x8c60f482308bb3 0x5742fc862d0b59 0x17643bc806b0fc6 0x170e2e187788bf7))) (q (q (w 0x177a2ffc62d0a11 0x17643bc85fb0b4e 0x16b41ff45a78bc6 0x1de4316806f070e) (w 0x17e42f185d102ba 0x126433745ad8bb2 0xf3424f849d0933 0x18b41f6850906b6)) (q (w 0x127c24c43cd8c6a 0x3cc145896a8933 0x19cc15f89ff0ba6 0x12643bc85cf0eae) (w 0x32c1e68407080a 0x1f8c2fc85a70c72 0x37c37285310b5a 0x20543e585e308da)))))) (q (q (q (q (q (w 0xa2e261857481e7 0xa7c07986771866 0xf3420384050932 0x205429885ad0fc6) (w 0x1b94236862d0f96 0x17e42d385e301be 0xa2c33d40f38bbe 0x142414f84131866)) (q (w 0x195c0ae87cb0b86 0x249c0f48285038a 0x211c109875708c6 0x173c1f58635048a) (w 0x1b0403288150c5a 0x17642fc877901e6 0x103c2ee41c58c72 0x3cc3608245038a))) (q (q (w 0x18b42fc85d902ba 0x3162079c7790b9e 0x3cc40b85df10ca 0x84e21f8a14838b) (w 0x19d2145cc370969 0x158422689fd0cee 0x16dc2bf857d06f2 0x1f3440b85b5084a)) (q (w 0x173c3ab87cb102a 0x182a1e6c23b0ef2 0x195c34582bb0bb6 0xf3441c8c371866) (w 0x20542ef88370a62 0x167431687570f96 0x173c3bc823d0482 0x2ac201862d053e)))) (q (q (q (w 0x17fc3f18405080e 0x328c5ff83068577 0xcfc142861b0cae 0x1de42e7862d0682) (w 0x20543e587570c72 0x173c15e8836860f 0x104c64483068827 0x18e43168341067e)) (q (w 0x1de403585cf0c6a 0x185c3c943079056 0x20e426388050f92 0x1f8c20385cf060e) (w 0x171a15dc2bb0bfe 0x16d41578c8b04de 0xa7a137c62b0c22 0xa7a15dc62d0576))) (q (q (w 0x9bc41c43078c5a 0x20140d284c7120a 0x1b9442983db077a 0x22f41c382bf090e) (w 0x1f3440b8c59106e 0xaec2ff840301e6 0xadc39683070982 0x18e419f82ef0682)) (q (w 0x6962ef862d0b9e 0x3cc62c82130541 0x1bc03985df0d2e 0x8ec12281c50d82) (w 0x17fc20182bb034a 0x69639687790b9e 0x3cc24383870bbd 0x69463487f50916))))) (q (q (q (q (w 0x201426384f8838b 0x16041bc882b086a 0x3cc24287cd102e 0x2fac0fa828a84df) (w 0x27f413e82c90cae 0x1d5c3e58815102e 0x16d20fac0f30b9e 0xe0c0e287e304de)) (q (w 0x3cc2e1823b090e 0x31a43fa85df0916 0xb3c101426f834a 0x2012101c1e10ac2) (w 0xde43c98435060a 0x16d42be8beb1056 0x7d44fe88390592 0x1f8c39687cd102e))) (q (q (w 0x8f41208531038a 0x121c1c184850936 0x31a43fa848b01e6 0x20dc24f86e50406) (w 0x173c3bc82450d82 0x177c0d285c30476 0x9bc643883883eb 0x6942e1823b03ea)) (q (w 0x121c1bd85c483eb 0x1fd424580f30c6a 0x100c396877918d2 0x7d40d281c50fc6) (w 0x2d2c5eb8172834b 0x14ea0e2c4c701e6 0x434333839107ea 0x10d440284c70b66)))) (q (q (q (w 0x24c424384850b56 0xdbc0d2848b01e6 0x1f8c05583ee83eb 0xa8c1bd838700c6) (w 0x3cc31a8b1b090e 0x173c3608a3d0f26 0x10d440281c50ef2 0x7d462c84850b56)) (q (w 0x694237848b01e6 0x1c2426a8b84838b 0x127c2f986e5032e 0x2c6c2428583106e) (w 0x69407985cf18b2 0x185c22441f58916 0x121c24285a10f7a 0x3cc0e281f51262))) (q (q (w 0x18442d041c58916 0x3cc4988487090a 0x29412280a883eb 0x127c372819d0d82) (w 0xe1c4158611106e 0x2c6c24384850b06 0x71441c81f518b2 0x3cc3bc85cf0916)) (q (w 0x66405540a9834a 0x1e4c4a78a9b0e12 0x10b430888050fc6 0x12143078583070e) (w 0x3cc3168b1b090e 0x31640d281f50152 0x7d605485fe838b 0x2ac0cc81430e11))))))) (q (q (q (q (q (q (w 0x12142c1838703ea 0x173c62c8b1b090e 0x20e405481a501e6 0xcea055c5df038a) (w 0x1b9436082bf048a 0x1c240b6894d0332 0x12d440284d5026a 0x173c31682f70a92)) (q (w 0x177c59180f30ef2 0x50e3c98837034a 0x77c3f180a50949 0x1c240fb8199032e) (w 0x173c31c8817114a 0x2963c987790412 0x100c20384050799 0x18b450a87e31536))) (q (q (w 0x29412286c101e6 0x183c402851d15ee 0x177c0a188391056 0x173c3bc81a50152) (w 0x160c0ce84a6838b 0x91436081c508ae 0x20ac4028af7014a 0x50c41c860f0a3a)) (q (w 0x3cc3bc85cf1646 0x6942ef80ab0152 0x4740cc816c814b 0x135425a88368153) (w 0x20da055c5cf0602 0x1b9431c862d10ae 0x2a43608245083e 0x184441c80ab0e12)))) (q (q (q (w 0x1de407981a5014a 0x862052cc590b9e 0xe92055c6350c72 0x8c400b414383de) (w 0x1f8c28e80b6802f 0x18b42848c590812 0x1f8a0d2c0a51062 0x86462c840910d2)) (q (w 0x1de42e786350c72 0x122c052883101e6 0x2962ef8837034a 0x312408c88770d2d) (w 0x1b9438486c1199a 0x64c0c681950e5a 0x173c07980a5030a 0x19442c78c0a814b))) (q (q (w 0x40c420809a81e7 0x7162cd8c0a834b 0x77e0a980fb0135 0xcac2aa41ef80b6) (w 0x7de035850083eb 0x7d20cfc19f02d9 0x193441b41f58b1e 0x43408e814a8407)) (q (w 0xfa40af851e8297 0x2f720afc63908f2 0x43428f421986fa 0x1c5c06584a902e6) (w 0x9be03183f08463 0x57c1f4863d0462 0x8641be83b90952 0x866249829e82bf))))) (q (q (q (q (w 0x185c3d042318da2 0xaee48d84008517 0x26f2167c0cb08f1 0xcee3d0830783f6) (w 0x1e743d4842f02bd 0x35c24986d082bf 0x185c66a433f9226 0x7ec3bf80cb067e)) (q (w 0x1ec219fc9830f5a 0x1b442498611153a 0x239c13a82af0192 0x1dfc0b6817302ea) (w 0xcec19f891303f6 0x165a064c3e90c66 0x1dfc064891f1336 0xe462dc891303f6))) (q (q (w 0x244c0fd814b0efd 0xd8c36843a58676 0x1dfc0548c490d5e 0x5b40ba879d03f6) (w 0x8c2054c913067e 0x18cc19f816d02ea 0xcec37984c91226 0x8c40ce83ae8463)) (q (w 0x5d405486f30992 0x244c1c883a502da 0x2a6319833b067e 0x1e9c19d80c902bd) (w 0x7ec3bf814b0152 0xaea054c33b1226 0x18543d640c98052 0x2a60fd877f0152)))) (q (q (q (w 0xaca0a5c40309f9 0x3a40958b0d018a 0x2a4075879e82bf 0x131c1d742319226) (w 0x2d2c1f483070f42 0xacc06281730a72 0x18cc3d8830b04ee 0xc640ba816102ba)) (q (w 0x1dfc48980a90f3e 0x8444c2823103f6 0x2a648980a90f3e 0x31610f821517ed) (w 0xfb210fc2230f6d 0x45c25842238806 0x9de03b8c3e8463 0x2c8215dc8fd1815))) (q (q (w 0x150a183c00501ce 0xd0219dca6f0742 0x10842da433f911e 0x1fdc321808486c7) (w 0x5d42bd8c510ff2 0xb4c0c386d6810b 0xc343a382d38df6 0x30bc57c86d306a2)) (q (w 0xe46042817504ba 0x21dc17c81691155 0xe960c6879e8743 0xe8438f43af8722) (w 0xe860c981850dae 0x2161c8879f010a 0x21604283af0df5 0x19143c281fb0b75)))))) (q (q (q (q (q (w 0x1fcc0ba8c510ff2 0xf941764085810a 0x47414b828d02a2 0x61c0bf86fb0e3e) (w 0xc241a682d10dae 0xb4a0c3c08502ea 0x95c1a78351061a 0x21461781870e8e)) (q (w 0x61e1d2808582ea 0x1e7c0c383a10df5 0x284a042c0850af6 0x60c38f817505be) (w 0x34bc35a818b0df6 0x1046244187810a 0x1c7c33081871156 0x1ad40c586fb0306))) (q (q (w 0x61e0ba80851a5e 0x64468814715b1 0x61c06a819f02e2 0x60c3cf86fb0e3e) (w 0x5d40ca818b1a5e 0x19a042c0850d6a 0x26a033c3b90b26 0x54a06ac05b0846)) (q (w 0x1fc1fb41478172 0x73c0e9826080ff 0x62e20a835a830f 0x302a0cfc58f13c1) (w 0x21d43d042578b2a 0x123c33d428d91fa 0x191c2ac42d1891a 0xb7e47e850885a7)))) (q (q (q (w 0x1a620b1c4c902c5 0x1e82184c0e501da 0x71c1304115822a 0x45414642618392) (w 0xd0a08ac9130f0e 0x10aa146c1cd0afe 0x124414f430d8752 0xd3e0d18b548687)) (q (w 0x18c21a8c12102a1 0x124c35143918916 0x1861ee80608743 0x28b41d2c32b0151) (w 0xe9460543af9902 0xebc14f43bd91fa 0x1074326801a875f 0xb1e16582c711aa))) (q (q (w 0x6a0ecc1d91815 0x105c02842cb91f6 0x6c326862f0f2a 0x97416580518aa2) (w 0xf362a88ba10476 0x31a21f2c21b0f65 0x1d821f7c8d70c2a 0xad21f8c1fb0c22)) (q (w 0x19a44d482e90192 0x4cc097812b148e 0x3265cd81fb0ec2 0x5cc03c84311351) (w 0x1b341dd8b9287eb 0x3ac1ddc0d70ed6 0x18543bc83f50196 0x7ec3b086170eda))))) (q (q (q (q (w 0x199c06583ba87eb 0x9d40e089a91486 0x7063b381fb0ec2 0xa6405486330635) (w 0x1b34108876b0ef6 0x7041c98633047e 0x185c3b683f50b3e 0x7ec3b086150ef2)) (q (w 0x2e6c3b483f10192 0xe94319801a8193 0x184404340c98192 0x574489820b0666) (w 0x3240ae83310192 0x1002064cc0b010f 0xffa0e0c35d06be 0x16ea105c40107ae))) (q (q (w 0x6a108c933010e 0x2d9411f429996ca 0x21c14c80388637 0x262c270862a8533) (w 0x2b9c03d4331894e 0x1b9c27f87f686bb 0xd74200837b0c9a 0x116c0238b6f078e)) (q (w 0x18b431585e108d2 0x8b2023c51d063e 0x53400481c1109e 0x1064198804709c6) (w 0x15fc1468c8715fe 0x8fc306834b058e 0xb2c0d3831f15b2 0x14ac30780390336)))) (q (q (q (w 0x8ec028404780be 0xb2c0d383cd008e 0xd32023c0390336 0xc7c0238901058e) (w 0x24040d48346808f 0x33a44ab4051915e 0x1fda0a6c23f0c5e 0xed415980eb09ee)) (q (w 0x13241ff83fd0d52 0x183c02f88070b5e 0x211c47d814d00c6 0xd2c11d825d0d86) (w 0x80c326862f19d2 0x17a0a6c23f0c1a 0x183411981cf132e 0x19343858417029a))) (q (q (w 0xb1c11f80470072 0x17e1088299010e 0x10043fb8b6f191d 0x12c116414d9382) (w 0x80c403814d007e 0x106402e81670c9a 0x321c166860f06c6 0x94c2bf828d063a)) (q (w 0x74c0e681d5005a 0x1834043804700be 0xb61088299047e 0xe401683390035) (w 0x184418d401b810e 0x8424a401b8036 0x110c21e80ee805b 0x12e2d28904808f)))))))) (q (q (q (q (q (q (q (w 0x1bcc38b81770d5d 0x14233405d8312 0x3be08c842680bf 0x62a0a6c65306cd) (w 0x14447e41678ca2 0x5de4cf808680a3 0xb820c4c0050861 0x2334043418b86da)) (q (w 0x6a619982348337 0x302a0e0c1fb0731 0xccc42341cf8bda 0x846658833a83a7) (w 0x1642025c0030095 0x68c0f7422d8ca6 0x31e32a80c683df 0x5e2119c63909d5))) (q (q (w 0x7ec00041798caa 0x94e196829a8003 0x6aa0c5c3710315 0x190c577415f82be) (w 0x8ce31a82328357 0x212ec65112b1 0x9140e94001822e 0x47e08f894a83a7)) (q (w 0x141c0d081a70851 0x18bc2ab83ed0d86 0x1cba0d3c3b90c9a 0x69c035809f0342) (w 0x1e5401c864d07d2 0x1443268807105a 0x184430786331266 0x6e00d823f0636)))) (q (q (q (w 0x14625885bd1415 0x12c4530810d1861 0x14240fe8d408343 0x7f611d8bfe834f) (w 0x12b211fc01b05bd 0x7963d0879d03ca 0x4fc09c803d02b5 0x4e66698154807b)) (q (w 0x20bc40481b90f2d 0x298a0dcc7e70e62 0x10409f41f183e2 0xa665bb8808851b) (w 0xb1e0ba815707e5 0x244a165c4e90f5d 0x34a438842cd8036 0x34c08042df8f0e))) (q (q (w 0xb8642982ea8203 0x1c42175c4c70fcd 0x34c05a431b8916 0x1bc41808796816b) (w 0xbdc0bc43019216 0xf601e8154863b 0x1ada175c2eb0fb1 0x16c0ab431f848a)) (q (w 0x664282432d8346 0x4c409688b68663 0xaee05482ba825b 0x30da199c01b0af5) (w 0xce614f8509080e 0xcee36482bf0e5d 0x5021a3c0eb17b5 0x85c53f41418736))))) (q (q (q (q (w 0xd4210bc37f130e 0x146c094434b8172 0x2a8c13c844104d6 0x1e442c4878e8253) (w 0x5860b0891284f3 0xa5e08482970205 0x1e1c0888c110de1 0xbd43ce411197fa)) (q (w 0x1141f3434d8df2 0xffc022827a86a3 0xa7a1aec863117a 0x22b419e835b0282) (w 0x2720a0c2f503f6 0x65436143638c26 0xe4e0028b3286cf 0x1abc17b860d0d89))) (q (q (w 0x185435643998036 0xb4c41a43998732 0x1c1a169c509082a 0x20452882d30a16) (w 0x33cc2ae42d399e6 0x103c1cd83a68777 0xd6c10387c708a6 0x2fdc0b3895f0c46)) (q (w 0x43c17d84d50d62 0x133c1cf83ac840f 0x59c2d48bff018a 0x20d420a824904ba) (w 0x19408782070fa6 0x13cc00d8716818b 0x31604080c517ca 0x30cc34581eb033d)))) (q (q (q (w 0x59c2d485f7073e 0x1bd437f824900ca 0x1c1c18b86eb0e1a 0x309c1dd82d3018a) (w 0x316679808114a2 0x4ea0b3c5330285 0x4ee31c862d0302 0x60621b84a10909)) (q (w 0x67e363818d0da1 0x302a0f5ca1b1485 0x81e05488fd02ca 0xe43d485950471) (w 0x10c0df850303b6 0x18c3cd80a9040a 0x5cc25485b9017a 0xbbc4ba87ae8087))) (q (q (w 0x185c3d887a1098e 0x1eb413a82ed0c22 0x161c3d041bf8c2a 0x1ec430b817511fa) (w 0x239c075816d0c22 0x199c0df8b4b0d5e 0x6fc021828a837f 0x10e07586150f5a)) (q (w 0xaea0dfc49108e9 0x23f428742058402 0x1492124c7af0152 0xe3c605425d81a2) (w 0x1b4424f84fc8517 0x152c2e682b48577 0xf1a169c38b03c6 0x7c200820b0c26)))))) (q (q (q (q (q (w 0x17bc3d3838b05a6 0x22dc3cf88f30036 0xfa406442d38036 0x1ea2064c01b11fa) (w 0x154c3d442fb8b12 0x13f218bc77f11fa 0x6c18b439b8922 0xc5e1f480870072)) (q (w 0xa2a1d3c0e70651 0xfa4043851d0702 0xc5c30a801b11fa 0xa2e00d88b705a6) (w 0x23f40438bf91815 0xfa404380390036 0x6ae26381aa85a7 0x25ea18bc6150a39))) (q (q (w 0x90c3c643ad832e 0xeee00f89788487 0x18aa164c2c91979 0x8ae191815b0456) (w 0x1321e6c2471711 0x286c1df805317d2 0x166c1de404d80de 0xe9419f84fc80a7)) (q (w 0x1caa19fc247066e 0x12e4416424f849e 0x46c08c869c877f 0x22fc105837887af) (w 0x2a5c21b83ed870e 0x1dd429186ee87e3 0xfde30a888a87eb 0x21a207c3a50ef2)))) (q (q (q (w 0xe943b5842f07ea 0x5dc3ba43f5881e 0xa8c0318b4b0d56 0x3ac18582b303c6) (w 0xb3444583f502c2 0x13dc3b54177874a 0xa8e04383b9074a 0x5d40cc819b0d55)) (q (w 0xfdc3bc82a30632 0xeba0cdc3a50eea 0x3124319816d02ea 0xb32151c88b023a) (w 0x5de26381770336 0x66e31e826f02e5 0x9be1be8639059d 0x21c1dc837d0335))) (q (q (w 0xd543b5419b859a 0x21c1f4842d085e 0x1dac5ec8774859f 0x6245da826903ba) (w 0x12a40b982cf055e 0x1dcc04383e9059a 0x6262dc888b074a 0x32c4d785690ed5)) (q (w 0x2a43b980870c72 0x1dd2054c177074a 0x6240b0876b0336 0xe940bb87730152) (w 0x5840af40a9881e 0x19a4207873d0ed6 0x2a4086812b025e 0xe9416686ef0996))))) (q (q (q (q (w 0x2f433340a99116 0x1dac075805f03ba 0x222c1d2808707d2 0x1dca0b0c40f0b72) (w 0x10bc04383a504de 0x2a408e840f02c2 0x12a416681771116 0x58423684c70546)) (q (w 0x5dc44580a9023a 0x2a600d82cd0952 0x20e208ec2d70a6d 0x185c30888050152) (w 0x20aa0b0c1fb0f26 0x29460587790b2a 0x125a052c20302c2 0x68c0ef41618326))) (q (q (w 0x31e24f80c682ef 0x10e00d891f0085 0x22da0c4c01b0ec5 0x66e00d80ed01ca) (w 0x85a0eec6130149 0xe1c1ae41df86de 0x1f439a805e8407 0x85e23683cb16f2)) (q (w 0x5d42828bb708bd 0x51419b819f1a36 0x67e30680a4828b 0x292134c5b90c31) (w 0x6c47e426f8c2a 0xffc2d783aa8547 0xa8c60542af8a86 0xb3e1c980a4859b)))) (q (q (q (w 0x71216bc2a3188d 0x51436841c58546 0x1c540c7824e828b 0x1b2438b87310d4e) (w 0xa8c2c685a8831f 0x5261518148849f 0xc661e18b17072d 0x147219bc43d0149)) (q (w 0xa8c1a043558b72 0xd762dc84488683 0x180a14fc2a3053d 0x10dc052436f8546) (w 0xe4e21d80a486fb 0x112a1d5c5b9088d 0x172405243af8b72 0xfde151862487eb))) (q (q (w 0xcf21adc2a306b5 0xa8c2d4433d8546 0x104e15188b0881f 0x23c220ec5b911e5) (w 0xa8c48b44258b72 0x10a62dc898a884f 0x143a215c2a310b1 0x16e408544318546)) (q (w 0x10de2dc8b228217 0x25c221dc2a314bd 0xa8c293443d8546 0xc3e2dc830e8883) (w 0x154a221c2a316b1 0xa8c1f544478546 0x1126151846287d7 0x3162171c2a305c5))))))) (q (q (q (q (w 0xa8c664444b8b72 0x114e2dc8930889b 0x177a143c2a3050d 0x16e405b445b8b72) (w 0x113e2dc844e816f 0x292012c2a30049 0xa8c119445f8a5e 0xf462dc83d08467)) (q (w 0x9a05ec5b90179 0x27405240278546 0x104620880a4813b 0x73a183c5b9060d) (w 0xa8c19a41cf8546 0xd0e1518342866b 0x1a020d3c2a3034d 0xa8c0ec44638b72))) (q (q (w 0x11e02380a483b3 0x292233c5b910b9 0x9ac052402d805a 0xd8e1b180a484d7) (w 0xce21ccc3990149 0x4a405243398546 0x50615181408253 0xcfa0b0c2a302c1)) (q (w 0xa8c10c433f8546 0xfc61f880a48433 0x95a052c1810149 0x16e40a741818546) (w 0x11ec1d8802a829f 0x142015c3a3094e 0x15bc1fb40518772 0x18f42ca803884af)))) (q (w 0xe4054876c8547 0x158c37943a38efa 0x20021d8c7a90f3a 0x4fc0ab43f798f2) (w 0x10c440340a38146 0x1e1c0fd83f7033e 0x234c60f0c22 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2312467073967462432332836463960078),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,149741191130553663760414387449564330541090),(13,193),(14,109412682498185),(18,16108011654),(19,15436300422),(21,537330964634826493988304961671),(22,102813934870642),(26,981870490338172944),(28,507950),(30,4462669911486872350414054800654482),(33,968376734893260864),(35,66196473861552366888730738),(37,936862535235387531),(38,936862535705043083),(40,34760565327023362839756826),(41,105561035759663),(42,963857189662777374),(43,72845898136035275971076235),(46,864778000343892001),(47,126458267132051),(48,111611974221965),(51,481935193209561105),(63,8043708259925653667871),(66,14362001441),(67,639039),(78,995415378846400626),(79,927820696128970767),(80,3947959051882494025745),(81,4462669911486872350414054800588938),(82,968391028141899890),(83,87971601793171),(84,8389353535),(85,36574396877382818128584736),(89,873801144060690566),(90,64987511238522682488291475),(91,8855477611153751400563),(93,64383048328715367900954771),(94,981902925864427635),(97,124808999395466),(98,623994321178882285610828423185),(99,299617156987997586808998461465),(100,13892501614),(102,117660227149882),(104,105563586428961),(106,72845344589573134576918664),(109,11342651527),(119,87421711704209),(120,5756041752418271633441),(121,64878769848367),(122,127007620407462),(124,720663362091008139),(128,64986551913254707258335368),(131,66195772889782814485037089),(133,8523377665534265466995),(136,8043618172539943247899),(138,65893541556477997068533816),(142,65974724681754),(143,986375740105891990),(148,118211392725106),(150,8080538682834816122944),(154,986406526565703814),(155,1135012669683376192),(156,5111711971772808855189187672096916),(157,4390617856507155570705),(160,2028468761282069918467342052073498),(161,297137347494716231541116469282),(162,105563317084184),(163,66496823744058005826723980),(164,50582836740113),(165,114907085996064),(166,508942496047685664),(167,127006881923187),(175,7932942225991166812295),(176,544971292194054161),(177,50032745603101),(178,113262583472192),(179,2434183813904509724143495172907042),(180,842260551761551505),(187,4462667441651053929332178511077516),(188,37783396389389903293841439),(189,7084391984856363483169),(192,64878367195183),(195,131954281717937),(196,524334),(197,118210990121095),(199,623994322433396017006420033566),(200,7969961796231957798986),(205,118207634554944),(207,2072690),(208,56825417187133271686398026),(210,310374242490502703344517289643383903584392),(211,623986462939522724852247543840),(212,4058499894839557218318),(213,563016481593196635),(214,475414918878926339093930704920),(217,125906967576609),(220,41875103942605963126540732739694870575),(221,86869405491230),(222,873790146729820294),(223,545000431937011734),(224,3947959048583220944910),(225,124804368777350),(226,64876488146991),(227,873791246241448070),(228,873793445264703622),(229,873797843311214726),(231,63229301284926),(233,4058576456033222516753),(236,126457662586942),(238,1794162),(239,72846193315466752160186507),(242,8043708263224188600351),(243,7084391984306607669281),(245,936862532618076299),(246,1085487920612253835),(247,4462667441652123926058495919726737),(248,11879653526),(249,76169189473101379361169440),(250,64878769872943),(251,4058639521273291857951),(253,516155),(254,797195961876471822),(255,105563317993505),(256,126456723071040),(257,8523368657784785199298),(258,126456722997312),(259,113262583529536),(261,113813212414094),(262,16107815023),(263,11544125578),(264,8560329705974331482318),(265,8523382168583599734931),(267,65289927201397273896542346),(268,50583373611033),(269,13960339651),(271,14497112150),(273,941312800562167822),(275,87421308977176),(277,76473561092620302077370516),(278,508942496182009888),(279,33550089841283958229434394),(280,409872651033993247),(281,36574396877382818128592928),(283,33249407935400490742177806),(287,5906235424),(289,623991299897157257984005759008),(292,105560834687040),(293,123616834470152191827386402),(294,7158201479148734595206),(295,508963937866866736),(296,5866771760855215292522),(297,292766964349403167),(299,130300517253180),(300,9298028294199628144764),(302,7084252365019564081181),(304,72542707378366794821615750),(305,131956831346800),(306,105563317682209),(307,1080990919330308294),(308,138553096355955),(309,1040449725315309682),(310,72544072437418353723785350),(311,1532018),(312,968361891486384273),(315,986402681496264843),(316,131953878491194),(317,69823436044572409723961478),(320,8523391177432659263695),(321,1080981568514555993),(323,50033148026909),(324,4612100385331395076128),(325,963884129509785664),(326,8043618172539877081231),(328,968361891486376071),(329,968361891486474385),(331,7969808679346279465096),(332,1135026961186938955),(333,292768064666468384),(335,6174736416),(336,72846304009446391815987376),(337,909419),(338,69823878766430176404488331),(340,1080983771161509969),(341,932333094467477649),(343,69823804943420137953099918),(344,8043712773423704948874),(349,7084234337973650849824),(352,8486204900873567969339),(353,481935193277063238),(354,4427475311459307946008),(355,66498004475292510776819745),(356,6678442016945168629896),(357,105563720450081),(358,7919747134),(359,8486470661086043594866),(360,15052993573043837698114),(361,15436734582),(363,7919747131),(364,15436013674),(365,72846193301955953345216706),(366,309520676490623888115099762719),(367,8043618169239328210976),(368,4624921765511848427887129443590280),(369,1080977170467880992),(370,113812540997776),(371,981901281160814738),(373,1135026966689980494),(380,87421711687819),(381,105560700477504),(382,123617277192009961460531234),(384,1135009371148263485),(385,282282671486287045049010348046),(386,282282671486287056044932063263),(387,837760800827433075),(388,1080982118203474032),(389,118210050850963),(390,1080983221607956624),(391,9297969755651815940211),(395,1859771),(396,564566854351322172346376364171),(397,119305400967200),(398,37783396389389903226732575),(399,8043428983966091583535),(403,66525755678752),(404,932332544376094855),(406,66498484090637877469454481),(407,981890282352754721),(408,87421711687815),(409,14362820694),(410,292764765258981393),(411,120410953375858),(412,123315045737118949758746656),(413,711652308370792478),(414,292768064666533920),(415,36574175502943134731853856),(416,292768064398032928),(417,66526628208672),(418,120411020517523),(419,118207633670168),(420,927847086824210465),(421,56826413324833400894414988),(422,7600923335263932358715),(423,65289410557456870878118033),(424,71334740861516985543000203),(425,6862603176618752426010),(426,1859699),(429,6174670880),(430,981901281160478835),(433,121510464962674),(434,12685058198),(435,79172890796065),(439,545000433883349080),(446,118211795902578),(448,127008761307271),(452,131949382230128),(455,126456723005504),(456,119304595562528),(457,120410819158130),(459,8117553796212875042955),(460,79172488110096),(461,66526292607008),(464,684626314170916880),(465,16913219630),(466,12885418031),(467,113810125045895),(469,963886882650996851),(470,932332544577446023),(471,981902380672106611),(472,62266763962507974419152955),(473,65289669010057027776749704),(475,932333094467510411),(477,114363102060679),(478,105561036013615),(479,540482538926891034),(482,113263389532298),(483,119860459298954),(484,119860593516682),(485,118761685377159),(486,508963937866752047),(487,508966136822898735),(488,8486452635692417728627),(489,963872585039945786),(490,355820107844632593),(491,716158662817661048),(498,13960241230),(501,292766964282286097),(502,571993285735001815661434486886),(503,7986667578),(504,4685771473527907809369992995946598),(505,105563720744993),(506,134704335839346),(507,131956025974874),(518,927847086018904097),(519,508967238012370992),(520,1040449723973034098),(521,50582903848991),(523,12483231787),(526,963875881360449600),(527,968376734893449369),(530,105561103163456),(531,292764765326147615),(532,134704738500723),(533,48383880593439),(536,66528171900990),(537,118761685827737),(539,1040433779175383155),(541,50583642505248),(542,292766414593564689),(544,64878568497199),(545,4464630040274106179646),(546,981902380739747986),(547,64878367170607),(548,292764765259030545),(549,14362271859),(550,292766964349526048),(551,113257684557902),(552,13825409135),(553,126458199466099),(554,8412683685340961161351),(557,15436013683),(559,8338905717896994242674),(560,544997684231659582),(561,981904029939548275),(562,981890281547448353),(563,1040449725315465331),(564,16980508762),(565,73752592532275843088703636),(568,79171951271969),(569,396364601467912214),(571,7969754636150751019153),(572,531472590289027094),(575,105563720712225),(597,138553834840282),(599,50583642390554),(600,50033282596890),(601,79172824096784),(602,37783396511001936975593504),(606,91270203826323),(619,9335079443522806939842),(620,66196547657538609962229900),(621,1080949679992610849),(625,9335079443521531822237),(627,14161477779),(631,3948013091778883608607),(632,1134993977985957921),(634,562999986569347103),(637,138552290541679),(641,118210050703507),(642,87971601719431),(646,563016481593212990),(648,534855082600846817327569305679),(649,927847086958428193),(651,1035933478015516705),(652,981890282486972449),(656,7084261373319203307553),(658,68724845707293),(660,105563720335393),(666,119310770569368),(667,837735505415594010),(670,292766414190911514),(671,1135009369000632363),(674,37783396511001936975585312),(685,355810761995763743),(690,131957033337000),(693,486447588594638895),(694,896276804355612686),(697,126456320417850),(699,495439394417811470),(700,66496823744058005491163275),(706,15052993573043099418649),(721,68727262109756),(722,936862535235281035),(736,118761685901447),(741,833231356367863840),(746,1026919682631073959),(760,15053083661530871677014),(762,963857191877664907),(766,562985691509030941),(792,62128313196576),(797,105563720646689),(799,842272647530389658),(811,15089887040847405711394),(819,118208171557006),(822,9298140900131283918875),(827,14942313105852063088706),(831,321263112565330333312722423503567937839244),(834,711649014735487006),(841,1035908187906162790),(844,1080944184179867760),(846,80273610948728),(847,80273610948714),(848,8892357580805304238225),(869,684627416971264024),(904,68725584363552),(923,837749804301860922),(930,292766965087731744),(932,539769061058762446553242501160),(933,981864992377716826),(937,116009685147786),(943,1135006073687965820),(996,562985691509030944),(1054,105562780868657),(1056,1026942225639678146),(1057,1080990362393010288),(1058,16108011631),(1061,126454038577241),(1064,119311240405144),(1065,8412692696941886718105),(1069,48383880863775),(1074,8523422700980246069390),(1076,1040450275608486038),(1077,8412670175645416308881),(1078,68916594069877852527411339),(1080,508942495779250208),(1083,87421443252359),(1088,15436791927),(1090,4612230989720588820512),(1093,12886425663),(1096,1040449725315375251),(1098,8523377664984039940300),(1108,87971601793177),(1114,1134987379708313724),(1115,864771402066083904),(1117,138553095700573),(1118,1040449725382910154),(1120,13282155690358707970088),(1121,126455783800966),(1123,64080595611984007657504902),(1127,138552827412599),(1132,117660227395642),(1133,117658348347422),(1134,118211795427475),(1140,138553096110173),(1141,968356393055764614),(1143,14430003350),(1146,986406526632845459),(1148,68916852369334729495330955),(1153,914317595439652998),(1154,7674777888648294695046),(1155,864790096045736000),(1156,113260301770782),(1160,927847083804196911),(1164,873796744135131270),(1170,977397680795230369),(1171,4058499894839288782862),(1180,132505715417264),(1181,1966191),(1183,131955691233424),(1185,1040445877024571527),(1191,50033282474013),(1200,66499000698578074529382538),(1205,122105197422654854925770786),(1209,968391031765778567),(1210,563016481593065532),(1213,113810192195719),(1219,8892357580805304344770),(1220,932333094467453063),(1223,1040455773166289031),(1226,62265546468405657786728582),(1230,842260551761551502),(1240,1080943079768596527),(1244,972895730905194646),(1248,1040449725315760270),(1250,7084252354570109820987),(1252,8412710711340798935190),(1253,8412710711340798976150),(1254,936862535503896711),(1256,968388282986668167),(1259,995415378779332754),(1260,105565532823704),(1269,932353984919879819),(1271,1040455773166624934),(1276,4464404833902378024992),(1290,1040449725517127830),(1291,4611978784841914384401),(1293,114363102093451),(1296,936862535235395729),(1297,986376289995956366),(1301,4462605538603907146411177665495180),(1303,132506655146153),(1310,562985691509022737),(1313,932332544376094859),(1316,120407261962387),(1317,118761685926023),(1337,4612095881731566288927),(1338,68725584314442),(1343,1085485721589465289),(1345,968390482211700934),(1353,16175112368),(1355,1040450275608510671),(1360,50583642456090),(1365,8117414157133615824923),(1369,981886983818403975),(1372,1040449725516660871),(1381,1044962121573064870),(1391,118211594018951),(1397,972895731106177177),(1403,1085494518957662409),(1409,968361891486474387),(1410,101165808476307),(1413,1135039612752363721),(1419,8412710713539151020189),(1423,62128581632032),(1427,7194946341361087987798),(1428,102815478497427),(1438,1044962122311327951),(1440,968361340858089606),(1441,932356186828841099),(1443,932325396946477102),(1445,968361340858146959),(1446,1026942225639629000),(1455,1135026963468754974),(1462,10201276503),(1463,14362542169),(1475,563012083009585200),(1476,508963937866612783),(1484,4058576456583313965070),(1494,4612231017210392829981),(1498,12349202567),(1499,87971601817747),(1502,864776894657339417),(1506,563016481592803357),(1507,563016481592795165),(1511,1135012665455501376),(1512,3984978655114472939567),(1527,4612231017211802509372),(1531,32989308600346),(1532,15435948079),(1535,481917598943272974),(1537,873799492578656390),(1538,4058499894839288782865),(1540,16980418618),(1556,270248416590946333),(1557,1080969473349263407),(1558,13825335343),(1561,14942425704639981224002),(1572,87421711761561),(1577,4612194960923368480800),(1589,138553095815261),(1590,1135026960918577184),(1607,896279553872953431),(1611,131955220668463),(1614,1135026962529230864),(1620,8043708243427744768027),(1626,563016479982411808),(1631,3947895998188370518033),(1637,126454441369630),(1654,9298140900133432131631),(1659,1080966172666880043),(1663,126451824091242),(1675,1080969473886650401),(1688,810742502202146832),(1691,138548935065693),(1696,1135024764043100249),(1704,119861129699418),(1709,131955757604976),(1723,414381199000559647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb32237c5eb0599 0xdb429a44759276 0x123607d809288f7 0xb32247c2210649) (w 0x2fe41664495810e 0xd9e1b387ae892f 0x1bc224cc5990599 0x201a24dc77f031a)) (q (w 0x1482089c70b0226 0xb8224ec009001e 0x16404d42e18026 0x111c01c425584aa) (w 0x129600d847e893f 0x2c0c17c8291116d 0x5140c98bbc8523 0x12e6201842a895b))) (q (q (w 0x1ec2261c403047d 0x119464e84c7032a 0x3c607888b68997 0x135600a8195116d) (w 0x13863c8894f0e0d 0xe8e30886170745 0x13a618089c50f61 0x2072275c2f9118d)) (q (w 0x1e2c3fe80a90c22 0x7ec3c5861703f6 0x7ee1778bee8153 0xdba279c0a90599) (w 0xa8c40844f78916 0x13f62f2881a89f3 0x13e613784f909e6 0x1c043fe8a230365)))) (q (q (q (w 0xc3c5e385a30f92 0x1d7c48382f71036 0xc3e0eb81d503a2 0xee42578aab0e01) (w 0x12ac40884c70bfa 0x241c18781dd0ffa 0x75c0ea81d10ebe 0x23c046808b0fb6)) (q (w 0x2a4c11d825f0842 0xc94296852b0b62 0x7540e884f90f16 0x2a424f408b83ae) (w 0x2360cf881109fa 0x22e0458c090116 0x2044409858909e5 0x2343c5408f8116))) (q (q (w 0x2edc28284ea811b 0x6540d987011a62 0xe46298175031a 0xdc43c5808d0ebe) (w 0x241c3df837706ea 0x2a40ea81d703a2 0x9ba045c08b1026 0x6c047808b09fa)) (q (w 0x18ec03785208117 0x1ca411b8714811b 0x91424a805504de 0x15600d87170d4e) (w 0x18c02a82a30e51 0x1cba02ac0870072 0x1c5c02a834702c2 0x21c01c86a70036))))) (q (q (q (q (w 0x185c1d7405587d2 0x236c0df408f84de 0x10b4065871f0e5e 0x1cbc19d80c68153) (w 0x1c5c1f480870e56 0x37c00d847f068e 0x31e054837d0376 0x54c37584c906b5)) (q (w 0xffc01f80490806 0x120402a81af0802 0x2b423e85c10d0a 0x117406f801b08fe) (w 0x2a421a872108b2 0x6cc21085a48367 0x11f42e086850902 0x31e06380ad0152))) (q (q (w 0xb6a0d9c86b0b49 0x6ee04581df10da 0x63a0d9c08b0365 0xd7413781b3033e) (w 0x6ec06f801b0786 0x11f42e08685018e 0xd840548481015a 0x63c02a8400831f)) (q (w 0xfea02ac0a90902 0x63c02a806f10d6 0x17042408685018e 0x2b41b080a908fa) (w 0x314c45a40558116 0x1cdc16d819f0612 0xb342f5826f06fa 0x1b2c349817d0b32)))) (q (q (q (w 0x1bc5a388b704f6 0xd841f480870802 0x11f42e0801b015a 0xb62054c08b01be) (w 0x163c166857317fe 0xfa404380631362 0x13d40cf853e818f 0x11fc06381a90f42)) (q (w 0x18c06f801b0806 0xfe4045826f05b6 0x21c01c801b107a 0x22c16d884507d2) (w 0x31c13182cc818f 0xfa416d8087108a 0x153420740c78116 0x6a40ed8cf71596))) (q (q (w 0x80c201893b124e 0x37c1378047018e 0x30ac23e85c100c6 0x6c1f480870072) (w 0xd8416d80550152 0x53c22d40478116 0x21c49382cd03b6 0x30ac023893b07d2)) (q (w 0xfa404382db0072 0x154054801b06c2 0x1c12023c08b00c6 0x31e1518801050e) (w 0x100c00d81af02a6 0x1bca0a7c0df07f2 0x116a0bec7a1050e 0xb341be835513de)))))) (q (q (q (q (q (w 0xec0a7892703b6 0x10d422e84590082 0x21c01c80a9008e 0x53e031805507d2) (w 0x63e0ba815300b9 0x5f4122803506b5 0xfe40d7840302a6 0xec01c818f029e)) (q (w 0x6c1f480870082 0x10d402a80a901be 0x1ec023845908ba 0x154054847d0b82) (w 0x1dfc2f5826e806b 0xd601a84008077 0x1ab2023c46f04dd 0x11c03dc6b70462))) (q (q (w 0x5435d83c30b32 0x11e1da83e9010e 0x1e32054c45b04dd 0x53e67f85eb17fe) (w 0x33dc207823302cd 0xdf41bc8987072a 0x6dc2018361029e 0x301416680a90116)) (q (w 0xa141f4808703a6 0x194041821d0892 0x11c1f582450806 0xea023cbf9085a) (w 0xf0c3d082cd0462 0x21c02388b70f4e 0xed400d842d07d2 0x1094137403b97f2)))) (q (q (q (w 0x8c415182cd0efe 0xfa404387a10f52 0x9ec1e183b5085a 0x82c00d863b0076) (w 0xd84056805507fe 0x11e01a847d0b82 0x14c423380f507e1 0x6bc0d080c68107)) (q (w 0xbbc49382a31002 0x100c122806507d6 0xa8c25982cc8153 0x2a403d86bd04de) (w 0xfc023808303b6 0x21c01d827b0786 0xed4216836107d2 0x82c1ff801b0c76))) (q (q (w 0x11f42e080df006a 0x21c01c80ad00aa 0x11f42e0890307d2 0x72c16a403b806a) (w 0x6c0568361038e 0x11e06f847d0b82 0x2a63d082310efd 0xd841ff8083004d)) (q (w 0x1bc153847d0b82 0xd402380490076 0x170405b8026808f 0x10841be835508fa) (w 0x1bc1b083ff10d6 0x22c01a80490076 0x11f42e080471806 0xe2013c0ad06c2))))) (q (q (q (q (w 0xfa40438881092e 0x126201dc027006b 0xac2023c3e9010e 0xde2041c44506e6) (w 0x82c1aa80f50726 0x7c2a583610776 0x70c00f80830116 0x9c056803b0a96)) (q (w 0x234200401f8ea6 0xee001801b0786 0x18ec02789eb02a5 0xfcc0ba8003011a) (w 0x1240a940838036 0x117404140c7807e 0xee01d89d7088a 0x1e1c37e82090a79))) (q (q (w 0x44425887a11002 0x1ec1f580a88107 0x31c0ac81a305de 0xfc02480390106) (w 0x10b41f48087076a 0x275c02a85f50036 0x7c047844508ba 0xb32024c0ad004e)) (q (w 0xccc3c782a307de 0x1e8203dc3e9010e 0xb340e985ef0606 0xe403282a30412) (w 0x285c0cf882e80cb 0x21c01c80650f52 0xe645fb406587d2 0x1af435b8209022e)))) (q (q (q (w 0xe4199801b00ca 0x2d0c03d83e9010e 0xec1d7808f0092 0x15400f80ad004e) (w 0x1c1417a822e803f 0xee15187a90f1e 0x20b200fc1dd003d 0x17b406482a3037e)) (q (w 0xccc21680cb003e 0x7e01380ad011e 0x9e35780c50efd 0xccc0ee85ed08f1) (w 0xdec21680cb011e 0x12600f8481015a 0xcca032c1a30af1 0x67c635407b84de))) (q (q (w 0x10b440388d91aee 0xdec23c85e904de 0x1241d7807b085a 0x120405680550196) (w 0xc043bf401f803e 0x31c1f9404989d2 0xeac0ee405582ea 0x2b4047833280f7)) (q (w 0x1112041c01f01d6 0x1384401407b80f6 0x14943d840a9829a 0x67c02480a90de6) (w 0x21c01c842d0726 0x3ac047840307d2 0x12b41b0886b015a 0x7c06b801b05f2))))))) (q (q (q (q (q (q (w 0x11a40d340a98116 0x2a41d785ed0952 0xfa404380831276 0x12b405680eb0806) (w 0x7c06b801b05f2 0x3165b684728153 0x2b4054893f00f5 0x8fa03dc01f01d6)) (q (w 0x89c14584930326 0x20c00f80eb015a 0x1ee201807b0153 0x124c1e981ad1a81) (w 0x5d40cf84730506 0x286c1bd83af02de 0x10b406583ff04ee 0xe404180d70036))) (q (q (w 0x23c03b83e9010e 0x7c03d80ad01d6 0x2640cc8060811f 0xffc1fe801d012a) (w 0x2a420a801500ea 0x7240e3869904c2 0x2b41b0807b011e 0x7c07380d70036)) (q (w 0x18615b82ac803b 0x10b4065837b08e5 0x7c11380830926 0x288419a801480f7) (w 0xfa4043803900f6 0xa2c1b0891900c2 0x39c3a9822701d6 0x64c26180ad003e)))) (q (q (q (w 0x2b4113828b0926 0x56041801f01d6 0x6542018b6f047d 0xfc22e8a2a80c3) (w 0xff422289d702de 0x18403b82771436 0x654122829b05de 0x6c1f480870102)) (q (w 0x7fc1d0823e80c3 0x31203dc4030842 0x32c03d83ff06f6 0x20c06b801b085a) (w 0x7c00a8077003a 0x21c0308038803b 0x3ac00a80d707d2 0x18600e80ad003e))) (q (q (w 0x1e840cf8bcf0431 0x1ee00d83c3075e 0x124c03d84c307f9 0x20403081ff0da2) (w 0x2b400a8077003a 0x7c07580d70036 0x7624180158106 0x137400fc35d0139)) (q (w 0x22ec21d406186e6 0x22c1bc407b9002 0x20e04588528103 0x135a043c08b1395) (w 0x22c008408f8116 0x36045800c8023 0x2102003c08b000d 0x22c58b40a98116))))) (q (q (q (q (w 0x31604584e2815b 0x1152063c08b11f1 0x22c43240cb8116 0x536045898681eb) (w 0x27220a7c08b1699 0x22c15241598116 0x5f604586a082cf 0x21aa0c7c08b0349)) (q (w 0x22c2ea41958116 0x68e04583188343 0x20a045c08b05c1 0x80c45e85b507b6) (w 0x2a5c00a8868834b 0x6a611d8744834f 0x6b61ac835714e9 0x1ee20bcc4c702f1))) (q (q (w 0x67c3e981dd035a 0xb342f287ce835b 0x6ce15187c2835f 0x6c3cc832b0ec9) (w 0x6b60d981ad035e 0x22f20d7c2f51851 0x1ec20d9c1a70152 0x5f42da41bf833e)) (q (w 0xfa41d881be8387 0x71e0388172837f 0x274205dc4390175 0x66414941c98842) (w 0x72e009849c8333 0x2652072c0e50425 0x464005800501de 0x6c44541d181c2)))) (q (q (q (w 0x74e00d83a50746 0x74c22141d5859a 0x120c037830c83af 0x1caa0edc40107f2) (w 0x7520efc7ab030a 0x74c0e74203845e 0x82e42281d4839f 0x2c0a109c20d03a9)) (q (w 0x74c23a421982ea 0x89e0e98234843b 0xd02119c1d30471 0x74c14d423583a6) (w 0x8e60e9833c846f 0x1432122c1d313f1 0x6b433b425f83a6 0x9ee0e9843084c3))) (q (q (w 0xa2201cc1d30071 0x74c442428383a6 0xa260d68c32850f 0x5a145c1d308c1) (w 0x74c116401783a6 0xa4e0d68584845b 0x76214dc1ad05a1 0x74c0dc41d983a6)) (q (w 0xa960d683388373 0x6020a0c1ad0281 0x74c0e2418183a6 0x3ce0e980f2835b) (w 0x345c0c2841f0e55 0xbea0e2c7ab09b6 0x57408841d38036 0x5ee0bd81e68223)))))) (q (q (q (q (q (w 0x93200fc01f13ad 0x164c2b341e78036 0x9b600d826c849b 0xa9e0d384631429) (w 0x752156c5e50f29 0x1e3c15682cd8546 0x11c450b42ad83ba 0xb34417801b0f52)) (q (w 0xb36156803903da 0x7b416684470d79 0x31a156c2ad0072 0xe1c0d381bb08ae) (w 0x17b419940c7801e 0x7740638617055a 0x7742f682d2818f 0xab65fc80388377))) (q (q (w 0xb4606382cd83aa 0x68c00ac01507a1 0x29fc0ee800f0006 0x4ec01c42d98786) (w 0x97209dc2770e4e 0xb64381813b0806 0x1e9c35d882705ee 0xccc16885eb0f1a)) (q (w 0x7b40ee801b0376 0x210a063c617018e 0x17ac19989c10486 0x4ee02083c30bda) (w 0x4ec0fa82030f21 0xe408680c703ba 0xb5a09dc01b0092 0x27043d341bb83a6)))) (q (q (q (w 0x1dfc0dd85eb083a 0x7741e1813b0f56 0xfcc020801b018e 0xfca020c01b0262) (w 0x4ee0ba801b02de 0x4ec037807700b9 0x10f435f405d8036 0x4ee3d587910e0e)) (q (w 0x4ec2c7844d004d 0x1bc03b80391856 0x124020805d018e 0x73c19940278036) (w 0x24ec0ee83c31382 0xc0128027018e 0xdfc0ed4025818e 0xf0c00781a306da))) (q (q (w 0x560ee8003002a 0x54013c45303a9 0x87200ac1dd108a 0x31c0ee83330bda) (w 0x1761aa80b68083 0x77401280150082 0x75200ac617018e 0x183c00a402588b6)) (q (w 0x61412c87b0802b 0x1b140bf86e909e2 0x8c2020c7310306 0x179c0ea406f885a) (w 0x4ee0ba8170818f 0x7520b7c88103a9 0x30b40ea417f8bd2 0x68e15b82348307))))) (q (q (q (q (w 0x1c52065c0ed0195 0x1ec2076c77f030a 0xb5a0ddc731030a 0x3cc34c41db8bd2) (w 0xa141cf814283db 0x50e11b82350c62 0x752101c2f70489 0x25ac01c421d889e)) (q (w 0x1e8408b877e846b 0x78e0f1898e8487 0x91606e802f052d 0xe212cc9750595) (w 0x153c127425d81e6 0x95e12b85b4849f 0x10b423284cb1541 0x5d40b6810d15be))) (q (q (w 0x1c406880e9023e 0x7c11542778036 0x3f400383f506fa 0xad456f83070796) (w 0x107c13b82b301b6 0x1400d80d1023e 0x3a403c802100e2 0xb24068401f82ea)) (q (w 0x3a400d8175003e 0x75200cc01900e2 0x118c244401f8ae6 0xf8c04840db890e) (w 0x640b840998132 0x7fa00cc0e902ea 0x6400d813b00e2 0x9ec165401981d2)))) (q (q (q (w 0xe42cd81dd00e3 0x16c04980730a26 0x5d41f980090106 0x6c31d847f005e) (w 0x88400340e98032 0x3f604d815703f2 0x20400383850765 0x4ee004805b00b2)) (q (w 0x4ec115c3cb0125 0x91408181090182 0x18ec06e802f01d2 0x6c0ba847f07e6) (w 0xbc11540e98032 0x6400d863b02ea 0x8ae00c801b08fe 0x4ea13bc0190949))) (q (q (w 0x91408481030182 0x9dc06e863b005e 0x6400d81750456 0x4ee00c801b07e6) (w 0x95412d82c9000d 0x5d4017809b01ba 0xfcc004808300b6 0x6c00c813b0c76)) (q (w 0x4fc07e8bb48457 0x61c0028003005a 0x16c0ba80930136 0x184115863b07e6) (w 0x3a40028adf017a 0x5d4017809300e6 0xfcc004808300b6 0x6409d801b0c76)))))))) (q (q (q (q (q (q (q (w 0xb600c801b08fe 0x2f600c801b0c75 0x6c05e802f08fd 0x9bc051402f8032) (w 0xc16384bb06ba 0x8841f18a4b000a 0x91408481f9000e 0xf2c0c580810132)) (q (w 0xbc06e81030182 0xb400483f308fe 0x640ba801b0c76 0x62c525808100c2) (w 0x40c0608195000a 0x11fc017817501ba 0x6c00c863b07e6 0x93a003c02d0012))) (q (q (w 0xe3404c85170476 0xbc20181750046 0x65428980830596 0x1c250817d03be) (w 0xb4004863b08fe 0x1222030c01b0032 0x6c00c847f01ba 0x144c14582ca817b)) (q (w 0x12840be81df032a 0x2431d847f000e 0x3a600d8019005a 0x3f60cf860f08c5) (w 0x145412683b90a31 0x73401085650a8e 0x15c424783250132 0x4fc0a98529017e)))) (q (q (q (w 0xea41f9802f02ea 0x77c0ca851307c6 0x10431d84a102fa 0x3f407485170006) (w 0x2f4002802d0152 0x24003808300c2 0x8600d801908fe 0x175c2df851504cd)) (q (w 0x145c01081dd0bca 0x10b407e804101d2 0xb2c0028061017a 0x11fc00384a102fa) (w 0x6c01680090c76 0x104428b40218032 0x5f40ef82cb0516 0x2431d81950a26))) (q (q (w 0x11fc01680070942 0xbe00c801b0042 0xbc28b84631571 0x1401086170516) (w 0x65428982cb01ba 0x1c250817d03be 0xb4004863b08fe 0x1222010c01b0032)) (q (w 0xa2c28b838d05ce 0xb2c06e80050c2e 0x654289817d03be 0xb4004863b0942) (w 0x6c00c847f000e 0x18ac12f8040805f 0xbc05181dd0852 0x1634010815b017e))))) (q (q (q (q (w 0xf8c1f0851303be 0x20c165817d032a 0x18ec00380a90942 0x64016847f07e6) (w 0x6c0ba80030012 0x14a40fd8156800f 0xfcc0ba804f024e 0x48c25f40198c76)) (q (w 0x641654021887e 0xc9411481c303be 0x13640ab80bf091e 0x1484027812700ca) (w 0x5d40ee8021093a 0x18ec1f9847f000e 0xe200cc61b0036 0xbe0ea802d8b36))) (q (q (w 0x148400a801b0a26 0xb2a020c01b000e 0x541b180410bca 0x6400d80070a42) (w 0x2b4041834e8083 0x10400980d30172 0xfcc23f801909ba 0x6ea00cc01b0c76)) (q (w 0x6c00c80418c1e 0x10600d80408033 0x5f411d8b8703bd 0xcc04980910806) (w 0xf0426c85290102 0x11fc0ba804f008a 0xd7c00d863b07e6 0x2b4019808a80c3)))) (q (q (q (w 0xa3c09c409189ba 0x10fc05a809102aa 0x5d403085210172 0x18ec1f9847f000e) (w 0x18630d835f0036 0x18409381230a41 0x6c1f980190082 0x9c40ff4019800e)) (q (w 0x5d447a801b1892 0x1b407840418032 0x12b406880d902d6 0x23d4003801b0082) (w 0x23d4083801902ea 0x1c00d81750032 0x10940c6870a8033 0xd2401c81ad0bca))) (q (q (w 0x10600d80d100ea 0x12f4582854108bd 0x2bac02082cf0912 0x364068817500ea) (w 0x4f405880af095a 0x5d40b880190036 0x22a400d84ad01b2 0x10600d84ad02ea)) (q (w 0x344020806d02e1 0x5d400d84ad01b2 0x1860c180388083 0x1352048c1990081) (w 0x3e400d80070432 0x6c0ff80d902ea 0x1ec2020c0410122 0x1dfc37987af175a)))))) (q (q (q (q (q (w 0xf8c0a3835c8123 0x14a204cc37307be 0x6428c84030586 0x6c020837b0a26) (w 0xc8c190800c815f 0x2f60608064816b 0x26604c80b106b9 0x15c406ec56b0071)) (q (w 0x6ec28c85290772 0x67c00d81df0036 0xfcc0ba84890132 0x20c250863b02fa) (w 0x6406f801b08fe 0x11fc057851301da 0x120a04cc01b0082 0x26421940e986fa))) (q (q (w 0x10423f80af0396 0x162c0ea40998036 0x17ac06f80a4815f 0x3c405781de81e3) (w 0x6c23f81a70a2e 0x106c21081950106 0x6c23f863b0396 0xe204cc0990082)) (q (w 0x179c0ea80af8b32 0x6c02085170596 0x123c146809681e3 0x3e6027803d00ca) (w 0xb2c01c859b04bd 0xf640d98513013a 0x6c06280810376 0x237400980410032)))) (q (q (q (w 0x128c1a740fd81e2 0xf9c2b780dc8207 0xf24083c3b901bb 0x144c28c800b0a52) (w 0x4ee2cd827a8273 0x4e4076413f8072 0x3f402d81531122 0x6c0ba81030102)) (q (w 0x4c04c80410032 0x2e407888dd01a6 0xfcc020801b0c76 0x6ea07ec0410036) (w 0x42c06284c104b2 0x87c00c81a7013a 0x6c1f980f108da 0x6ec07682f70082))) (q (q (w 0x69c04e810b018a 0x3c4236821f0032 0x40e00d804107e6 0x40c0b2801b00e1) (w 0x69c00d8019013a 0x3e2038c04101e2 0x41401e8295016a 0x11dc242835d0182)) (q (w 0x26400c817501be 0x3f4290863b07e6 0x1c400d80070082 0x3a623580e881f3) (w 0x41407480dd0101 0x341dc829d052a 0xc401982210a52 0xf41468093012e))))) (q (q (q (q (w 0x2640ba815300aa 0x1464076846d043e 0x3c40d385130032 0x1c07e8521009e) (w 0x6c020863b07e6 0x14a201ec0f900e2 0x8ec03180390382 0x5d407b809b0126)) (q (w 0x69c28980ed0132 0x3f4290804f01e2 0xfcc01e863b000e 0x42206ec0410036) (w 0x3a6018809b03f2 0x123c1148351012d 0x20407480b5001a 0x5d406e84870706))) (q (q (w 0x3c4236821f0132 0x1c07e8521009e 0x30405f80710c76 0x10400d83f3007a) (w 0x204112867e81bb 0x25c0188033001a 0x374163828d0126 0x1c401e80bf0182)) (q (w 0xfcc31d8521009e 0x6c0ba846d043e 0x2640208019000e 0xa34246403381fa) (w 0xfcc0ba82c702b6 0x4fc04e403d8c76 0xf40a781b30a26 0x6425180f10132)))) (q (q (q (w 0x148402782cb0396 0x18ec1f9800701fa 0xf600d80410066 0x130406289750375) (w 0x14a2038c1cb07e6 0x1c41f3856f17a2 0x18ec1f9804f01da 0x7bc0fe852880e3)) (q (w 0x144c01c8071013a 0x18c0468045051a 0x6428c80ed0132 0x72c25084a30102) (w 0x1c07e85210596 0x104019863b07e6 0x23601e82ef0036 0x27402a81070a51))) (q (q (w 0x18ec1f9804f0a32 0x6aa04bc01b0a26 0x1541f340c58ade 0x15631d83f3009e) (w 0x1540a780710071 0x2d40dd8097018a 0x24c289803101f6 0xf4177808d07da)) (q (w 0x148404082cb009e 0x18ec07685190396 0xcc25084a307e6 0x1c00d817501fa) (w 0x14c404c80410032 0x6c020847f01e2 0x542019c26f0033 0xb2a01ec0bf0622))))))) (q (q (q (q (q (q (w 0x134151851303ae 0xd742728529010e 0x185c30880df0a32 0x4940ab81510182) (w 0x164189834b0a42 0x11fc00c800702ea 0xcc00d863b07e6 0x7c4054809a8083)) (q (w 0x5d40ab80df08ee 0x96c06a404d8062 0x7145f7852880ab 0x5d404182cb00aa) (w 0x3401880330396 0xbbc31d847f0082 0xfcc00c83150376 0x37c23b40338036))) (q (q (w 0x72c31d804d0066 0xfcc092803d001a 0x5d400c801b08fe 0x7e40c740338082) (w 0x54c00880310202 0x48406980b9007a 0x1c0ba80330a42 0x18ec1f9847f0032)) (q (w 0xce020801b0396 0x20400882730175 0x34c05c834f0062 0x1484041808b0242) (w 0x104019804f00b6 0x11fc1f9863b0396 0x64003801b02ea 0x3640bd816c8023)))) (q (q (q (w 0x1c00d8175095a 0xa42003c0190022 0x107c0a281ff0326 0x6c00c8011000e) (w 0x33c128400782ea 0x46434f401182da 0x1c1443b80110236 0x14a41328471031a)) (q (w 0x4600d81750f52 0x6621f80e30909 0x752018c60f105d 0xbcc3a240338896) (w 0x1062a683cc807b 0x1360db81b50465 0x752027c3f703a9 0x1624417405584f2))) (q (q (w 0xd0c3f24059906a 0x13240a04071963e 0x201c3ca870b010f 0x179421288190eb6) (w 0x754088815d07e6 0x203c04387048117 0x44403f81e50002 0x14c40ae83f3009a)) (q (w 0x8d411b40018072 0x6bc13f84d304c2 0x50419384cf05ea 0x1e8440386fd022a) (w 0x13400087fb0f0e 0xfcc1f4803900d6 0x6045811102ba 0x20b420b805109dd))))) (q (q (q (q (w 0x201c01c8795022e 0xd4a026c1d50bca 0x1340cf4051898e 0x1ab4196808280ff) (w 0x1e3c1dc80670322 0xb7c04e82ef01be 0x1e5446c84c7096a 0x90c08b866d0f02)) (q (w 0xc72033c3e9021a 0xc143d4882d1176 0x1fc03381b900a2 0xfa4298815d0072) (w 0x60ea804d0002 0x1c042817f0595 0x1d22000c15d0002 0x90411e8327050e))) (q (q (w 0x1ac40082091732 0x12d426684d10072 0x1e1c0cf880905ee 0x14643d081d5100e) (w 0x60ae804d0002 0xca026c27b0f29 0xb40004051800e 0xb608b80868003)) (q (w 0x28a033c0010439 0xabc2d2805b0112 0xe1c44a82a10502 0xbbc0d4405b8842) (w 0x12cc210805b0542 0x20b4016870b197e 0x179422588190eb6 0x109401c835502ba)))) (q (q (q (w 0x19c517804d05ae 0x30b401c402d86aa 0x1e3a03fc02d00cf 0x16c48240878546) (w 0x8fc117840305de 0x122c1c3811702ba 0x1ea401d8039034e 0xe0451780390546)) (q (w 0x323c1fc403b822e 0x8c411f83b50806 0xa8c4168491085e 0xd54043803b0666) (w 0x69a016c07f005a 0x334388403b8636 0x1fe16e803880b7 0xb92044c7a9105e))) (q (q (w 0x67a045c21b0842 0xbac25a402d805a 0x1f9403f808d8fce 0x1e0c3ce87e705ee) (w 0x1e5a049c02d0002 0xee01680930076 0xb401d805b0f2d 0xed40378a828077)) (q (w 0x225445e836d06e6 0x122c25c805b870e 0xec049806f834e 0x20b42f480888127) (w 0x29cc46784468113 0x76c3d740978412 0xe404482a3012e 0xb401d80930666)))))) (q (q (q (q (q (w 0xee151827a805b 0x67c01688071002 0x2e640e4831e8113 0xffc02580630e96) (w 0x9ac245814b0072 0x1e840ae81a7070e 0x24e40082a3100e 0x8240498d5103a9)) (q (w 0x9a440080390546 0x1e1c00087d90112 0xb60c28001805a 0x1ebc2f481810f51) (w 0x1c0428039005a 0x325c19f40018002 0x89c10a8142805b 0x102412383cf1712))) (q (q (w 0x6b42f283890eb6 0x14c401c859b00d6 0x1f84227825c8113 0x132044c0010112) (w 0x112a049c00104f2 0x224000805d80ba 0x25e49d82d68113 0x122c24881a70665)) (q (w 0x24c00080968133 0xef2044c1850112 0x1eac049c18903a6 0x22604484250002) (w 0x20a429883050071 0x43f087911006 0xb401c40978112 0x1e5404dc409005b)))) (q (q (q (w 0x50c207409d8f06 0xa6c2f840a38812 0xbcc17880a30496 0x104c21584c5045a) (w 0x1f9420486350a62 0x27404d88190eb6 0xbdc0cf87e68137 0x26e04e809b045a)) (q (w 0x26c40382a90059 0x404480970426 0x1e440378d5a805b 0x1ab4039873680df) (w 0x100c20a83ff0096 0xe1c1358039067e 0x25e31a879511b2 0x105c123801710e1))) (q (q (w 0x8b417982f10072 0x18d43ad88190a62 0x224016806f012e 0x2aa00bc15d0002) (w 0xccc02d80390806 0x1bc04b80170bd2 0xb4044800102ba 0x16e0cf883a802f)) (q (w 0xffc35b80730e95 0xcfc20184150096 0x35441c3826b0072 0x18d400b88071006) (w 0xb4044800102ba 0x7540cf8058802f 0x224000805500fe 0x5c027402d802e))))) (q (q (q (q (w 0x1ea200bc001005a 0x1e842988189060a 0x5c044879d0efe 0x18c25c83fe805b) (w 0xe1c24587a90606 0x12e0c48531034e 0x74c02581db0665 0x1ebc3bf87a10112)) (q (w 0xb400080170f56 0xb605f8064802f 0x24a025c185002d 0x12c3d787ab0bd2) (w 0x400b8007010a 0x1014268835a8003 0x12e14982a4802f 0x13e00b82b90cae))) (q (q (w 0x1245e24055858a 0x1f9a02cc7970de2 0x28a031c6b3142e 0x17a40d640658b1a) (w 0xf601e806480df 0xa7c0478af70199 0x13041aa879500b2 0x1c2c087853680b3)) (q (w 0x25d427d40658bca 0x12403281d508a2 0x130400080590c1e 0xda430784ec80b3) (w 0x43c0a0407386d6 0x179440c875b0e16 0x164106804d03aa 0x16600080730982)))) (q (q (q (w 0xd5457b844b00c1 0x1f4418e87d480c3 0x128c21940738f02 0x20ca03fc38305c6) (w 0x1fc199834300e2 0x137c03980ad00c2 0x614260800100b2 0x186307800080b3)) (q (w 0x184024806503a9 0x8ec12b4061809a 0xe420b806b1732 0xbdc227835b0806) (w 0x19630785e51076 0x2f401b82230129 0x11401f83b50102 0xde09383970782))) (q (q (w 0xf7423d842302ed 0x841a28123078a 0xa4c42d40218d3a 0xa24203802d0dce) (w 0x3413e896b0cae 0x12dc040817d00ae 0x840938037086a 0x8ec120823d03c6)) (q (w 0x1ac1ea8b990966 0x1942688039082e 0x113c40c875b1076 0x28bc30785e50896) (w 0x1840ea804d06aa 0x1f42006c00100b2 0x2c2a006c00d04f6 0x3457b855f0422))))))))) (q (q (q (q (q (q (q (w 0x361aa80010c1e 0x1e5441982470079 0x9ec01c875b0fca 0x36033800d0a62) (w 0x14a4289859300a1 0x81a006c15d001a 0xca006c00d084a 0xd541c0869d01ca)) (q (w 0x6f2010c001002a 0xe0400a89ef01ca 0x3413d8020805b 0xde151882c8043) (w 0xe74144868b1181 0x124431a839b06de 0x20bc17b85d712ea 0xaf401c82a30c1e))) (q (q (w 0x574045802d0666 0xa8c018403d86aa 0xdc043803d0406 0xc4151880e8063) (w 0x400680211276 0xb2c01d8528801b 0x9ea006c00d02ba 0x1ea40c480218b2a)) (q (w 0x40ee800d0f5e 0xb40618a148003 0xb32006c015066e 0x13da018c00108b6) (w 0x400f40378a9a 0x201c06387fe803f 0xc402d403b822e 0xfe018819e807b)))) (q (q (q (w 0xfc41385e705ad 0xf600f8001007a 0x5e2018c03103b9 0xbdc08e403f85ee) (w 0x179c01f87fe808b 0x7c0ea803b008a 0x7e018803d0002 0xc604189b90101)) (q (w 0x7e00f80010559 0x8043bf838f05ad 0x5ba00fc001003e 0x7c000803b800e) (w 0x40ae8517015e 0x6942534001803e 0x28544778457029a 0x4200fc1a71272))) (q (q (w 0x7401840118546 0x76040837f0106 0x212a018c4c70291 0xf65b7848b034e) (w 0x7201fc0070109 0x7745af401d814a 0x1360c0882c808b 0x1cac38b8ccb03e9)) (q (w 0x2aca02bc01b0002 0x16607381c70662 0xe202dc8450049 0x6c102405780ae) (w 0xb043a24061908a 0x3ac5a08a430236 0x15cc44082470252 0x16c02b820b04c6))))) (q (q (q (q (w 0x2732030c03900c2 0x11ec428802b078e 0x25cc0ee813d032e 0x262410588810b82) (w 0x1407380790652 0x15c02d80610006 0xc422803a8007 0x332c02387268007)) (q (w 0xae00d80010072 0x108420c801d0361 0x1dc0f5811b02e2 0x3ac4778b411486) (w 0xb4c22d88810252 0xe01580030036 0xc03c80cb0069 0x165406440038056))) (q (q (w 0x400ec0390e52 0x2d7c2a2402b8036 0x236c006819f0e62 0x1c6c397802b0bca) (w 0x400187150e2e 0x236c00e400d8036 0x6c000800d000e 0x761eb8c48801b)) (q (w 0xe400d80210f51 0x1c1408f86e08057 0x3841018bc7057e 0x843c7869f105e) (w 0x10dc01c860f0056 0x13400a800d0006 0x58437040158072 0xbe40cb80358d7a)))) (q (q (q (w 0x312401a403b876e 0xec0f3811901de 0xe421d84c90e0a 0xac04c800d086e) (w 0x5440087c50006 0xe402680390042 0x2c449280a6802b 0x122415384e70872)) (q (w 0x3ac05b8af7005a 0x112c3e88387034e 0xc1aa80150bca 0x860ee8015801a) (w 0x67c0c0809900f5 0x8400a80030072 0x23aa010c039009a 0x4a40b380f500f2))) (q (q (w 0xeb400e402b81d6 0x14c401c803d19da 0x1c442f4800d0006 0x67c0ee88cf1aa2) (w 0x54010802b0666 0x12b200ac00d0006 0x760ba80d10556 0x9b40f3842107c9)) (q (w 0x745db83b709aa 0x540ba897b07d2 0xe00d8003001a 0x752006c3910a21) (w 0x1b40b940158712 0x6fc3d0401d8262 0x3bc17c81e68043 0x179402980388057)))))) (q (q (q (q (q (w 0x4001871d0e5e 0x11425a40358036 0x1cbc39881d505ee 0x448487170e2a) (w 0xd40cf80030036 0xc0d6871c806b 0xe401a800711b6 0x12a000c01b0002)) (q (w 0xc0ec4017802e 0x4dc048403588b6 0x29240f3403b8036 0xf606b819d003a) (w 0x10fc23d815912c1 0x4d400e81e70032 0x401e800301d6 0xa7c13d8d368033))) (q (q (w 0xf4616801916de 0xc21b860f0056 0x6601c80350002 0xec2058c490575) (w 0x1e743d786af025a 0x7ca00ec0030036 0x10dc307801d04f6 0x166c03187828077)) (q (w 0x10dc001801d0076 0xe400c80010c1e 0x10942204019806a 0xc00d877f1222) (w 0x1c2c26483be803b 0x113c3ca88070226 0x8ba01dc0030bca 0x166c3c18ca9069a)))) (q (q (q (w 0x6c00e803b03aa 0xac00c80390006 0x760008035086e 0x36a01ac0690aed) (w 0x3ac20581d10ada 0x113c259803b013e 0xc0ea85e50896 0x7400080190072)) (q (w 0x6601c8003185a 0xef401c80031859 0x64003844b0072 0xc0c140078036) (w 0x1c0ee40198072 0x402c802a803b 0x1ec401886ae8057 0xc00d879d0f42))) (q (q (w 0x740158007033e 0x1f9c17b808c8077 0xf600187830fca 0x1e1c3cb80310d59) (w 0x20bc05086c48063 0x22ec0508c9c808b 0x12d451e86c2808f 0xc402282f7008e)) (q (w 0xac01c803b007a 0x7400c8007033e 0x1dfc010879c8063 0x8600380030036) (w 0xee3ca84b50f2d 0x1c34404829902c5 0x201c08983be808b 0xf401d8045096a))))) (q (q (q (q (w 0xc402488e90042 0x6c0cf8019003a 0x17a40294019800e 0x6c0158367081a) (w 0xe400e803f0006 0x76c1df40218032 0x4340cf88e9065e 0x126c1a488a90b36)) (q (w 0x6c01c8021095a 0x7401f81750006 0x1e00c80070002 0xccc01c806f0fa1) (w 0x3c00480011682 0xc00387b30026 0x2001c6110003 0xba400040078c2e))) (q (q (w 0x7609980008033 0x2010c12f0001 0xbb4000402b8256 0xee13780008063) (w 0x201ec2750001 0x2ca40004045933a 0x12631f8000808f 0x2025c3170001)) (q (w 0xc2c000404d80be 0x15e0b4800080a7 0x202cc5030001 0x10c000405b82be) (w 0x17e10b80008087 0x14a000c0b30001 0xbf411c40618b96 0x5c11e8241009e)))) (q (q (q (w 0xbfc0f48054802f 0x1c403404f850a 0x121c1bd81f70772 0x166c32b82a50916) (w 0x31aa02ac8190eb6 0x20ec02a8283000e 0x5c37380df0072 0x6c212823d0482)) (q (w 0xc41d88190eb6 0xbc22585e5105a 0x13c21340178072 0xe400b855b04a6) (w 0x20643ad801b084a 0xc01785e51076 0xe4616827a802f 0x1cba00bc0170fca))) (q (q (w 0xe400b871d0276 0x122c0018c6c802f 0xb42f2844b034e 0x5c1aa80c90896) (w 0x175c01b4025804a 0x20b44178b3d034e 0x5c001835517f2 0xe401285950c6a)) (q (w 0x1c65a8800802f 0x20b43f88003105e 0x942ca8017005b 0x4402840178072) (w 0x36a00bc017004b 0x1f4022402f871a 0x3201bc00b00ae 0x3ac0ea844f0812))))))) (q (q (q (q (w 0x3600a80170066 0x340ea805d08b5 0xcc0d1805a801b 0xac0f38039048e) (w 0x5c00682490042 0x144006c93b002a 0x12ca006c00d0022 0xdec0ea844f006a)) (q (w 0x4607580db1696 0x83c0d083650061 0x16402989d9145e 0x2c01e8037009a) (w 0xe407586670022 0x340038355002e 0x36c019400b8066 0x1407381730046))) (q (q (w 0x1600b80070016 0x2e00b80eb0065 0x7c0ea823b00c1 0xad40de88c30086) (w 0x2c0198a430002 0xe9c002800d002e 0x2d02000c017000a 0x7401080eb005e)) (q (w 0x5c00080330056 0xa400c82b4800b 0x845a0801d01b6 0x400b80eb0056) (w 0xac2000c005004e 0x164a1838b0832 0x2e01c8c2d0001 0xb540d8820f0091)))) (q (q (q (w 0x1340f080ff13b2 0x2d0402f804700a6 0x199c521816d00ea 0x165400b802d01d6) (w 0xe9c00580390002 0x1a7a008c00b002e 0x5600b802b0042 0x5403c800517f1)) (q (w 0x2c0088021003a 0x5c01c80010b2a 0xec00d8025001a 0x2002c0090003) (w 0x4c0004009801e 0x361af80008017 0xea007c1cf0075 0x17b401d40118bd6))) (q (q (w 0x87c18d87d48027 0x1c3dd803f0006 0x1f142c9800f0002 0x2001c0010f66) (w 0x66a003c0030116 0x22f459e84030082 0x3cc00888ef0f82 0x243db80070d32)) (q (w 0x4006804b0006 0x7b2001c0050016 0x140018013000e 0x459380090016) (w 0xe004800b000a 0x75400085950f89 0x1c80030026 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h48 h87 h91 h95 h112 h117 h124 h125 h128 h143
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4128 u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1011 82),(R (R Z2010 u111 111) u119 119),Z3091⟩,⟨Z353,(R u18 Z1293 18),Z2211,Z3697⟩,⟨Z612,Z1516,(R u63 Z2402 63),Z3954⟩,⟨Z785,Z1778,Z2795,Z4052⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4154,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1113 82),Z2047,(R (R Z3199 u61 61) u190 190)⟩,⟨(R u65 Z434 65),Z1337,Z2253,Z3868⟩,⟨Z650,Z1545,(R u34 (R u18 Z2551 18) 34),Z3971⟩,⟨Z811,(R u98 Z1826 98),Z2871,Z4069⟩⟩,⟨⟨(R u65 Z231 65),Z1187,Z2106,(R (R u63 (R Z3247 u61 61) 63) u191 191)⟩,⟨Z498,Z1414,Z2329,Z3915⟩,⟨(R Z694 u142 142),(R Z1631 u160 160),Z2636,Z3992⟩,⟨(R u82 (R u65 Z864 65) 82),Z1887,(R (R Z2934 u61 61) u185 185),Z4092⟩⟩,⟨⟨(R Z298 u66 66),(R Z1230 u87 87),(R u98 Z2157 98),Z3496⟩,⟨(R u91 Z550 91),(R u125 Z1480 125),Z2374,(R Z3935 u117 117)⟩,⟨Z751,(R u98 (R u65 Z1694 65) 98),Z2680,(R Z4018 u87 87)⟩,⟨(R u91 Z952 91),(R u98 Z1943 98),(R Z3015 u124 124),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4132,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1038,(R u48 Z2019 48),(R Z3096 u188 188)⟩,⟨Z387,(R u18 Z1303 18),(R (R Z2222 u111 111) u123 123),Z3794⟩,⟨Z616,Z1527,(R u48 Z2450 48),Z3958⟩,⟨Z791,Z1790,(R u63 Z2808 63),Z4057⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4158 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1120 82),(R Z2059 u112 112),(R u125 Z3212 125)⟩,⟨(R u65 Z443 65),(R u91 Z1381 91),Z2276,Z3899⟩,⟨Z654,(R u63 Z1557 63),(R u98 (R u82 Z2577 82) 98),(R Z3976 u117 117)⟩,⟨Z820,(R u98 Z1836 98),(R Z2884 u184 184),(R Z4074 u117 117)⟩⟩,⟨⟨(R u65 Z238 65),Z1192,Z2115,(R u63 Z3268 63)⟩,⟨(R Z511 u66 66),(R u91 Z1423 91),(R u48 Z2333 48),Z3919⟩,⟨Z707,(R Z1653 u95 95),(R (R Z2645 u119 119) u123 123),Z3997⟩,⟨(R u82 Z902 82),(R Z1904 u117 117),Z2948,Z4096⟩⟩,⟨⟨Z310,Z1235,(R u98 Z2163 98),Z3582⟩,⟨Z556,(R u125 Z1492 125),(R Z2378 u112 112),Z3939⟩,⟨(R Z771 u95 95),(R u98 Z1731 98),(R (R Z2722 u61 61) u181 181),(R Z4022 u87 87)⟩,⟨(R u18 Z972 18),Z1958,(R u63 Z3024 63),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4144 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1075 u87 87) u117 117),(R u48 Z2028 48),(R u127 (R u125 Z3154 125) 127)⟩,⟨Z400,(R u82 Z1322 82),(R u48 Z2229 48),Z3816⟩,⟨Z622,Z1532,(R (R u48 Z2460 48) u176 176),Z3962⟩,⟨(R u48 Z795 48),Z1795,(R u63 Z2817 63),Z4061⟩⟩,⟨⟨⟨Z184,Z4162,Z184,Z184⟩,(R Z1151 u151 151),Z2086,(R u63 Z3235 63)⟩,⟨(R u65 Z450 65),(R (R u91 Z1391 91) u123 123),(R (R Z2302 u61 61) u173 173),Z3905⟩,⟨Z659,(R u63 Z1569 63),Z2594,Z3980⟩,⟨(R Z829 u112 112),(R u98 Z1840 98),(R (R Z2906 u119 119) u128 128),Z4078⟩⟩,⟨⟨Z276,Z1222,(R u34 Z2125 34),(R u63 (R u48 Z3272 48) 63)⟩,⟨(R u91 Z541 91),Z1432,(R u48 Z2343 48),Z3925⟩,⟨Z718,(R (R Z1657 u95 95) u128 128),Z2653,Z4006⟩,⟨(R u82 Z909 82),(R u34 Z1916 34),Z2958,(R Z4100 u124 124)⟩⟩,⟨⟨Z331,(R u91 Z1265 91),(R Z2191 u171 171),Z3632⟩,⟨Z565,Z1501,(R u63 (R u48 Z2388 48) 63),Z3945⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1737 98),Z2755,(R Z4027 u87 87)⟩,⟨(R u82 Z997 82),(R Z1984 u167 167),(R Z3042 u27 27),(R Z4119 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4149 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1088 18),Z2040,(R u125 (R Z3175 u117 117) 125)⟩,⟨Z404,(R u82 Z1329 82),(R u48 Z2236 48),Z3855⟩,⟨Z645,Z1539,Z2512,Z3967⟩,⟨Z805,(R u34 Z1802 34),(R u63 Z2824 63),Z4065⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4166,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1155 u151 151),Z2094,(R u63 Z3243 63)⟩,⟨Z486,Z1406,Z2320,Z3911⟩,⟨Z667,Z1620,(R Z2619 u179 179),Z3987⟩,⟨(R u18 (R u1 Z838 1) 18),Z1866,Z2912,Z4083⟩⟩,⟨⟨Z287,Z1226,(R u98 Z2148 98),Z3488⟩,⟨Z545,(R (R Z1469 u61 61) u157 157),Z2362,Z3930⟩,⟨Z722,(R u34 (R u1 Z1668 1) 34),Z2670,Z4012⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1936 98),Z2977,Z4104⟩⟩,⟨⟨Z344,(R u91 Z1277 91),(R Z2196 u171 171),Z3639⟩,⟨Z597,Z1509,(R u63 Z2396 63),Z3949⟩,⟨Z780,(R u98 (R Z1745 u66 66) 98),Z2776,(R Z4031 u87 87)⟩,⟨(R u82 Z1007 82),(R (R Z2005 u111 111) u119 119),Z3080,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4129,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1021,Z2011,(R Z3092 u188 188)⟩,⟨(R Z377 u136 136),(R u18 Z1297 18),(R (R Z2217 u111 111) u123 123),Z3703⟩,⟨Z613,Z1519,(R u48 Z2446 48),Z3955⟩,⟨(R u48 Z786 48),Z1780,(R Z2800 u117 117),Z4053⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4155,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1114 82),Z2053,(R (R Z3200 u61 61) u190 190)⟩,⟨(R u65 Z437 65),(R u91 Z1369 91),Z2258,Z3895⟩,⟨Z651,Z1546,(R u34 (R u18 Z2557 18) 34),Z3973⟩,⟨Z814,(R u98 Z1827 98),(R Z2880 u184 184),Z4071⟩⟩,⟨⟨(R u65 Z232 65),Z1189,Z2109,(R u63 Z3265 63)⟩,⟨Z504,(R Z1415 u27 27),(R u48 Z2330 48),(R Z3916 u124 124)⟩,⟨(R Z695 u142 142),Z1643,(R (R Z2641 u119 119) u123 123),Z3994⟩,⟨(R u82 (R u65 Z866 65) 82),Z1893,(R (R Z2938 u61 61) u185 185),(R Z4093 u117 117)⟩⟩,⟨⟨Z300,(R Z1231 u87 87),(R u98 Z2158 98),Z3498⟩,⟨Z551,(R u125 Z1483 125),Z2375,Z3936⟩,⟨Z752,(R u98 (R u65 Z1695 65) 98),(R Z2697 u124 124),(R Z4019 u87 87)⟩,⟨(R u91 Z963 91),(R u98 Z1944 98),(R Z3017 u124 124),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4141,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1057,(R u48 Z2020 48),(R Z3097 u188 188)⟩,⟨Z389,(R u18 Z1305 18),Z2223,Z3799⟩,⟨Z617,Z1528,(R (R u48 Z2456 48) u176 176),(R Z3959 u124 124)⟩,⟨(R u48 Z792 48),Z1791,(R u63 Z2811 63),Z4058⟩⟩,⟨⟨⟨Z139,(R Z4159 u117 117),Z139,Z139⟩,(R u82 Z1121 82),(R Z2063 u112 112),(R Z3229 u128 128)⟩,⟨(R u65 Z446 65),(R (R u91 Z1388 91) u95 95),(R (R Z2297 u61 61) u173 173),(R Z3900 u87 87)⟩,⟨Z656,(R u63 Z1562 63),(R u98 (R u82 Z2583 82) 98),Z3977⟩,⟨(R Z825 u112 112),(R u98 Z1837 98),Z2897,Z4075⟩⟩,⟨⟨(R u65 Z239 65),Z1197,Z2116,(R u63 Z3269 63)⟩,⟨Z512,(R u91 Z1425 91),Z2339,Z3921⟩,⟨Z711,(R (R Z1654 u95 95) u128 128),(R (R Z2646 u119 119) u123 123),Z3998⟩,⟨(R u82 Z903 82),(R u34 Z1906 34),(R u125 Z2955 125),Z4097⟩⟩,⟨⟨Z320,(R Z1259 u27 27),Z2166,Z3585⟩,⟨(R u91 Z557 91),(R u125 Z1493 125),(R Z2379 u112 112),Z3940⟩,⟨(R Z772 u111 111),(R u98 Z1732 98),(R (R Z2724 u61 61) u181 181),(R Z4023 u87 87)⟩,⟨(R u18 Z974 18),(R Z1979 u167 167),(R u63 Z3029 63),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4146,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1081 18),(R u48 Z2029 48),(R u127 (R u125 Z3162 125) 127)⟩,⟨Z401,(R u82 Z1323 82),(R u48 Z2230 48),Z3823⟩,⟨Z628,Z1534,(R (R u48 Z2461 48) u176 176),(R Z3963 u87 87)⟩,⟨(R u48 Z796 48),Z1796,(R u63 Z2820 63),Z4062⟩⟩,⟨⟨⟨Z185,(R Z4163 u124 124),Z185,Z185⟩,(R Z1152 u151 151),Z2088,(R u63 Z3236 63)⟩,⟨(R u65 Z452 65),(R (R (R u91 Z1392 91) u95 95) u123 123),(R u125 Z2308 125),Z3906⟩,⟨Z660,(R u63 Z1573 63),Z2603,(R Z3981 u87 87)⟩,⟨Z830,Z1850,(R (R Z2907 u119 119) u128 128),Z4080⟩⟩,⟨⟨Z277,Z1223,(R u34 Z2131 34),(R u63 Z3273 63)⟩,⟨Z542,Z1437,(R u48 Z2344 48),Z3927⟩,⟨Z719,Z1659,Z2655,(R Z4008 u117 117)⟩,⟨(R u82 Z910 82),(R u34 Z1918 34),(R Z2962 u123 123),Z4101⟩⟩,⟨⟨Z333,Z1267,(R Z2192 u171 171),Z3633⟩,⟨(R Z588 u140 140),Z1502,(R u63 (R u48 Z2390 48) 63),Z3946⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1739 98),Z2761,(R Z4028 u87 87)⟩,⟨(R u82 Z998 82),Z1985,Z3074,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4150 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1089 18),Z2041,Z3177⟩,⟨Z405,(R u82 Z1331 82),(R u48 Z2240 48),Z3856⟩,⟨Z646,Z1540,(R Z2537 u117 117),Z3968⟩,⟨Z806,(R u34 Z1810 34),(R u63 Z2826 63),Z4066⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4167 u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1182,Z2096,(R u63 Z3244 63)⟩,⟨Z489,Z1407,(R u125 Z2321 125),Z3912⟩,⟨Z668,(R Z1628 u160 160),(R Z2620 u179 179),Z3988⟩,⟨(R u18 (R u1 Z840 1) 18),Z1874,Z2922,Z4084⟩⟩,⟨⟨Z288,Z1227,(R u98 Z2151 98),Z3489⟩,⟨(R u91 Z546 91),(R (R Z1470 u61 61) u157 157),Z2363,Z3932⟩,⟨Z723,(R u34 (R u1 Z1669 1) 34),Z2671,(R Z4013 u124 124)⟩,⟨Z917,(R u98 Z1937 98),Z2978,Z4107⟩⟩,⟨⟨(R Z347 u87 87),Z1286,Z2198,Z3641⟩,⟨Z606,Z1510,(R u63 Z2398 63),Z3950⟩,⟨(R u48 Z781 48),Z1746,Z2778,(R (R Z4032 u87 87) u124 124)⟩,⟨(R u82 Z1008 82),(R Z2006 u111 111),Z3081,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4130,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R u48 Z2013 48),(R Z3093 u188 188)⟩,⟨Z382,(R u18 Z1299 18),(R (R Z2219 u111 111) u123 123),Z3756⟩,⟨Z614,Z1520,(R u48 Z2448 48),(R Z3956 u117 117)⟩,⟨(R u48 Z787 48),Z1781,(R Z2802 u117 117),Z4054⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4156 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1115 82),Z2056,(R (R Z3201 u61 61) u190 190)⟩,⟨(R u65 Z440 65),(R u91 Z1370 91),(R (R Z2270 u112 112) u124 124),Z3896⟩,⟨Z652,Z1548,(R u34 (R u18 Z2560 18) 34),Z3974⟩,⟨Z815,(R u98 Z1828 98),(R Z2881 u184 184),Z4072⟩⟩,⟨⟨(R u65 Z233 65),Z1190,Z2112,(R u63 Z3266 63)⟩,⟨(R Z509 u66 66),(R Z1418 u27 27),(R u48 Z2331 48),Z3917⟩,⟨Z700,Z1644,(R (R Z2642 u119 119) u123 123),Z3995⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1901 u117 117),(R u125 Z2943 125),(R Z4094 u117 117)⟩⟩,⟨⟨Z308,(R Z1232 u87 87),(R u98 Z2160 98),Z3500⟩,⟨(R u91 Z554 91),Z1490,(R Z2376 u112 112),Z3937⟩,⟨Z755,(R u34 (R Z1729 u2 2) 34),(R Z2699 u124 124),(R Z4020 u87 87)⟩,⟨(R Z966 u87 87),(R u98 Z1948 98),(R u63 Z3019 63),(R Z4112 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4142,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1071 u87 87) u117 117),(R u48 Z2025 48),(R u127 (R u125 Z3151 125) 127)⟩,⟨Z395,(R u82 Z1316 82),(R u48 Z2224 48),Z3800⟩,⟨Z618,Z1529,(R (R u48 Z2458 48) u176 176),Z3960⟩,⟨(R u48 Z793 48),Z1792,(R u63 Z2814 63),Z4059⟩⟩,⟨⟨⟨Z158,(R (R Z4160 u117 117) u124 124),Z158,Z158⟩,Z1126,Z2064,(R u63 Z3233 63)⟩,⟨(R u65 Z447 65),(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R Z2299 u61 61) u173 173),Z3902⟩,⟨Z657,(R u63 Z1563 63),(R u98 (R u82 Z2586 82) 98),Z3978⟩,⟨(R Z826 u112 112),(R u98 Z1838 98),Z2898,Z4076⟩⟩,⟨⟨Z244,Z1200,Z2117,(R u63 (R u48 Z3270 48) 63)⟩,⟨Z519,(R u91 Z1426 91),(R u48 Z2341 48),(R Z3922 u87 87)⟩,⟨Z712,(R (R Z1655 u95 95) u128 128),Z2647,Z4003⟩,⟨(R u82 Z906 82),(R u34 Z1910 34),(R u125 Z2956 125),Z4098⟩⟩,⟨⟨Z328,(R u91 Z1262 91),Z2170,Z3602⟩,⟨(R u91 Z558 91),(R Z1494 u95 95),(R Z2381 u112 112),Z3942⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1735 98),(R (R Z2726 u61 61) u181 181),(R Z4024 u87 87)⟩,⟨(R u18 Z981 18),(R Z1982 u167 167),(R u63 Z3030 63),Z4117⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4147,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1083 18),(R u48 Z2031 48),(R u127 (R u125 Z3163 125) 127)⟩,⟨Z402,(R u82 Z1325 82),Z2233,Z3847⟩,⟨Z631,Z1536,Z2488,Z3965⟩,⟨(R u48 Z797 48),Z1799,(R u63 Z2821 63),(R Z4063 u124 124)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4164,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1153 u151 151),Z2091,(R u63 Z3241 63)⟩,⟨Z455,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2311,Z3907⟩,⟨Z663,(R Z1574 u27 27),(R Z2615 u179 179),(R Z3982 u87 87)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,(R (R Z2909 u119 119) u128 128),Z4081⟩⟩,⟨⟨Z281,Z1224,(R u34 Z2132 34),(R u63 (R u48 Z3274 48) 63)⟩,⟨Z543,(R Z1446 u124 124),(R u48 Z2345 48),Z3928⟩,⟨Z720,(R u34 (R u1 Z1663 1) 34),Z2656,Z4010⟩,⟨(R u82 Z912 82),(R u34 Z1922 34),Z2965,Z4102⟩⟩,⟨⟨Z335,(R u91 Z1273 91),(R Z2193 u171 171),Z3635⟩,⟨(R Z590 u140 140),Z1503,(R u63 (R u48 Z2392 48) 63),Z3947⟩,⟨Z777,(R u98 Z1740 98),Z2767,(R (R Z4029 u87 87) u117 117)⟩,⟨(R u82 Z999 82),Z1991,Z3075,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4152,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1093 18),Z2043,Z3194⟩,⟨(R u1 Z424 1),(R u82 Z1332 82),(R u48 Z2241 48),Z3857⟩,⟨Z647,Z1541,(R Z2539 u117 117),Z3969⟩,⟨Z808,(R u34 Z1811 34),Z2859,Z4067⟩⟩,⟨⟨(R u65 Z225 65),Z1184,Z2102,(R u63 Z3245 63)⟩,⟨Z491,Z1412,(R u125 Z2322 125),(R Z3913 u117 117)⟩,⟨Z669,(R Z1629 u160 160),Z2623,Z3990⟩,⟨(R u82 (R u65 Z859 65) 82),Z1880,Z2932,Z4089⟩⟩,⟨⟨(R Z295 u66 66),Z1228,(R u98 Z2152 98),Z3493⟩,⟨Z547,(R (R Z1471 u61 61) u157 157),Z2364,Z3933⟩,⟨Z724,(R u98 (R u65 Z1689 65) 98),Z2673,(R Z4014 u124 124)⟩,⟨(R Z941 u27 27),(R u98 Z1938 98),Z2991,Z4108⟩⟩,⟨⟨(R Z349 u87 87),Z1288,Z2200,Z3661⟩,⟨Z607,Z1513,(R u63 Z2399 63),Z3951⟩,⟨Z783,Z1763,Z2793,(R Z4033 u87 87)⟩,⟨(R u82 Z1009 82),(R (R Z2008 u111 111) u119 119),Z3085,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4131 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1025,(R u48 Z2016 48),(R Z3094 u188 188)⟩,⟨Z385,(R u18 Z1302 18),(R (R Z2221 u111 111) u123 123),Z3765⟩,⟨Z615,Z1525,(R u48 Z2449 48),Z3957⟩,⟨(R u48 Z790 48),Z1789,(R Z2804 u117 117),Z4055⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4157,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1119 82),(R Z2058 u112 112),(R u125 Z3211 125)⟩,⟨(R u65 Z441 65),(R u91 Z1375 91),(R (R Z2275 u112 112) u124 124),Z3897⟩,⟨Z653,Z1551,(R u34 (R u18 Z2561 18) 34),Z3975⟩,⟨Z817,(R u98 Z1829 98),(R Z2883 u184 184),Z4073⟩⟩,⟨⟨(R u65 Z237 65),Z1191,Z2114,(R u63 (R u48 Z3267 48) 63)⟩,⟨(R Z510 u66 66),(R u91 Z1421 91),(R u48 Z2332 48),Z3918⟩,⟨Z703,Z1649,(R Z2644 u123 123),Z3996⟩,⟨(R u82 Z901 82),(R Z1903 u117 117),(R u125 Z2945 125),Z4095⟩⟩,⟨⟨Z309,(R Z1233 u87 87),(R u98 Z2161 98),Z3553⟩,⟨(R u91 Z555 91),(R u125 Z1491 125),(R Z2377 u112 112),(R Z3938 u124 124)⟩,⟨Z761,(R u98 Z1730 98),(R (R Z2721 u61 61) u181 181),(R Z4021 u87 87)⟩,⟨(R u18 Z971 18),Z1955,(R u63 Z3023 63),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4143 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1072 u87 87) u117 117),(R u48 Z2026 48),(R u127 (R u125 Z3153 125) 127)⟩,⟨Z399,(R u82 Z1319 82),(R u48 Z2228 48),Z3813⟩,⟨Z621,Z1530,(R (R u48 Z2459 48) u176 176),Z3961⟩,⟨Z794,Z1794,(R u63 Z2815 63),(R Z4060 u117 117)⟩⟩,⟨⟨⟨Z172,(R Z4161 u117 117),Z172,Z172⟩,Z1133,Z2076,(R u63 Z3234 63)⟩,⟨(R u65 Z449 65),(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R Z2300 u61 61) u173 173),Z3903⟩,⟨Z658,(R u63 Z1568 63),(R u98 (R u82 Z2587 82) 98),(R Z3979 u124 124)⟩,⟨(R Z828 u112 112),(R u98 Z1839 98),Z2904,(R Z4077 u124 124)⟩⟩,⟨⟨Z275,Z1202,(R u34 Z2122 34),(R u63 Z3271 63)⟩,⟨Z539,(R u91 Z1428 91),(R u48 Z2342 48),Z3924⟩,⟨Z716,(R (R Z1656 u95 95) u128 128),Z2652,Z4004⟩,⟨(R u82 Z907 82),(R u34 Z1911 34),(R u125 Z2957 125),(R Z4099 u124 124)⟩⟩,⟨⟨Z330,(R u91 Z1264 91),Z2173,Z3606⟩,⟨Z560,Z1500,(R u63 (R u48 Z2385 48) 63),(R Z3943 u87 87)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1736 98),Z2753,(R Z4026 u87 87)⟩,⟨(R u18 Z985 18),(R Z1983 u167 167),(R u63 Z3035 63),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4148,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1087 18),Z2034,(R u127 (R u125 Z3166 125) 127)⟩,⟨Z403,(R u82 Z1328 82),(R u48 Z2235 48),Z3854⟩,⟨Z634,Z1538,Z2499,Z3966⟩,⟨Z804,(R u34 Z1800 34),(R u63 Z2823 63),Z4064⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4165 u124 124),(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1154 u151 151),Z2093,(R u63 Z3242 63)⟩,⟨Z459,Z1394,(R u125 Z2319 125),Z3908⟩,⟨Z664,Z1606,(R Z2616 u179 179),Z3986⟩,⟨(R u18 (R u1 Z836 1) 18),Z1860,(R (R Z2910 u119 119) u128 128),Z4082⟩⟩,⟨⟨Z283,Z1225,(R u98 Z2145 98),Z3328⟩,⟨(R u91 Z544 91),Z1447,Z2361,Z3929⟩,⟨Z721,(R u34 (R u1 Z1666 1) 34),Z2665,Z4011⟩,⟨(R u82 Z914 82),(R u98 Z1932 98),Z2966,Z4103⟩⟩,⟨⟨Z341,(R u91 Z1274 91),(R Z2195 u171 171),Z3637⟩,⟨Z593,Z1504,(R u63 Z2394 63),Z3948⟩,⟨Z779,(R u98 Z1742 98),Z2768,(R Z4030 u87 87)⟩,⟨(R u82 Z1000 82),Z1997,Z3079,(R Z4122 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R Z4153 u117 117),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1094 18),Z2044,(R (R Z3198 u61 61) u190 190)⟩,⟨(R u1 Z426 1),(R u82 Z1334 82),(R u48 Z2242 48),Z3866⟩,⟨Z648,Z1542,Z2541,Z3970⟩,⟨Z809,(R u34 Z1813 34),Z2869,Z4068⟩⟩,⟨⟨(R u65 Z227 65),Z1186,Z2103,(R u63 Z3246 63)⟩,⟨Z497,Z1413,(R Z2324 u111 111),Z3914⟩,⟨Z670,(R Z1630 u160 160),Z2630,Z3991⟩,⟨(R u82 (R u65 Z862 65) 82),Z1882,(R (R Z2933 u61 61) u185 185),Z4090⟩⟩,⟨⟨(R Z296 u66 66),(R Z1229 u87 87),(R u98 Z2154 98),Z3495⟩,⟨(R u91 Z548 91),(R (R Z1473 u61 61) u157 157),Z2365,Z3934⟩,⟨Z736,(R u98 (R u65 Z1692 65) 98),Z2679,Z4016⟩,⟨(R u91 Z951 91),(R u98 Z1942 98),(R Z3013 u124 124),(R Z4109 u117 117)⟩⟩,⟨⟨(R Z352 u87 87),(R u18 Z1290 18),Z2205,Z3691⟩,⟨Z610,Z1515,(R u63 Z2401 63),Z3953⟩,⟨(R u48 Z784 48),Z1777,Z2794,Z4050⟩,⟨(R u82 Z1010 82),(R (R Z2009 u111 111) u119 119),Z3087,Z4127⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
