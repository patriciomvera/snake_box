import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 155655) (lf 7046832169) (lf 1695823) (lf 1056879)) (node (lf 113811198713999) (lf 106114751733905) (lf 1777753) (lf 113259361976336)) (node (lf 819742003734659206) (lf 66524816023593) (lf 495453140528414790) (lf 14630469667)) (node (lf 18144022470673) (lf 576496490458316832) (lf 132507057856689) (lf 786499))) (node (node (lf 13355786375) (lf 90068884532266470469812234) (lf 1712209) (lf 3350935)) (node (lf 7674566190327676371080) (lf 133603213631667) (lf 67626206978131) (lf 10201333784)) (node (lf 7969822190145161576584) (lf 7084382990303170461848) (lf 108807751456828358694338600) (lf 11677491246)) (node (lf 53330676293649) (lf 14228750536) (lf 134706483716275) (lf 16107044950))) (node (node (lf 1138699) (lf 61026184060971) (lf 1080978823225868432) (lf 3178821)) (node (lf 14161240211) (lf 7852236853) (lf 53332555702301) (lf 10469851164)) (node (lf 120407194820755) (lf 35738222026781) (lf 61030076801067) (lf 119858981978166)) (node (lf 1368227) (lf 7047094345) (lf 16712114389) (lf 868453))) (node (node (lf 918828891648401546) (lf 62126769446959) (lf 7852466261) (lf 3342697)) (node (lf 30238650327059) (lf 30239925518358) (lf 3579091739248066953248) (lf 126454441230366)) (node (lf 103914386137229) (lf 12685058205) (lf 7584210991) (lf 12483117114)) (node (lf 56628003266567) (lf 58829979639883) (lf 136905573990584) (lf 56628003266567)))) (node (node (node (lf 1335431) (lf 15637749927) (lf 4058707078566841499662) (lf 909407)) (node (lf 113811198697607) (lf 7084346957107568115856) (lf 66526963769431) (lf 9664544784)) (node (lf 84122774184073) (lf 106115288719513) (lf 128108608643239) (lf 15436374118)) (node (lf 53328528793625) (lf 12953559217) (lf 132506990543024) (lf 119860592590926))) (node (node (lf 11208417415) (lf 1417261) (lf 53331750395921) (lf 3178789)) (node (lf 7674638256168252833928) (lf 8929061901273753084066) (lf 4501428942933745811482) (lf 133051108442136)) (node (lf 50029859676187) (lf 549472143847866410) (lf 136904835915977) (lf 11677728814)) (node (lf 106113677910161) (lf 98531217785703672605851654) (lf 134156727894194) (lf 14630559834))) (node (node (lf 13624254603) (lf 495422350444281870) (lf 50033618214931) (lf 3293509)) (node (lf 86321931657363) (lf 16443154611) (lf 6510338127) (lf 10603487262)) (node (lf 120409073868939) (lf 11658617006051033448476) (lf 4058770143806306730026) (lf 12214681654)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 2039929) (lf 15435907174))) (node (node (lf 43432789811215) (lf 35737416572945) (lf 7852433429) (lf 3342709)) (node (lf 47832447049751) (lf 12282388631) (lf 1859683) (lf 136350046027806)) (node (lf 846764701413228684) (lf 1581239) (lf 7449927759) (lf 12885450816)) (node (lf 127005875314855) (lf 120410282221707) (lf 8255332443) (lf 127005875314855)))) (node (node (node (lf 89070240874630) (lf 15637881001) (lf 114912858300559) (lf 8658034753)) (node (lf 79724190736521) (lf 1466419) (lf 66526963769369) (lf 86871619387416)) (node (lf 101715094462601) (lf 136901614297241) (lf 127558852821158) (lf 16107462768)) (node (lf 35736342732825) (lf 581699) (lf 67627817787443) (lf 131955220676686))) (node (node (lf 84122371432583) (lf 7315365933) (lf 132505178595533) (lf 3326245)) (node (lf 10134659219) (lf 1482805) (lf 14698561690) (lf 100066027552796)) (node (lf 87421711769747) (lf 12685107379) (lf 136905372803241) (lf 131953073193006)) (node (lf 106113677861009) (lf 127007486173319) (lf 2007157) (lf 133055537627226))) (node (node (lf 13624369291) (lf 97318524477583) (lf 133605361344659) (lf 3162451)) (node (lf 117110136316053) (lf 12685058197) (lf 6376087583) (lf 102265185058846)) (node (lf 51131384569877) (lf 103916399599773) (lf 16175177933) (lf 105565599039546)) (node (lf 1417385) (lf 15638077641) (lf 576527280542253112) (lf 16107044970))) (node (node (lf 43433863667727) (lf 97318524493969) (lf 16443449557) (lf 83572547584016)) (node (lf 87421443301511) (lf 66524279136309) (lf 16242204834) (lf 12215148598)) (node (lf 10805829787) (lf 1532079) (lf 62129856913489) (lf 12885688384)) (node (lf 127005875298439) (lf 1679437) (lf 8255135803) (lf 127005875298439)))) (node (node (node (lf 4764917767) (lf 58827026571307) (lf 936862535504150670) (lf 3162371)) (node (lf 97316510998665) (lf 92487031319405306755432466) (lf 119311240331416) (lf 105563317338136)) (node (lf 6789122479188201341064) (lf 106115288604825) (lf 127008761233574) (lf 16644333688)) (node (lf 53330676293661) (lf 11953940565911115726914) (lf 549502933931933746) (lf 786518))) (node (node (lf 110511187435657) (lf 12684992653) (lf 132505178595473) (lf 3162411)) (node (lf 10403111059) (lf 4094107701) (lf 53332555817037) (lf 10469687324)) (node (lf 120407060603027) (lf 846779546229620890) (lf 1080992019110232232) (lf 105565330604086)) (node (lf 319523) (lf 1646665) (lf 136905641320661) (lf 868448))) (node (node (lf 86321394720907) (lf 1450033) (lf 133055538421906) (lf 3318163)) (node (lf 47830433718291) (lf 1499191) (lf 53332555800609) (lf 10603905054)) (node (lf 86322065875085) (lf 12953559221) (lf 131957301805228) (lf 119859250413626)) (node (lf 1368103) (lf 15638012041) (lf 136905641107641) (lf 136355548954736))) (node (node (lf 87420906365063) (lf 132503030849681) (lf 423386749323591750) (lf 95667175669776)) (node (lf 711652314142883974) (lf 66524279136297) (lf 1892455) (lf 12886237248)) (node (lf 10671546511) (lf 1433759) (lf 4722875450107926216752) (lf 131954281152576)) (node (lf 8486322021408760414342) (lf 15906480331) (lf 1999036) (lf 8486322021408760414342))))) (node (node (node (node (lf 9518817198302440800262) (lf 7046897705) (lf 61028331806795) (lf 1056863)) (node (lf 113810124955787) (lf 132504104607913) (lf 53332287348821) (lf 9664380944)) (node (lf 1253401) (lf 66524816023577) (lf 495453140528414758) (lf 14631067738)) (node (lf 35736342749213) (lf 576496490458251296) (lf 132507057660081) (lf 868419))) (node (node (lf 10134610055) (lf 102815948431499) (lf 62128917192783) (lf 3178773)) (node (lf 7674638247921714299016) (lf 133602945163411) (lf 4501428942933745877066) (lf 126454038577176)) (node (lf 7969822190145161560200) (lf 9150449853405433594024) (lf 136905372803303) (lf 113261375242286)) (node (lf 88521357631641) (lf 1630279) (lf 134706483585203) (lf 16241279062))) (node (node (lf 2885804043) (lf 61026184060967) (lf 1728595) (lf 3195205)) (node (lf 14161436819) (lf 12416622771) (lf 12839352759550854397980) (lf 131951865233436)) (node (lf 120407194820747) (lf 33539064438813) (lf 61030076604459) (lf 12214599734)) (node (lf 1400995) (lf 7047159881) (lf 16712114357) (lf 16107044965))) (node (node (lf 918828892453707914) (lf 62125695688721) (lf 5973385237) (lf 3285391)) (node (lf 47830836371475) (lf 12416639155) (lf 4722803383716721393696) (lf 10604068894)) (node (lf 6936696433977169445004) (lf 12684992669) (lf 7449960551) (lf 131953878499386)) (node (lf 88859811084653856798556166) (lf 58829174300683) (lf 136904768684216) (lf 88859811084653856798556166)))) (node (node (node (lf 1204363) (lf 12416589993) (lf 4058707078566841466894) (lf 70376932360286)) (node (lf 113811198828687) (lf 8855301943827497320616) (lf 53332287348761) (lf 131951059927056)) (node (lf 101715094462613) (lf 136902151184567) (lf 128108608413863) (lf 868387)) (node (lf 35736342749201) (lf 12953526449) (lf 132506722107568) (lf 13825212494))) (node (node (lf 13355901063) (lf 4094009387) (lf 62128917192777) (lf 3195173)) (node (lf 1204243) (lf 8929043885775664726162) (lf 4501428942383386017818) (lf 136349643374616)) (node (lf 50031738724379) (lf 549472143847866394) (lf 136904835915945) (lf 11677769774)) (node (lf 88521223381137) (lf 127007486189767) (lf 134156727763122) (lf 126458467762266))) (node (node (lf 10403045515) (lf 495422350444249102) (lf 102158438020455122562727954) (lf 3342661)) (node (lf 99516339626131) (lf 12685090997) (lf 6510338079) (lf 10940039198)) (node (lf 6862900449933387776138) (lf 12953559227) (lf 4501501009324950503466) (lf 131953610063926)) (node (lf 1384611) (lf 15638012103) (lf 66528305946681) (lf 131956831289446))) (node (node (lf 43433863553039) (lf 62126769446953) (lf 14564368595) (lf 3252619)) (node (lf 47832446984199) (lf 828762948696850582) (lf 63229100089443) (lf 11677319203)) (node (lf 846763051944411276) (lf 1581231) (lf 7449927727) (lf 113262583201856)) (node (lf 127004935774343) (lf 120410416439435) (lf 8255332411) (lf 127004935774343)))) (node (node (node (lf 1105927) (lf 15637749897) (lf 114912858267791) (lf 8657969249)) (node (lf 97316511015053) (lf 32439284441139) (lf 136903762026649) (lf 95667712540696)) (node (lf 101715094446217) (lf 106115288703129) (lf 1044962122311188646) (lf 16241279011)) (node (lf 53328528777241) (lf 614467) (lf 64329148424243) (lf 133054732320846))) (node (node (lf 92919001325703) (lf 15906218155) (lf 114912858316945) (lf 3162407)) (node (lf 10403094675) (lf 3825639475) (lf 14698496154) (lf 102265050841116)) (node (lf 87421711769739) (lf 12685107355) (lf 132506789159081) (lf 133052584837166)) (node (lf 864779649745649808) (lf 113263121064070) (lf 13724904574675183108148) (lf 136354072559706))) (node (node (lf 13624500363) (lf 11879702671) (lf 133055538430163) (lf 3277139)) (node (lf 954862087250813074) (lf 16443220149) (lf 6376054863) (lf 105563719991326)) (node (lf 3394471143134332141588) (lf 12685107373) (lf 16175177901) (lf 12482797626)) (node (lf 1482921) (lf 14027399305) (lf 576527279736946744) (lf 16241279082))) (node (node (lf 87420906365067) (lf 132503030849705) (lf 14564368533) (lf 85771570872336)) (node (lf 100615985504407) (lf 35737953558569) (lf 827491) (lf 12482723875)) (node (lf 10805829783) (lf 1532063) (lf 62129856716849) (lf 12885729344)) (node (lf 6715398561535624495238) (lf 6241787981) (lf 16443613373) (lf 6715398561535624495238)))) (node (node (node (lf 9597689991) (lf 58827831877675) (lf 114363102478478) (lf 3187075)) (node (lf 114910844559501) (lf 133602945179827) (lf 136354006204568) (lf 113259898847256)) (node (lf 7969714099905612644488) (lf 136902151184553) (lf 1908841) (lf 100067235512366)) (node (lf 35736342700049) (lf 1679561) (lf 549502933931802674) (lf 827478))) (node (node (lf 110512261243017) (lf 15906349229) (lf 132505178579089) (lf 3162419)) (node (lf 12013723795) (lf 3825639445) (lf 53332555816989) (lf 119857237147676)) (node (lf 102814874558603) (lf 1548349) (lf 1117020816129196200) (lf 12214362166)) (node (lf 352291) (lf 5436416071) (lf 136905641320629) (lf 16107044960))) (node (node (lf 112709673787531) (lf 35737416622125) (lf 1744981) (lf 3162467)) (node (lf 30238650343447) (lf 30790016974886) (lf 53332555735073) (lf 119857371365406)) (node (lf 103914386186389) (lf 106115557073053) (lf 7584211051) (lf 12483035194)) (node (lf 30239724216359) (lf 8560262142083443769480) (lf 136904835801273) (lf 136355683172466))) (node (node (lf 96216999387271) (lf 106114751766673) (lf 423386749323591702) (lf 100065222246416)) (node (lf 819742003801809042) (lf 66524279136281) (lf 57731273482311) (lf 13825761358)) (node (lf 720663361889681550) (lf 864793395251757214) (lf 4722875450107926020144) (lf 133053792796736)) (node (lf 1384489) (lf 13758980237) (lf 1933500) (lf 1384489))))) (node (node (node (node (lf 1138823) (lf 11879653543) (lf 61028331806791) (lf 1007727)) (node (lf 113811198697611) (lf 132503030800529) (lf 66526426882133) (lf 119856431841296)) (node (lf 3246879176145877778452) (lf 101717107974297) (lf 495452590436827174) (lf 786467)) (node (lf 53328528793629) (lf 576496490189815840) (lf 132506990739664) (lf 16241279043))) (node (node (lf 11208351879) (lf 783720904639398026) (lf 53331750412305) (lf 3277077)) (node (lf 7674638256168252850316) (lf 133603213598867) (lf 3468402267056396386330) (lf 10201415704)) (node (lf 1269787) (lf 1531963) (lf 132506789404873) (lf 11677646894)) (node (lf 88521357631633) (lf 56630687899719) (lf 133605898215603) (lf 16643981398))) (node (node (lf 9597722763) (lf 61026049810471) (lf 63227757764691) (lf 3227973)) (node (lf 7748434236364146507923) (lf 12685058227) (lf 6510338139) (lf 133051376877596)) (node (lf 120409073901723) (lf 35738221977629) (lf 4501501009324950700106) (lf 12214640694)) (node (lf 1466531) (lf 7047028745) (lf 16443416757) (lf 16241279077))) (node (node (lf 1171471) (lf 35737416605713) (lf 7852499029) (lf 3277173)) (node (lf 47832446984211) (lf 12416639143) (lf 4722803383716721328160) (lf 131951999451166)) (node (lf 720662262378037388) (lf 7084401006900703232156) (lf 7449960527) (lf 133053390143546)) (node (lf 127005338443943) (lf 120410416455883) (lf 1121530463204868280) (lf 127005338443943)))) (node (node (node (lf 1335435) (lf 11879653513) (lf 4058707078016750108686) (lf 8658034801)) (node (lf 6420178585566483398790) (lf 8855301943827497320592) (lf 66526426882121) (lf 133050571571216)) (node (lf 119307280507029) (lf 101717107875993) (lf 127008828350631) (lf 1335402)) (node (lf 53328528793617) (lf 12953460897) (lf 1085497268139327664) (lf 126457662455886))) (node (node (lf 13356032135) (lf 4094042157) (lf 53331750363153) (lf 3260709)) (node (lf 3422724115) (lf 8929061900174174208146) (lf 120410684874907) (lf 86871887822876)) (node (lf 50029859659787) (lf 549472143847800858) (lf 128108608430249) (lf 126455514972206)) (node (lf 106113677893785) (lf 113812943986823) (lf 1099011914909499570) (lf 14630600794))) (node (node (lf 11476787339) (lf 495421800352890894) (lf 133605361361107) (lf 3162439)) (node (lf 99516339658901) (lf 12416622741) (lf 6376087639) (lf 95668115193886)) (node (lf 8043618172539877081226) (lf 103916399665309) (lf 4501501008774590709802) (lf 133053121708086)) (node (lf 1417379) (lf 13490512009) (lf 576527280542384216) (lf 133056342933606))) (node (node (lf 25840603750411) (lf 62126769446929) (lf 16443416787) (lf 3187075)) (node (lf 87421443301523) (lf 1515577) (lf 106993846205060452603936802) (lf 11678277678)) (node (lf 846764701413179532) (lf 1581215) (lf 7449731119) (lf 12885606464)) (node (lf 127005875364007) (lf 113263389532298) (lf 8255266907) (lf 127005875364007)))) (node (node (node (lf 2617319431) (lf 8560118009301034123400) (lf 113813078204559) (lf 8657969217)) (node (lf 114908697059469) (lf 32439284424723) (lf 136903761928345) (lf 100065759117336)) (node (lf 119307280490633) (lf 136902151184565) (lf 1044962122311188646) (lf 16241680498)) (node (lf 35736342732817) (lf 680003) (lf 63228563054643) (lf 136353267253326))) (node (node (lf 110511187370119) (lf 12685025453) (lf 132505178595529) (lf 3211559)) (node (lf 12013707411) (lf 4094074931) (lf 120410617757850) (lf 105563585773596)) (node (lf 120407194837147) (lf 103916399648923) (lf 136904835670185) (lf 136351119769646)) (node (lf 864779649745617040) (lf 1035941177416278150) (lf 13724918087123332661300) (lf 827488))) (node (node (lf 7453250302387237781643) (lf 11745419407) (lf 119860996235410) (lf 3293523)) (node (lf 954862087519248530) (lf 16443154581) (lf 6376054815) (lf 10603749406)) (node (lf 3394471143134332141580) (lf 12685107357) (lf 132507057627309) (lf 113262180548666)) (node (lf 1482925) (lf 15638143177) (lf 136905641238745) (lf 16643981418))) (node (node (lf 96216999387275) (lf 106114751783057) (lf 16443416725) (lf 86871082516496)) (node (lf 100615582834823) (lf 35737953558553) (lf 860261) (lf 12483584058)) (node (lf 10805829775) (lf 1499311) (lf 62129722499121) (lf 126456722931776)) (node (lf 8486322024707362447522) (lf 5436448781) (lf 1999084) (lf 8486322024707362447522)))) (node (node (node (lf 10134560903) (lf 58827831894059) (lf 114363102445710) (lf 3285391)) (node (lf 114910844690577) (lf 133603213615283) (lf 136354006106264) (lf 10201251864)) (node (lf 7969822190145161576596) (lf 136902151184537) (lf 66528037642343) (lf 102266258800686)) (node (lf 53328528744465) (lf 1745097) (lf 549502383035138098) (lf 15435874390))) (node (node (lf 900812294115631238) (lf 15906218125) (lf 132505178546321) (lf 3277107)) (node (lf 14161207443) (lf 7852204085) (lf 51133398229021) (lf 10469769244)) (node (lf 120407060603019) (lf 35738222026805) (lf 1117024664621220008) (lf 113261912113206)) (node (lf 417827) (lf 7047028807) (lf 16443662549) (lf 16241279072))) (node (node (lf 95118293082253) (lf 35737416622121) (lf 6241820755) (lf 3211625)) (node (lf 47830836387863) (lf 30790016974870) (lf 53332287299617) (lf 10603986974)) (node (lf 103914386186381) (lf 12953559213) (lf 7584211047) (lf 12483076154)) (node (lf 56628003282983) (lf 1663051) (lf 136905574121688) (lf 56628003282983))) (node (node (lf 113809185431687) (lf 132504104607917) (lf 423386749323493398) (lf 102264245534736)) (node (lf 819738705199775878) (lf 66524816023605) (lf 57731273252903) (lf 704547)) (node (lf 1318945) (lf 1581121) (lf 4722875450107657584688) (lf 136352327729216)) (node (lf 3288670247) (lf 15906513101) (lf 16376496316) (lf 3288670247))))) (node (node (node (node (lf 1204359) (lf 12416524455) (lf 4058707078566841499718) (lf 1007711)) (node (lf 113810124955783) (lf 132504104607889) (lf 53332287348809) (lf 9664462864)) (node (lf 3246879176145877778440) (lf 136901614297269) (lf 128108608643271) (lf 1335392)) (node (lf 35736342749209) (lf 12953559225) (lf 132506990739632) (lf 13825130574))) (node (node (lf 13355835527) (lf 837764100167843978) (lf 62128917192781) (lf 3293461)) (node (lf 7674638256168252850312) (lf 6863008549520194945170) (lf 4501428942933745877018) (lf 131951596797976)) (node (lf 32437673631771) (lf 67624059232299) (lf 132506789404841) (lf 119858445107246)) (node (lf 88521357598865) (lf 56630687948871) (lf 134156727894226) (lf 14630518874))) (node (node (lf 10403029131) (lf 495422350444281894) (lf 63228026216531) (lf 3260741)) (node (lf 10182981059645553156114) (lf 12148170901) (lf 6510338135) (lf 136349911810076)) (node (lf 120409073868947) (lf 35738221912093) (lf 4501501009324950700074) (lf 126456051843126)) (node (lf 1859747) (lf 14027399367) (lf 1117027414004367540) (lf 16643981413))) (node (node (lf 25840603766799) (lf 62126769446957) (lf 6241820693) (lf 3309941)) (node (lf 47830836371463) (lf 12282388647) (lf 4722803383716452892704) (lf 133051511095326)) (node (lf 846764701413228692) (lf 1581243) (lf 7449960495) (lf 136351925076026)) (node (lf 100616656707719) (lf 113813212455051) (lf 8255332459) (lf 100616656707719)))) (node (node (node (lf 1335443) (lf 15637815465) (lf 114912858300615) (lf 8658034785)) (node (lf 2951695242168969052172) (lf 8855301943827497287824) (lf 66526426882073) (lf 136349106503696)) (node (lf 119307817394327) (lf 136901614297257) (lf 127558852821190) (lf 16107044899)) (node (lf 53330676293663) (lf 869298094524989600) (lf 1990771) (lf 13825294414))) (node (node (lf 7305658333200028598407) (lf 3288702989) (lf 62128917192721) (lf 3309861)) (node (lf 5570453523) (lf 8929061901273685835922) (lf 14698561738) (lf 95667980976156)) (node (lf 50031738740763) (lf 549471593488007194) (lf 136905372803273) (lf 11677810734)) (node (lf 106113677893777) (lf 127007083520135) (lf 133605831098546) (lf 131956025983066))) (node (node (lf 13624270987) (lf 11879702695) (lf 120410819158163) (lf 3293511)) (node (lf 117108525703317) (lf 16443187381) (lf 6376087631) (lf 100066161770526)) (node (lf 1286173) (lf 12685107381) (lf 1941613) (lf 136351656640566)) (node (lf 1482915) (lf 14564335817) (lf 576527280542384184) (lf 136354877866086))) (node (node (lf 25840603750407) (lf 132503030849709) (lf 14295916693) (lf 3219847)) (node (lf 100615582834835) (lf 35737953558581) (lf 15436898466) (lf 12214255651)) (node (lf 1302559) (lf 1532087) (lf 1974385) (lf 119859653066816)) (node (lf 127005338427527) (lf 119860459298954) (lf 8255266875) (lf 127005338427527)))) (node (node (node (lf 2617434119) (lf 1400875) (lf 114363102478534) (lf 8657838145)) (node (lf 114910844559503) (lf 63225878470707) (lf 136354006204616) (lf 102264782405656)) (node (lf 119309428007061) (lf 136901614280857) (lf 127558852591782) (lf 16643981347)) (node (lf 53328528777233) (lf 811075) (lf 549502933931933778) (lf 14630469718))) (node (node (lf 92919001391241) (lf 15906250925) (lf 114912858284177) (lf 3309863)) (node (lf 14161191059) (lf 7852171315) (lf 53332555817045) (lf 113260167282716)) (node (lf 102814874558611) (lf 12550824091) (lf 1117024664621465800) (lf 102266795671606)) (node (lf 864779649611399312) (lf 126457260597382) (lf 16712114419) (lf 15435874400))) (node (node (lf 1155085) (lf 792729753094504590) (lf 133055135768722) (lf 3244381)) (node (lf 1237015) (lf 9002857885867424759956) (lf 6375989279) (lf 113260301500446)) (node (lf 88521223397525) (lf 106115557138589) (lf 15906480301) (lf 12482953274)) (node (lf 98967590600866) (lf 14564270217) (lf 136905641238713) (lf 133057014022256))) (node (node (lf 113809185431691) (lf 132504104607919) (lf 1098997070630109332) (lf 10939924496)) (node (lf 100615985488007) (lf 66524816023607) (lf 958565) (lf 12885426211)) (node (lf 10671579287) (lf 1499295) (lf 4722875450107926216784) (lf 12885770304)) (node (lf 8486285992611741450374) (lf 14027432139) (lf 16376496316) (lf 8486285992611741450374)))) (node (node (node (lf 11208302727) (lf 58827026554891) (lf 113813011087502) (lf 3293443)) (node (lf 6493974569610265067656) (lf 133602810945683) (lf 1794139) (lf 119856968712216)) (node (lf 7969822186296669536392) (lf 136901614182553) (lf 108807456308923179341512744) (lf 105564793733166)) (node (lf 53330676293657) (lf 1745101) (lf 134706483716307) (lf 868438))) (node (node (lf 900812294652502150) (lf 1433647) (lf 941365585509941392) (lf 3277117)) (node (lf 12013756563) (lf 4094074901) (lf 53332555767837) (lf 126454307012636)) (node (lf 120409073885339) (lf 35738222026797) (lf 67627280850987) (lf 12214517814)) (node (lf 811043) (lf 5973352521) (lf 16443662517) (lf 16643981408))) (node (node (lf 112710479126669) (lf 35737416622097) (lf 7852433491) (lf 3309929)) (node (lf 47832447000599) (lf 30790016876566) (lf 4722803383716721393744) (lf 10604027934)) (node (lf 103914654638229) (lf 12953559197) (lf 7584211023) (lf 126456320278586)) (node (lf 56628540203047) (lf 50033081294923) (lf 136905574121656) (lf 56628540203047))) (node (node (lf 113810124972175) (lf 132503030833297) (lf 423386199232135190) (lf 105562780467216)) (node (lf 819742003801809030) (lf 35737953443865) (lf 61029808365639) (lf 1335382)) (node (lf 18144022470681) (lf 576496490458316848) (lf 132507057856721) (lf 704579)) (node (lf 3825606697) (lf 15906480269) (lf 1056891) (lf 3825606697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f7634382630e51 0x1f7e131826d0e3d 0x1f7c33c82610cfd 0x1f861e783a08fbf) (w 0x1f8e20f83c70835 0x1f963e585610e59 0x1f942ae856b0e61 0x1f9e12f83848fcb)) (q (w 0x1efa282c1df0a09 0xe0a3f4c7b70a3a 0x10cc20d47eb8682 0x9b41c247ed8102) (w 0x1fc6097875a8fdf 0x17423f9c51d0b99 0x132c27347f585ee 0x182a3fcc18f0fef))) (q (q (w 0xbdc16d47fb8be2 0x1ffe104853c8ffb 0x1074400c3f70fc1 0x10cc21b83a09007) (w 0x201e1d18478900b 0x139a404c1df048d 0x9841c2480b8842 0x1ebc25d86c2901b)) (q (w 0x20461a086c2901f 0x1d62409c2ed0ba1 0x1f2a40ac5ed0bde 0x1e5a40bc55b0ac6) (w 0x1e9a40cc4c5098e 0x206640c8799099a 0x922401c803083d 0x62c343481b843a)))) (q (q (q (w 0x1224273481d831e 0x7141528010903f 0x18ee336863a854b 0x20861e5850b0a75) (w 0xf1c1da84310741 0x208e193824c876b 0x5a2412c2c3054d 0x16dc2d5482786be)) (q (w 0x20ae29785dc9053 0x20b61b6836b0d99 0x462417c6ff0021 0x185c3694831861a) (w 0x185c35048338dba 0x185c3ad48358d32 0x185c3b748378ea2 0x1c0c00848398f4e))) (q (q (w 0x1be637c80108e07 0x42383c7070021 0x188432546f58dea 0x12ca41dc6310732) (w 0x20c3c5483d87ca 0x134c3cc483f8e0e 0x22c39448418992 0x131c3b648438f16)) (q (w 0x22c39248458ee2 0x210e42184c70f0e 0x211e39284c70e51 0x212636b84d50f0d) (w 0x212426b84d30db1 0x212e05c81009093 0x1e92378c6f10021 0x21363b6873f05ee))))) (q (q (q (q (w 0x1d0c39f84890e9d 0x1dc417b87be909f 0x187431e48518e86 0x75a30ec62d0532) (w 0x19041cc46ff8dfe 0x15842b5851e8c83 0x724310863090a7 0xe6415d864b0c43)) (q (w 0x18c61f584b28577 0x178242ac0bd0961 0x131c36e48578b6e 0x131c3ab485989aa) (w 0x15442c2485b8eb6 0x217e2db85a890bb 0x1df2430c5b70bb9 0x1ba2431c60d0c2a))) (q (q (w 0x1efa432c6dd0c1e 0x1622433c60d0c26 0x183c3be48698aa2 0x18443df486b8ee2) (w 0x145a435c86b0c2e 0x21be0f2886d8a4e 0x21c63a1860f0e9d 0x107420b804f0119)) (q (w 0x1d842f887ac811b 0xfac2574815902a 0x1b942ad86e290e7 0x1b5c2b286e290eb) (w 0x1c7c2b6876a90ef 0x1bb6376801090f3 0x1b6237dc6fb0021 0x216642c87990996)))) (q (q (q (w 0x21ee37384eb0dc5 0x1e9a163c2c701a9 0x1f3a43ec6bd0252 0x162a43fc7b70c1e) (w 0x7040fb43b5876a 0x814104858a83ef 0x161c1e8853a9103 0x15743e848838b12)) (q (w 0x183c3ec48858ac6 0x162a433c8670f76 0x1cc2443c3cf07aa 0x1cba444c7d10ace) (w 0x222644485610ab6 0x222e39284890e69 0x1ca4446c5670f71 0x10d429283da911f))) (q (q (w 0x224e1d8841c9123 0x174244ac21d0659 0xa5c1954897891e 0x7440ea83229133) (w 0x227610582889137 0x227e3a081df0f55 0x15ea450c4910ba1 0x1072451c42f04c6)) (q (w 0x19b430c48a58842 0x229e0e480030c52 0x162210cc219043e 0x11cc06a421f84b2) (w 0xf5e1eb803c9153 0x22ae3ea82f70eed 0x186630d86190005 0x228230dc3c7076d)))))) (q (q (q (q (q (w 0xac20e48a185f6 0x22be14b8328915b 0x106a458c2f505bd 0xcb230dc41f0c36) (w 0x9641c148b3842e 0x22de14882dc916b 0xb7a45cc33b0701 0x9641c248bb83b2)) (q (w 0xbd417b86aa917b 0x7d60e081f4917f 0x23063b3821d0e69 0x230e38d82f70e3d) (w 0xb7a462c1450961 0xbec2e848c783be 0x232e21a83a09193 0x1a72466c1df0499))) (q (q (w 0x1e1a467c84505ea 0x234e3c588d1898e 0x17d246ac2f70709 0xd041c048d78b62) (w 0xb6a46dc60311b3 0xcec2fc48dd852e 0x1b4a470c5b111bf 0x98c12448e385ee)) (q (w 0x234e42088d291cb 0x92a473c4710b8d 0x36c16e48e983be 0x23b614b82dc91d7) (w 0x23be2cb854f11ad 0x12c2478c5b10bf1 0xb4c2fa48f3828e 0x153c2fa48f58bf6)))) (q (q (q (w 0x23e6236845691ef 0x107247dc281013d 0x160c2ac48fd886a 0x24060d3868291ff) (w 0xe0a481c5250b09 0x153c2c249058676 0x242612c858a920f 0x1742328c66d0ca1)) (q (w 0x17042fc490b8b62 0x1cc412f868a921b 0x1df2487c23f04c2 0x12c20d491185f6) (w 0x106a48ac4b31227 0xb420c49178116 0x83c29d4919804a 0xe8229dc5850b12))) (q (q (w 0xb141b2491b88e2 0x247e06084ae923b 0xa3614781d10519 0x1512147c2970b35) (w 0x14742bc48ef91de 0x248e16183209243 0x17742f082110a71 0x72e0e58010924b)) (q (w 0x722493c3d10741 0xcec2fd483b9076 0x24ae23885f49253 0xeca496c1df05c1) (w 0x10bc273492f8792 0x5ec028841e9263 0x113425849338106 0x24de2ff8380926b))))) (q (q (q (q (w 0x17fc49cc48b09c5 0x8442f0493b8c0e 0x19c33d493d8bba 0x18740e4493f8e36) (w 0x250615b85910c3b 0x15624a1c60708f5 0xf1c28b49458476 0x8ec2fa494787a2)) (q (w 0x1441f649498bf2 0x171a4a5c4b1095e 0xe024a6c2c90b46 0x1854305494f8c22) (w 0x254e2d885cc92a3 0xfa4aac2830b0d 0x162a01fc021079a 0x4bc25443cd8a46))) (q (q (w 0x96428d858a92af 0xc0c1c285d312b3 0x257621284e692b7 0x257e06e848b08f9) (w 0x23620e80250119 0x182a489c0511225 0x108c2bb49618ada 0x259606f847c92c7)) (q (w 0x4624b3c4250811 0x3a423e4969819e 0x25b625d84e292d7 0x25be0f485270a21) (w 0xe624b8c1850d5d 0x25c4271464b8c96 0x25ce2de85a692e3 0x14023f9c7f30e61)))) (q (q (q (w 0x1cb439887e50a3a 0x25de0cf838092eb 0x17724bcc82d0e3d 0x634273497b8afe) (w 0x1fce3f9872c92fb 0x105a4bfc3a7080d 0x137a4c0c41b004e 0x123c46449838842)) (q (w 0x19e403f86cc9193 0x105c4c083b6930b 0x26261b4871e930f 0x11f24c5c4230af5) (w 0x4bc253498d81ba 0x26460c786cc931f 0x11e24b1c61312c5 0xf742514993874e))) (q (q (w 0x192432c86668947 0x138a4cac3990b66 0x81c2f149979116 0x14424ccc52b0a22) (w 0xe624cdc52b03d2 0xb41d946458c8a 0x14624cec50f0a22 0x1ffc28c499f8762)) (q (w 0x148c2ee47ff8a1e 0x268e012841c9343 0x17d24d2c19f09cd 0x6844bc49a78b6e) (w 0x68433c49a9831a 0x26b64d486789357 0xe02324c6490731 0x18342e649af8322))))))) (q (q (q (q (q (q (w 0x67c4bc49b18a3a 0x26d627189b38312 0x26160c781a11309 0x19e24dbc3830e3d) (w 0x63c0c6871f050e 0x26ee07482dc9373 0x14024abc5f112ad 0x1840b549bd874e)) (q (w 0x27062de85f4937f 0x16124e1c0e90e35 0x1fcc39a49c58a46 0x271e17a83848fe7) (w 0x13ba163c0b5058d 0x71415644ef838e 0x7ce0e081f2855b 0xaaa278c1c709e1))) (q (q (w 0x70c11342ab838a 0x70e0e18224844f 0xaba0fcc1c103f1 0x7141544225838a) (w 0xa9e0e282a68553 0x147a157c1c51049 0x13dc2d9451f89ea 0x1fe630b87f88b67)) (q (w 0x1482110c1bb0441 0x13dc2da452189ea 0xa660de82988b6b 0x78a225c3950895) (w 0xe441d441e38372 0x6fe0df84ec8753 0x214a276c84310b1 0xeac448482589ea)))) (q (q (q (w 0x214e30788a09087 0x2502448c6131261 0x6ec10c48a189ee 0x24c6263847c8433) (w 0x25724a0c61709c5 0x132c4af495d89ae 0x272626284a692bf 0xa4b2c48b12c9)) (q (w 0x18a40e440038c3e 0x18a631581c88c3f 0x722315c62d0391 0x190c1cc41c98c5e) (w 0xe6632383988c5b 0x1932317c66d0cb5 0x19b431946438cda 0x18e633686388c67))) (q (q (w 0x18b2314c66f0c51 0x19ac322462d8cde 0x18ae331862a8c8b 0x189a1ccc6630731) (w 0x196432746278cb2 0x193632c86548c8f 0x1922001c6590005 0x70400846498cb2)) (q (w 0x73e0e780108383 0x420e3c1c70021 0x73400841c5838a 0x193e3658010839b) (w 0x4232ac7090021 0x1c4400846598e2a 0x198e38c80108cb7 0x42335c70d0021))))) (q (q (q (q (w 0x240eb40118cee 0x3600681d68013 0x6fa007c00f03ad 0x20820dfc4f3072e) (w 0x11b44a641d78412 0x13b642084ec89e7 0x2282336c3fd11fd 0x13444ab41bd837a)) (q (w 0x19de0c6895c8cdf 0x208a365c4d512d5 0x121432447098c0a 0xe8c20b470d891a) (w 0x1c5606184548e23 0x15da38cc3e112fd 0x158c38c482191ee 0x208e22689728e33))) (q (q (w 0x210600680090389 0x182a450c5630c15 0x1c542d448f78bda 0x23fe2a885f48e2b) (w 0x12ca4a6c5510a75 0x3a423d495787d2 0x1cb24b5c6cd12bb 0x37c23d497f9142)) (q (w 0x27361f289869397 0x7224e7c5b70b4d 0x11b42d749d18e1a 0x222430549d38b52) (w 0x275e2b2860a93ab 0x107420b804f07dd 0x25164a285f893b3 0x275c39749db8bea)))) (q (q (q (w 0x277e1d886ec93bb 0x23da4f0c0bd08a9 0x162247bc72f1112 0x2437649e3917a) (w 0x17ea4f2c00d001e 0xda44e149e78696 0x17bc30549c3905a 0xa224f5c71d13d3)) (q (w 0x16242fd8527046a 0x253a4f6c5510b0a 0x106a4f7c5fb0676 0xfdc25749f187ca) (w 0x2176291885c93e7 0x182a4fac4eb0b2d 0xc6c4f249f78bd2 0x4ac25349f9862a))) (q (q (w 0x141db841c93f7 0x261c1f789fd809e 0x15de2a7857693ff 0x17e2500c55f0c15) (w 0x36c4764a0388da 0x281e1aa85f8940b 0x1742504c8b90bf1 0x147a505c38111c2)) (q (w 0x264a506c6290cba 0x110c23c4993888e 0x28462758544941f 0x179c4ea4a138a9e) (w 0x276a50ac7330e5e 0xbb41c24a1788da 0x244c4c086ec9433 0x179c4eb4a1b895a)))))) (q (q (q (q (q (w 0x182a50ec7330e5e 0xf842034a1f8bd6 0xd7c0b344078aca 0x50c0a086ec9443) (w 0x289616589e49447 0x17d2513c5c113b5 0xf742574a298b82 0xb4c2e34a2b8886)) (q (w 0xe0a516c5f50bf6 0x161412c843b1356 0x1c7c4f285270b0e 0x16fc19d835f06c6) (w 0x1abc2a885f50bf6 0x6644a049ab8976 0x28be0ec85109283 0x2842518c2030a3d))) (q (q (w 0xd7c2fd4a3387c2 0x6140c786af0e3e 0x162411a85fa946b 0x28e61cf8496946f) (w 0x279251dc92b1459 0x67c3494a3d84fe 0x2906292850e947f 0x1612483c51b120d)) (q (w 0x161a521c3cb078e 0x162a522c58907a2 0x15441d04a47850e 0x292e45a85869493) (w 0xaf62e982bd0b65 0x1732526c1e90a2d 0x6644bc42bd857a 0x28c42e84979830a)))) (q (q (q (w 0x18b432e8a318b9a 0x191432b84c28c5b 0x191622185a68987 0x28f232bc3570019) (w 0x18843304a3d8a4e 0x293e0c783808cc3 0x5ea528c0410c31 0x19e4078813500f2)) (q (w 0x6640d086930d5e 0x1c7c366817d1366 0xf2c2884a53905a 0xccc2fd4a558a32) (w 0x296621184e694af 0x12bc4a583f914ad 0x17bc38e84010962 0x25aa52dc9dd0e5e))) (q (q (w 0x1c941b7871b06e6 0x1cbc2f7871d1116 0x25ae52d89dd0886 0x70a52dc2ed0701) (w 0x161252ec23300a6 0x17b43974a5f8842 0x25ae4ee896b0e4e 0x115a062c0c90189)) (q (w 0xe0a4eec4b30182 0xddc38f86cd0306 0x15445164a6186d2 0x3041f684b294c7) (w 0x29964a584570016 0x3524b5c96b0e51 0x2c609081230162 0x1022533c35313c9))))) (q (q (q (q (w 0xb40f94a6987c2 0x110c1ee88ee94d7 0x143a477c4b10966 0xb94535c51114d6) (w 0x29b628889990bc6 0x143a537c52f0741 0xf244ce4a718a52 0x124c1d04a738a1e)) (q (w 0x27742574a75892a 0x29de09c84b093bb 0x29ca53cc52314d9 0x17544104a7b8a46) (w 0xc1c2ef48218a36 0xd4c2fd4a7d8b86 0x170c1a785f894ff 0x2a0e1ce8a649503))) (q (q (w 0x178a542c51b0a1d 0xdc0904a87861e 0x28fe51f871e9513 0x2a2e1b0836313c9) (w 0x17f2546c5570bf5 0x266453545778aee 0x2a4622885ae951f 0x2a4e2aa827f0b19)) (q (w 0x12ec2fc8a8b0d5d 0xd740cc871e952b 0xb2c54589e50d5e 0x15de2728577152f) (w 0xa9a54cc52309dd 0xb0c05f82e3066e 0x12ba54dc5df0b56 0x108c4104a9d87f2)))) (q (q (q (w 0x16aa410c5230e62 0x1a4a54fc5bb053a 0x279438f831f12ee 0x177c17682cb13f2) (w 0x17e419d823b1042 0x15942db8729134e 0x20864b58a1d0e5e 0x13bc1d38a0f0b4d)) (q (w 0x16dc39288210e5a 0x20864b58a1d0902 0x27944fc8317147d 0x2a8602e809e947f) (w 0x2a5c551c5530bed 0xb2c5334a3f947e 0xe842a889a694cf 0x2892553c44d154b))) (q (q (w 0x17844d385f90476 0x287441085b7127a 0x1c542d3482192d6 0x1c461ee87108e2b) (w 0x158c44485230e59 0x148c4ea496b8e5e 0x28962238478943b 0x2aa620b83c9130d)) (q (w 0x1614349855114e9 0x120427188891366 0x17a4305898312d6 0x25ae24087330e52) (w 0xe84555c3e513b9 0x26d2556c4950926 0x1c9c55686930902 0x1ca4410872312d6)))))))) (q (q (q (q (q (q (q (w 0x2abe275850092d7 0x2ac61ce85c11249 0xe82559c077083d 0x1dc3764ab588da) (w 0xadc2da4ab780fa 0xe822cbc5970b3a 0x122c4da4ab98b82 0x272e24589ca936b)) (q (w 0x2a3a55dc2e503e5 0x2874547c5e30622 0x179c2458a1d8d26 0x26cc50e4abd8e5e) (w 0x1cbc2f38abd09c6 0x12bc2278ab6943b 0xe8255ec41b13ba 0xe7c5554a27944e))) (q (q (w 0x14a42918a271557 0x2872536c4f114da 0x1ccc394872509e2 0x28a41d0496b92d6) (w 0xcec54b89b6943b 0x15dc2fb831d0aea 0x22822bac54f0bc2 0x2286399872f0bce)) (q (w 0x17dc3498a971271 0x15d62a785e10aea 0x25ac450c8a10e59 0x25ae40384169273) (w 0x11ec23c80190751 0x136026841a9453 0x138c4d48abd0cf1 0x1b3254bc8210e46)))) (q (q (q (w 0x30450d497192e2 0x25ac22384a29437 0x2084391872f0bce 0x128e4c18727088e) (w 0x25ae3998725152e 0x944c2898903e5 0x1464287841d0412 0x2626410872309c6)) (q (w 0x12c409c814112e1 0xeac37683a1089e 0xf941f589890762 0x128c410872312d6) (w 0x128e39984f10e4a 0x146c2bf88d70b99 0x222c4c184a291af 0x25fa251c9390e52))) (q (q (w 0x228249cc72f0bce 0xd644f244a38946 0x9ac31048a186ba 0x22842fc426784ce) (w 0x25c64c8871e92d7 0x1bb24c4c36906ee 0xff450d4991875a 0xd9c1b98970952f)) (q (w 0x1c8c403841c92e3 0x25144d34abd9042 0x1aba4a2c5b707ca 0x1144366818514ee) (w 0x12c255fcab700fe 0x2b0e2d58ac1817e 0xe8437685bd089a 0xec41d583eb07ca))))) (q (q (q (q (w 0x19e455f841d0836 0x138c26f8421085e 0x208439188f70e4e 0x137e25187310e52) (w 0x25c438e89e90e5d 0x1ca426f87e509c6 0xb6c07581e289bf 0x188431b82b505ba)) (q (w 0x9ac1c086490c96 0x15dc2bc84dd084e 0x1bac390872b0aea 0x121c2ee851b05da) (w 0x1c6c18e871f0906 0xc5c4f282290622 0x24f42f0848b0d26 0x1ca427c87250902))) (q (q (w 0x128c2db84df0e62 0x105a135c8890e6a 0x27542f68727128a 0x9ac49283cb07a2) (w 0x1cd42db85dd0e5e 0x120425188210e46 0x1724445426b89be 0x9ae39484df04d6)) (q (w 0x1a4a213c4311195 0x162a26ec495136a 0x148c2ef84df8416 0x154c16284ef13ca) (w 0x24ac2fc85ab0b4e 0x16dc47f83a108d6 0x120439284dd1306 0x16dc4bd89a689bb)))) (q (q (q (w 0x24f451f84e28aeb 0x15de26e85b70bc2 0x162431bc2350bed 0xc5c4f285530dd7) (w 0x15dc392848b0d26 0x13742f0893d0aea 0x128c39487350b6e 0xe6c51c44dd84d6)) (q (w 0x15de1ea84968aeb 0x261438f8a471359 0x232e1e483d5083a 0x2552492c2c5054d) (w 0x17244cb49458a4e 0x1b342a88a349307 0x107455f807f13b2 0x16fc51e49978872))) (q (q (w 0x23fc2c285890a76 0x17e24dac4390aa2 0xa144f28a39858a 0x141c2c2858b0aa6) (w 0x13bc2de85ab0b4e 0xe842de8a0f0b4e 0x222c4cb83a3136a 0x26a433c84390e4a)) (q (w 0x208439185c91306 0x16fc14f85aa8a0f 0x220401289e50dda 0x14942c285170aa6) (w 0x107455f89d8853f 0x2af24cbc4350736 0x27944c285bf0c8a 0x154c27782850e3e)))))) (q (q (q (q (q (w 0x1c9444583b5148e 0x265c1e583ad1486 0x1a4c33c80391086 0x260c4d988cb1352) (w 0x1724283839d086a 0x2084391826b09ba 0x12c2135c4a30e52 0x11342fc85ad066a)) (q (w 0xe8c45243b58b7a 0x17341e0862c8947 0x113c25844dd89ce 0x16b60f8899e8a0f) (w 0x145a316c45114ed 0x145a322c1f10762 0xec421a85251346 0xf9422686ed0742))) (q (q (w 0x210e25984b107d6 0x28a2452c2050a2d 0x26da465c6410c86 0x166a4c1c33b06be) (w 0x9644c1459b8b62 0x148c403850e932f 0x26de1cf8a62936b 0x26d44db880713b1)) (q (w 0x111c27885e913aa 0x1c8c39287330e4e 0x154c4f249b59042 0x2a541d085fb0b8a) (w 0x1abc29385251516 0x202c4da4a0f8976 0x17a4397897f0e52 0x178a4dac7270e66)))) (q (q (q (w 0x28f62958a29863e 0x148c4eac5e913a9 0x28fe39984f1151e 0x1cb439784eb0b2d) (w 0x19243498667147e 0x122444584870916 0x1c9422389b50902 0x1c9c25c84b70bd2)) (q (w 0x9ac39487210e56 0x12c20f49b58e66 0x290e1d58a70947f 0xec420788811575) (w 0x170428785110bbe 0x290c51383a10a46 0x13742c9832a94c7 0x1c7435783410982))) (q (q (w 0xda41b781390e3e 0x1cac01281f30dda 0x179c27c87290e42 0x1ccc39284450e5e) (w 0x1cd4258812510e6 0x110c25783e514c6 0x26d450a856f04d6 0x1c8c28785190412)) (q (w 0x1072538c4f11042 0x1cd42878a7111ae 0x110c25783e514c6 0x1c8c4da8a1509e2) (w 0x22841bd48d79042 0x16c417685f905d6 0x146c0eb84dd0ba6 0x111427c87210e56))))) (q (q (q (q (w 0x298c39a87330e4a 0x28542b784f107ca 0x2e40a38a23095e 0x4e435784c1017e) (w 0x21cc46b83b10dda 0x208439184430962 0x75e1358729136a 0xda438f834114c1)) (q (w 0x75c2c58a6b04b2 0x51c38e8a1509e2 0x21cc37681390d5e 0x12bc46b840f0762) (w 0x1c8c4da84430962 0x220428841d79042 0x235c20781d70a4e 0x110c25784f1142a))) (q (q (w 0x75e4da88210e46 0x17342ac823b11e1 0x146c3ff839d145a 0xfcc46544458a1e) (w 0x116c23c84e70776 0x1cd422285250742 0x1c84395850f14c6 0x1c9427c826b0e52)) (q (w 0x105c1f281d709e2 0x11164da88210e46 0x111226ec20503e5 0x202c0eb8725100e) (w 0x29b444541d78e52 0x26d439481d70902 0xe820ebc8210e46 0x75c49c444587fa)))) (q (q (q (w 0x3a44a141d78e66 0x192433382bc8adf 0x14ac18785de857b 0x16f44c185f88e43) (w 0x162c1d582590742 0x1abc410872313b2 0x23dc4d58a0f0976 0x1ca4135872703ae)) (q (w 0x14ea395c7291016 0x14ee1d08551134e 0x27f43ffc39f07dd 0x25fa29dc9870a76) (w 0x1c9c39785ed0e56 0x16c42db87f28e57 0x16dc49e8a948fe7 0x9ac39381d71116))) (q (q (w 0x1cae39584810e52 0x232e41e8a971539 0x235e2fc823b0ab2 0x17d247bc5b7134e) (w 0x286c25748d791ae 0x27aa49cc3e5107a 0x2adc22884b1028e 0xeac20e88910cf2)) (q (w 0x1cbc39489390742 0x2084391872b03ae 0x222446b85bd1016 0x1cac0eb87290e62) (w 0x21b246bc8210e46 0xa9c4f283b103e2 0xccc05f82c50dda 0x21b643984b10b56))))))) (q (q (q (q (q (q (w 0xe8442184351435 0x1544436844d08a2 0x210e2fa85f90aa6 0x143c1f5859f053d) (w 0xeac2928417083a 0x109c2de89390742 0x1cac46b88430b7a 0xa7e0eb88210e46)) (q (w 0x222c2db89a111ed 0x2084391829f0902 0xa7e39581d70e52 0x14cc1b289970b15) (w 0xe8415389e506d2 0x11342288331058a 0x232c2ac85a70b52 0x17e411d88210e46))) (q (q (w 0x13bc394880b0bea 0x1cae14f872b03ae 0x1cbc2b1836f13d5 0x1742405c29f0e5a) (w 0x17bc38e83671186 0x1cbc2b1880b0c16 0x1cd42d8829f0e5a 0xa7e0eb872b0b6e)) (q (w 0xd92395c3ad0839 0xc5c18e8a670476 0x178434985f91516 0x122c2db89a7127a) (w 0x202e39284811116 0xcd438e85ef0655 0xa442ac883d024a 0x17e42d4833b0476)))) (q (q (q (w 0x1cbc41087230bea 0x202c14f43358fe6 0x29da0ebc72903ae 0x277a14fc3a1089e) (w 0x202e20d841d07d6 0x201a421c44708f5 0x201e392841d088e 0x21b639989d50e4d)) (q (w 0x270c1bd813102f5 0x834545488b81ae 0x1640b480a50142 0x222c23e48c39226) (w 0x230c1d183b10dda 0x25c426c817d083a 0x1ca40eb87251312 0x222e410872304d6))) (q (q (w 0x17d42fc83630ab1 0x10cc21b83a10b7a 0x235e11e85589197 0xd7c2fd816d07fe) (w 0x261455b871f0192 0x5f44d986931116 0x12ec35788cb03ae 0x2084391826b0e52)) (q (w 0x9644c280a69117 0xd7c01b857b0e3e 0x17d42fc8a950a9e 0x1f944d986930fe6) (w 0x13640be88cb1116 0x9ac25d86af09b6 0x2084391872903ae 0x75c43689ad0e62))))) (q (q (q (q (w 0x201a26dc7290e4e 0x136c21c873309b2 0x2084391826b0e4e 0x46a3f2c72903ae) (w 0x2e418e831311ce 0x5b40b3838f0122 0x3241af82870bf2 0x1f944c28ab70e3e)) (q (w 0x1abc0be88210e46 0x1a4c13587270976 0x1ca426d81d71366 0xe6c4d5853a8123) (w 0x230c1f747e58e4e 0x283c29d47f38836 0x261438f8a470796 0x2443f289d90fe6))) (q (q (w 0x136c4d486790872 0x1c8c39384bb0d5e 0x9ac0eb817d1042 0xa7c40540918e52) (w 0x264214fc41d0756 0x1cd44778a270272 0xa7c39684eb12ea 0x1cbc44483a30bce)) (q (w 0x5f449c841d1186 0x244410872303ae 0x28d446b816c8797 0x33c0be882d06be) (w 0x136e4d986930742 0x12cc07683eb0dd9 0x63c09a817b14a6 0x10dc26d871f06f6)))) (q (q (q (w 0x26240be83cb0866 0x1c8c4d9869312e2 0x1ca40eb80911042 0x4e40648a208797) (w 0x136e4c28ab70e3e 0x26cc349817d0796 0x1c8c394809103ae 0x13bc19a43cb9042)) (q (w 0x18b455f88cb1016 0x1c8c26c83cb0e66 0x2444bc86af1042 0x9ae394826b03ae) (w 0x13ac28089070a89 0xf741d1872d0ac6 0x1cbc20d841d053e 0x136a14fc8210e46))) (q (q (w 0x1abc4d9869302fa 0x26e4053433592f2 0x18b4376803114a6 0xcd4461829f0e66) (w 0x1c7449c872f0bde 0x5f413589710872 0x208439189b30d26 0x75c04889790d5e)) (q (w 0x75c39489ad0e52 0x75e06e88428123 0x2762135c35702c5 0x178214fc39b0792) (w 0x17544b543358b86 0x170c2fc43cb8a62 0xa0c4f288a109b3 0xf2c2c2858b0aa6)))))) (q (q (q (q (q (w 0x183c39a86170e3e 0x2ae21e5c6130e62 0x136e2fd85f90aa2 0x14ee29785311142) (w 0x27e44f285c30bc9 0x16142c585530506 0x185c38f83cb0a76 0x184c398860f0e6a)) (q (w 0x17ec4aa88a08797 0x27e423885de8d5f 0x1abc2a885530742 0x185c38f83cf0a76) (w 0x184c398860f0e6a 0x170c2fb43cb8796 0x9f445089e50d5f 0x178a376c58712aa))) (q (q (w 0x14ec376855313f2 0x1cd430b871f0796 0x1ca430987310c1e 0x14ee2df85f88797) (w 0x1382048c3cb0121 0x271455443cb8976 0xe84235894a89c3 0x1c7600186668ddb)) (q (w 0x15442fa85d50b09 0xf54107853c8e4f 0x1cbe1fd80608e5b 0x1cc601480bd0381) (w 0x1cf239ac5ed0e91 0xaea3f2c7490aca 0x7fc11783f508c6 0x1bc20a9c15502a6)))) (q (q (q (w 0x85c12441558262 0x8be448874a83ff 0xfba15dc3030e9d 0x200a1fac41f0866) (w 0x4cc0aa443388d6 0x122c26384e682ab 0x1fce130838288c7 0x21a2403c4bb1281)) (q (w 0x9740e4480b8876 0x34378482184b6 0x93c28b482d801e 0x159c2b1871b0e8e) (w 0xf241ea8749110e 0x9412884dc90db 0x156c436874a89bb 0x11ac561486d8e92))) (q (q (w 0x222e1cf89d908e2 0x1c6c20e82550a31 0x1d1c2b2873d0ace 0x95627887490ac6) (w 0xfe4129c2530b11 0x1bc412a888b0742 0x105c20e804f0112 0x1d2c2b3871b10da)) (q (w 0x1d242b2873d0ab6 0x222e004882c84ab 0x169a450c5690e79 0x1b3a461c47108d6) (w 0x1fe436748cb86f2 0x235e1b583790e72 0x25f2477c1b30231 0x108430486010902))))) (q (q (q (q (w 0x1d2c21c867b0e86 0x159439e82550ab6 0x159c38d88cb0e92 0x2a6c25842558e92) (w 0x23de291850f09e2 0x1d22483c085083d 0x115249cc74b0ab6 0x28943a6494188d6)) (q (w 0x25c649285f892d7 0x1d0c210848111ad 0x25aa46bc0850836 0xdc44b849759186) (w 0x25d24b8c4f10b56 0x9541d186090902 0x11ac238800b12e2 0x1d0439f886d0742))) (q (q (w 0x235e46b83eb07ce 0x1c6c4b8c5670e91 0x160412b48d791ae 0xb2c08c49758a16) (w 0x9e441681b3007a 0x25d42c5827304ee 0x24ac2fc8553044e 0x212c367895f0d2a)) (q (w 0xe8c25881410272 0x156c3a585670e36 0x1d1c1d886f10e7e 0x1d0c46b87490ac6) (w 0x11cc12a840f082a 0xf941d0846b08e2 0xe8423588f310da 0xec4378886d07ca)))) (q (q (q (w 0x9543a485630e8e 0x247c259427791ae 0xec43788277081f 0x9543a485630e8e) (w 0x24a41c1427791ae 0x212e1b085f8882b 0x12ec3588553105a 0x9642c5852709c6)) (q (w 0x182430084810706 0x1d1c1d8855b0e96 0x1d0412a87490ac6 0xe0c10f847104ee) (w 0x156c3a586010e86 0x87e43683a10e92 0x247e1d084710bf1 0x87c19d892990da))) (q (q (w 0x159c38d836b0e72 0x63c3a1421f8e92 0x1b3c1b58739043e 0x235c2ba83ef122e) (w 0x9dc3a485670e36 0x14341138256843f 0x160c2a988c306e2 0xe844b584710bea)) (q (w 0x182424084130862 0x1c6c46b83a310da 0x1cfc2ad874b0ace 0x9543a485630e8e) (w 0x24a213bc2770e82 0x15442e185df0596 0xec4139882d138a 0x148c2c5826f04aa))))))))) (q (q (q (q (q (q (q (q (w 0x9dc10f85630e8e 0x156c3a585670e36 0x794288421f8e92 0x87e10f87e484ab) (w 0xfba13bc46b13c1 0xe7424e482d87ee 0x1584305449b8936 0x4dc0b3449d8c26)) (q (w 0x182a46bc35510db 0x83401f49178c2e 0x21b2494c0a1014a 0x8dc2fd40cb8196) (w 0x8240fc486d846a 0x1f403b86f083f3 0xa742dd85a892d7 0x25e611a858892eb))) (q (q (w 0x5940b3823900c1 0xc4c18c888a8473 0x25fe1d583a092fb 0x199c2d94983907a) (w 0x65c3564985856e 0x264610e85469313 0x145a4cbc435082d 0x8742a648bb9176)) (q (w 0x74413788829353 0x26ae1fb843e9107 0x26b630182f50701 0xbd416e49b38682) (w 0x2ee05d81c4936b 0x16bc2d382c9054d 0x20b6416841c9373 0x7ca4e1c37910b1)))) (q (q (q (w 0x82628785190412 0x21624eac21d0f71 0x6543f549df86da 0x1eec21c86868fd7) (w 0x15324f0c26104be 0x3b4383454d87ba 0xfac208817b01e2 0x27ae40c88590966)) (q (w 0x1d6a4fcc37710b1 0x27543ad4a0f86e6 0x2856043889293ab 0x1ca430388950f71) (w 0x1af41a081251386 0x20640a2875b026a 0x180c1c1489590b2 0xbd44f586a09437))) (q (q (w 0x27ae44a89f90e86 0x5ec38380f101a5 0x104405b846f05aa 0x12cc0b385f907d6) (w 0xcec1a086bd0962 0x180c4f089eb06fe 0x270c394881910b2 0xa1405349e1912a)) (q (w 0x1842ac80870072 0x1c1c1d080d30012 0x2dc23782d5047a 0x5a42fc85fb07d6) (w 0x20f425884b302ce 0xdfc19d83410d7a 0x225440c88590c06 0xfac383403993c2))))) (q (q (q (q (w 0x5ec20d80f101da 0x29d21bfc81910b2 0x1af4064811d107a 0x5e4343883f0fd6) (w 0x1a841bf807f010e 0xe4176885105ea 0xdf440c88590c06 0x22544fc87430802)) (q (w 0xdfc01f403993c2 0x1fc0538213083a 0x97c3dd86870b16 0x278401c825904c2) (w 0x22544e1872910b2 0x234c42c83730eb6 0xe41b687708073 0xf5428b403990b2))) (q (q (w 0xe426488d086ff 0x20fe1b688448fd7 0x1e7a44ac84d0709 0x1a0c12f86091036) (w 0xdcc42284ed10b6 0x19401c84c706da 0x13b642c87eb00fe 0xb5421885390bbd)) (q (w 0x29d406a89cd03a6 0xeb409081190926 0x352010c3b10042 0x4742f0847505aa) (w 0x107420f83f714ea 0xbb442688cf0042 0x20bc469813506da 0x1cfc40c817b0286)))) (q (q (q (w 0x21641bb8039098e 0x216c35c819911b6 0xdb41b98135108a 0x131c40c885902f6) (w 0x216a010c4ed0072 0x64c42c83731366 0x64e42c883f0072 0x131c42c836d119d)) (q (w 0x231c3ce46098072 0x26b23f5c725128e 0x12c423781670676 0x21140cf87eb0742) (w 0x4d41b6841d107a 0x1a7430481930d72 0x216407880290056 0x234c06b84ed1032))) (q (q (w 0x64e01c84c71386 0x18261f581430965 0x20bc07b81930e7d 0x206442c88d30c12) (w 0x860108039098e 0x840a0885502f5 0x8640c885909da 0x1dc201cc1a91089)) (q (w 0x21643ee82610352 0x3de4e187290042 0x229a0c9c3831089 0x187a0d4c1e103ba) (w 0x9844e341e18c72 0x77c275850289db 0x182610e83288a07 0x18e610e86070651)))))) (q (q (q (q (q (w 0x12ca394c9c3108d 0x2c07e47eb826a 0xdcc42c4847800a 0x98401c868290ab) (w 0x5f450d403984c6 0x1cfa453c8450042 0x68c34e837709da 0x211445383410d72)) (q (w 0xe442a885b13be 0x5f442c8603098e 0x1d0a01cc7290042 0x216430184ed06ee) (w 0xe4394802102fa 0xd0435e81a30d42 0x20fc01c802110b2 0xdb40c944ed90b2))) (q (q (w 0x840be88590c06 0xe6276803901ee 0x216401c837310b5 0x1e8426387ba8073) (w 0x77c3db40398072 0x154c05b89be81ef 0x17e425885fb11f2 0xcec1a086b9034a)) (q (w 0x26fa0c9c7a3115e 0x11b42df855301a6 0x17e425885fb0c5a 0xd0435c81a3034a) (w 0x240446740d38676 0x180c1c1838104be 0x2114394802102fa 0x21641bb873f06da)))) (q (q (q (w 0x20fe1d688fc89db 0x8740c980d309d9 0x12cc1f283eb0f3e 0xe439486070e7e) (w 0xdb4422837711a6 0x840b8837310b6 0xe82069c81910b2 0x11442584193926a)) (q (w 0xf940c9883f0e0e 0x34c26384b307d6 0x840b881750072 0xe6469881910b2) (w 0xa5c39486390f71 0xdcc42d80390f7a 0xddc06984c70e86 0x280c258417590b2))) (q (q (w 0x1a8406f89b489db 0x5d41a086bd0346 0x1d0c01c87bd052e 0x211442d80d3098e) (w 0x21641bb836d06e6 0x148c28840218042 0x34e12f83828073 0xeda0bac377108d)) (q (w 0x13ac2cc43b78792 0x18e629785848c0f 0x296207bc0f70e85 0x63433f47298c26) (w 0x258a40cc7710da6 0x1c436948458abe 0x2432c48558ed6 0x2437a4859801a))))) (q (q (q (q (w 0x193a42dc00f001a 0x229e0078009001a 0x24006800f0df1 0x233e2db85f6918f) (w 0x462468c3a70e79 0xcc454c1211152 0x13a42a348d381e2 0x9cc13788a691b7)) (q (w 0x24062b0857c91fb 0x220249ac39f087d 0x14cc288850f078e 0x9fc14288a692c7) (w 0x154c10288a6935b 0x161a4d9c5850b16 0x154c4bc49bf8a46 0x277e2a985fa9387))) (q (q (w 0x154c4ef82351489 0x1b8c43b89e893c3 0x1b4401086dd0c2e 0x17ec1ae86d306a6) (w 0x207c36c49eb8aa6 0x108440fca1d0dd2 0x185c36e80210862 0x19d40ca89eb0dba)) (q (w 0xd7436983630d5a 0x27ae2a989e10bf6 0x12bc25880510295 0x66430b881e93f3) (w 0x27ac21d80210dba 0xd8c1ae86ad0da6 0x154c21089e10bf6 0x27862f889fa903f)))) (q (q (q (w 0x27ae2e1834f0bed 0xe024fdc61709cd 0x185c4bb4a038c2e 0xcec369869112ef) (w 0x17e4176831b063e 0x20ea50dc5310bbe 0x8b423382bf07e6 0xe1408284e709c6)) (q (w 0xbd406f819f0702 0xe8436c86910772 0x1b54364855114ea 0x185c01084810dbe) (w 0x66452542bf8d9e 0x17ec19d83550d5a 0x166215fc617057e 0xdbc15f446790f6))) (q (q (w 0x286c2e0853103f6 0xafc1b386d2857f 0x122c36c42bf8dba 0x67c2c5842109ce) (w 0x1a4401086dd0c2e 0xc6c18f820b0da6 0x229c29882bf0bc6 0xa5c23342bf9502)) (q (w 0xc3c28886cf0dc2 0x14c42f184f1040e 0x16dc37385eb0b62 0x119e49e82bf0da2) (w 0x170c50dc2cb0bf1 0x229c510c5c30bc2 0xe9441d446788ce 0xe04280821b05fe))))))) (q (q (q (q (q (q (w 0x139c27183f30a8e 0x1ab436981910c2e 0xcec1b0835910f6 0x1a4422d85f91186) (w 0x154453a83a10db2 0x1b5436485f50a9e 0xac428d84810dbe 0x13bc29786dd0042)) (q (w 0x175437185630bde 0x14c445385230dc2 0xac623382bf0da2 0xbb418d89770da5) (w 0x29d434886dd0bbe 0x17e42fa833b0aa2 0x158c43d899085ff 0x153c47e86e10d9a))) (q (q (w 0x16142c589b30a22 0x17bc17f85b709e2 0x27ea17fc6d10dc6 0x109c42486dd0342) (w 0x1b4c21084811256 0x26b414185830cea 0x185c4d243a585fe 0x1b3618d85de8d93)) (q (w 0x1b742e086c90da6 0x29d41d086910042 0x12041d285870aa2 0x229c17f83cf0842) (w 0xafe1588467057e 0x177a17fc5c30be9 0xafc2e185f90596 0x10f41d042b18562)))) (q (q (q (w 0xe9609f84b0857f 0x106a233c52b0a21 0x180c1e546c98102 0xd8c2fe43cb8916) (w 0x1d9c24786968c07 0x21261e8853c9077 0x21ee244848f0d41 0x21ec355848b0f7d)) (q (w 0x1e64248869c90f7 0x168c06182ac91fb 0x23f43d249a58592 0x12ec4f048fd90f6) (w 0x1ee424586a4935b 0x27861ff80609367 0x59c0b685fb008e 0x19d40d086dc808f))) (q (q (w 0x16fc425481d903a 0x27ee066816c9097 0x9ec140805f1116 0x23a511c389071a) (w 0x15e0c6816d00ae 0x5b41fd83ff09c1 0x10bc212874b0e7a 0x15e3a18a7500ae)) (q (w 0x23e141827d1115 0x63402b80cd045e 0x964511893f0cf6 0x1b3c1c4836b071a) (w 0x8453a848106da 0x6144b640578e86 0x1cf41fd841a845f 0x194038893f0142))))) (q (q (q (q (w 0x8743a444e18e36 0x87c511c24912db 0x1c44f8873c946b 0x8bc3a08a3500ca) (w 0x1abc04749f18902 0x27c4309874b0aa2 0x843a180570d62 0x1c6c1c4825914ea)) (q (w 0x1cdc1b686cf06d6 0xfc20e405786ce 0x24fc270873d0502 0x1c6c1c6806500e2) (w 0xfe1b686cf06d6 0xdac38d82591469 0xfc270c3670e6e 0x108c39e403f80ae))) (q (q (w 0x96451146af8e96 0x2fc44981c493e3 0x177c0b382d70a72 0x1241d0847108e6) (w 0x106c44583c91252 0xa1c13d8281083a 0x194038893f0e7a 0xe241c5838d09c2)) (q (w 0xdb4367836b0e36 0x1c6a16bc03f00ae 0x1cdc10f836b1446 0x12403144e186ce) (w 0x107420d89290a73 0x1c449f873d04f6 0xfc16b84e100ca 0xdac38d838d04b2)))) (q (q (q (w 0xfe02b836d0d9e 0x17ea02bc4d50e7d 0xf3c48f838907fa 0x240201fc389007e) (w 0x10bc48042d78c26 0x184c38d82590cf6 0x23a1c6c27b0e96 0xfc19a44e18b86)) (q (w 0xe34445491f8716 0x83c3a184e1123e 0xfc2f085e30a36 0x222a01fc36b0716) (w 0x1cda1c5c27b0502 0x1c6c2b0836713e2 0x1b3c49f808f0e96 0x23e1c5836b06da))) (q (q (w 0x48a1c6c1270655 0x1c439e44e1819a 0x24a62b3860a923f 0x1d342f589710c15) (w 0x1c6c1c485f90b7e 0x23c1b3873706d6 0x21c41b686cf00ae 0x17141d0403f807e)) (q (w 0x23e2b3881a80af 0x17ec2fc83fd1235 0x4d40b4481b879e 0x29d418b84e09237) (w 0x3b407886f089c3 0x19b611b866c927f 0xfa397c0490e5d 0xc244be403f86d2)))))) (q (q (q (q (q (w 0x206640e881892e3 0x2a4a40ec0f3127d 0xd34065493f8876 0x210600788408197) (w 0x18e22c8c5911309 0x13544ae4639886a 0x210e266884292bb 0x264a38cc4cf0e31)) (q (w 0xf3c14f497d899e 0x132e2658916853f 0x25924c2c5ef1321 0x5fc1e54965898e) (w 0xf2e0e988d282ff 0x2802469c39b1399 0x133425549918c26 0x75e26881d69327))) (q (q (w 0x26320d4c1b90351 0x134c23c44d189aa 0x263630784e689ab 0x256a4e6c61113c5) (w 0x1c07f495b8c22 0x131c4e540fb81f6 0x131e2668a2481ff 0x201a266c5671309)) (q (w 0x13243944807898a 0xf2e00383ca8e53 0x2032264c4c91321 0x1c0a549858c2a) (w 0xac28b414b800a 0xb428581f89323 0x142e1ee854483f3 0x14c119c233044d)))) (q (q (q (w 0x13561d384d49397 0x27c620d83dd1325 0x14f62888a550a79 0x14824abc9570325) (w 0x21c41f45218cc2 0x264e22389928cc3 0x280604480850c9d 0x288e3e6851d0fb5)) (q (w 0x24006800f0cc5 0x13c42d284b4944b 0x28d61ff8062896b 0x24006800f038d) (w 0x292e00781c0948f 0x12ca31fc62b0c7d 0xf3c2f14a53827e 0xeb420c4a5987a2))) (q (q (w 0x298e1d386d694c3 0x177c3668315148d 0xc1c1878a468d9b 0x34004866a94cf) (w 0x2437d4a6d801e 0x1cf237dc00f001a 0x161a538c78d03be 0x162a53bc5df0be6)) (q (w 0x14c4545c5e31036 0x15442fd4a8f8506 0x140a54ac3a11527 0x14bc26d45038ace) (w 0x16042ef44db9516 0x159c3e44a8b8bee 0x49c35d4a978ad6 0x2a2e54584da9537))))) (q (q (q (q (w 0x29aa55bc4eb0999 0x181c32a4ab98a46 0xfc16c82971572 0x1bd413e85e7148e) (w 0x2442c8a6d06ce 0x16dc2e1800f001a 0x2a3c1b58a8b0b62 0x182226dc4db04fa)) (q (w 0x2792303c2970bd6 0x29b4303860986d6 0x21641a5885b0676 0x3c523884110be) (w 0x181e26d835906ba 0xd7430383691115 0x92a303c4db06b2 0x16dc2ef4a8b80ce))) (q (q (w 0x8742b3854a951f 0x17ac44c4abb8bde 0x257e1d3895e9133 0x29da54dc12f1535) (w 0x136c30382830a62 0x181e2eb85f689b7 0x17e253bc38709b5 0x29de53b84db0bae)) (q (w 0xc6c18a85530c11 0xd9c42d4abd89b6 0x8fc5358655156e 0x217c32c8a77157a) (w 0x2104007800914da 0x153c2a98a47001a 0x136c18d830b062a 0x216c0ef88dc94ef)))) (q (q (q (w 0x195442f885906ce 0xc2c44582ed038a 0x136c18a831b148e 0x136c18d83150012) (w 0x136c18a831b001a 0x136c18d8315001e 0x291c185823f1572 0x182426d83150636)) (q (w 0xc2e26d831b062a 0xc5606f848b1085 0x136c2c385d71545 0x29dc185835d04fa) (w 0x17ac2f387608617 0x3a406d869c89b7 0x18264b687368baf 0x1c1a4b6c60f0c15))) (q (q (w 0x29de006800f0012 0x2af6095812f0d59 0x175c34a80dd0e7d 0x3c00486548baf) (w 0x3c42c4abf801a 0x1d3c0ef87ce90b3 0x2b1621c858a9587 0x1032563c4d70819)) (q (w 0x2b262b583a700e2 0x2612565c0e905bd 0x21aa566c303030e 0x156c3dd4acf8b86) (w 0x1c41254ad18f72 0x111c1474ad38ada 0x2b5652183a0851f 0x1de256bc38d0db1)))))))) (q (q (q (q (q (q (q (w 0x1e3a3efc90f0fbe 0x1bea487c56d0ace 0x102a56cc317063e 0x1e8256dc3a70ad2) (w 0x154c56ec79f0ab6 0x2b8603386d895bf 0x91c12580430441 0x88613087248087)) (q (w 0xe020f7c1ef133d 0xbc43104247909a 0x4dc41742f185f2 0x20be22888f2826f) (w 0x78a479c07d1125 0x29aa319c61f0c66 0x109c4c0499f840a 0x1dc1f5841a94d7))) (q (q (w 0x2b9629185de95c7 0x1bfa233c1e508cd 0xf842a24ae780ba 0x2bae0c7879895d3) (w 0x2bb62d789d308a9 0x1bfa577c38d0d71 0x1e82578c36106c6 0x9b45478af38a62)) (q (w 0xe041c182ed109a 0x156c3cf4af58eda 0x2be64ef8adc95ef 0x2bee1ec83d30b15) (w 0x2a3c341886315e9 0x83c10582710f42 0x218e19d8af104e6 0x9bc139853b0dfd)))) (q (q (q (w 0x17e42db889495eb 0x1e843b6861504b2 0x91a431c86315ea 0x1e7a57ac76d0c2a) (w 0x185c1c14afd8bde 0x2c061a08aff8f32 0x293a581c6110c15 0x185c2fc85b7109a)) (q (w 0x91a527c76d0f32 0x2a6442f4b058b6e 0xbb44268b07951e 0xe02585c3811613) (w 0x25dc3cc4b0d8c02 0x1e7a4bbc34105ea 0x2c3e0f2879d0ac6 0x2c4630083810ed9))) (q (q (w 0x1e84295855d0f39 0xbb44268b09151e 0x17e2584caf11622 0x2c344268b118b6e) (w 0x1e72584c76d1612 0x14cc2b1858b128e 0x2c362a883a10f3e 0x2c4e37f8b0f15ba)) (q (w 0x17e42fd85bd0b7e 0x2be6584833b15f2 0x1db419d8a030f31 0x2c2629584ee9407) (w 0xbb4426885f151e 0x2c0a501caf11406 0x16dc3d2802115fa 0x2be4501876d0bf2))))) (q (q (q (q (w 0xe12431c75710c6 0x2c043b64a038c2a 0x2c2a57cc7570d72 0x2c063b687990c2e) (w 0x21141fc87ed0f0d 0x1784341851b14ea 0x1e8457a826d151e 0xd9457c82cb1602)) (q (w 0x1e642fa854f0476 0x1ae43b68341149e 0x1e6430b8b050eae 0x1d5c35c876d0682) (w 0x1a72527c6d910c6 0x293c3b686b912ee 0x218e39f875710c6 0x1db22a0c5410b31))) (q (q (w 0x16d24bbc25915fe 0x1204448445f88be 0x9c43d085e30d06 0x1e640108273041e) (w 0x293e1378adc8b6b 0x170c52785b50dfd 0xe14176884d0bf2 0x1e6430b833b04b2)) (q (w 0x17ac3cc84cb0eda 0x1e8a265c76d0f46 0x132c36c45b5943e 0x287e30b87988997) (w 0x161a265c4cb12ed 0x25de57885f30a62 0x21342ef8af715e5 0x17e4578838105da)))) (q (q (q (w 0x2c32527c6010eda 0x17ec4ef86ff161e 0x170457b87a112ee 0x293c1c0884d0b86) (w 0x18ca4bbc6010eda 0x1ff4476801703fa 0x158c19e833f052e 0x1e9442683850f3e)) (q (w 0x1cfc3d186fd0f36 0x2c4a00bc76d0c02 0x2b7c00b85c30b82 0x25dc19d85f90bf6) (w 0x16d200bc23f0eae 0x1d5c3b685b5943e 0x5c2da46338042 0x1db43ab80210996))) (q (q (w 0x17ac56b401790c6 0xd0439f87a3052e 0xd041c644cb8eda 0x1db400b86b9071b) (w 0x1e8c14b85eb0db2 0x5e3ab873f10c6 0x16d630088b50ed9 0x2bba123c2470ed9)) (q (w 0x1d5c30285b512ee 0x16d600b82910db2 0x30c5478b090b4d 0xd8457882a7063e) (w 0x18cc12385b70bf2 0x24722dac0170b6a 0x16dc4d385f90476 0x16d435c84cb048e)))))) (q (q (q (q (q (w 0x1db450f8757002e 0x17f40d589e0848f 0x754164816702d6 0xaa400580bf016a) (w 0x8f44f04225844a 0x2d40b3816b0356 0x26944dc800b017e 0x8942fc85fb0b42)) (q (w 0x91c19d83410d72 0x5e3b68757002e 0xa4414b88630f45 0x26d205ac73f0eae) (w 0x1a7439f86d90bae 0x2bac05a80170eda 0xdac1bc876d0db2 0x2d61438ac4802f))) (q (q (w 0x1e7a112c62f037d 0x5c39282478ace 0x185c265c0210c16 0x1d5c3b68afd0f32) (w 0x18ce2e084268b6b 0x117c2ce48638bea 0x18bc33481bf0b32 0x240a0dfc61f0c42)) (q (w 0x183c265445f928e 0x1d5c57e87990f4a 0xc2c24e87a08997 0x166629586cc893b) (w 0x843cc849d0b69 0x5e26580170e4a 0x1b6037806d0005 0x5e3ab8afd002d)))) (q (q (q (w 0x17e2037c0c3054d 0x175c36c449d8b7a 0x16d619d832a8997 0x29ba317c06711c9) (w 0x15562c4858b0aaa 0x155415fc43b057d 0xa1413f86fe8aab 0x5c1ba87248d9b)) (q (w 0x29602e80a491cb 0x240e16782cb0bed 0x173c2e984610b65 0x2476010892888c3) (w 0x185c3ab89298bde 0x162a4bbc79f0f32 0x1db221ec525087a 0x2a42472c8e512ee))) (q (q (w 0x142c55449778546 0x269602e816c8a17 0x205e40b88850f91 0x22163e985650f25) (w 0x1ff24dac2f70d61 0x97c46a49b98522 0x287e17688bc93c3 0x2572527c5271589)) (q (w 0xe5423f4a6f8886 0x18fc1a443958722 0x138c25089428693 0x14161d385048943) (w 0x18fe11d8235137d 0x1eba548c4431285 0x156c3c84aa98ab6 0xf6401e4ad78aca))))) (q (q (q (q (w 0x14c4142858a87b3 0x17c1d04add8872 0x2bbe394874a95bf 0x1a5248fc91f0d9d) (w 0x1a6215dc8bf0576 0x1a42488c8bf1222 0x1782578c5d701be 0x1f4a579c5c3062e)) (q (w 0x210a57ac5e90bda 0x154c2c44af781d2 0x23a62b588e895f3 0x210257fc2f71375) (w 0x1dda580c27f050a 0xe8c2634b038ace 0x203617b880c960b 0x1e4a585c5ed0f71))) (q (q (w 0x262a586c78f0bce 0x15843c8498b84c2 0xbdc33d4b0f8ada 0xe0412f8b138d1e) (w 0x14cc2c54b158706 0x10843fc4b178742 0x1dac035867e9633 0x2cc23a80d49637)) (q (w 0x2c761a283808167 0x2c7e26084bf0c95 0x2c863cc86170ed9 0xcba52dc33b14b5) (w 0x3a414b82e1048a 0xcb412083829647 0x2bc0de42418c0a 0x13dc27a85cc837b)))) (q (q (q (w 0x2c9e52289aa964b 0x1d02594c5230bc5 0x292595c79701d2 0x13c428840a584fe) (w 0x2cbe12182de965b 0x2bd43d685e70f61 0x4de09d813695eb 0x27a598c05d02d1)) (q (w 0x2c640544b33806e 0x2cde1648840966b 0x53600280070299 0x2cc259cc5c10bc1) (w 0x33408c4b3b86c6 0x3341b08166967b 0x230646087d4967f 0x162a569c1df15a5))) (q (q (w 0xc345444b418a4e 0x2036308880c9513 0x2b12527c285149d 0x2d025a1c2850a66) (w 0x1640504b458842 0x9063008240968f 0x1ff25a4c0370231 0x2d2e37087fd83be)) (q (w 0x19ca5a6c5e70dcd 0x193a5a7c1990342 0x7c40e34b5181de 0x17b43d74b5389de) (w 0xd3437f4b558fa2 0x26d64da86c6869b 0x2d5e39e82f70f29 0x2d6644582f71449))))))) (q (q (q (q (q (q (w 0x2d6e18f852b0bbd 0x34004800f0cb5 0x16a406182ae96bb 0x8dc04f4b5f8b4e) (w 0x2d8e421876e96c3 0x1d425b2c1850d69 0x17bc5364b678bd6 0x1f4a5b5c85b16d3)) (q (w 0x2db626d87650bde 0x2dbe3d185e70f3d 0x1f525b8c35d13bd 0x1e3a5b9c7d10616) (w 0x24c25bac7550bde 0x291a498c3a70912 0x2daa5bbc35d06b2 0x1f525bcc35d06b2))) (q (q (w 0x1b425bdc7670bde 0x19ca5bec6e30bde 0x1eca339c185031a 0x2bb25bfc7d50bda) (w 0x17bc3a44b819082 0x8743e84b838e6e 0x262433a4b858ec6 0x60435e46738ce6)) (q (w 0x17a42f887648303 0x63c0c486989313 0x1d642f587b0970f 0x67c34847b19312) (w 0x122c2504989831e 0x2e02250c0dd0c16 0x1c0a5c0c00f148e 0x1c0e007800d0012)))) (q (q (q (w 0xcd25a6cb4d0dc5 0x42254335860e 0x6bc13d838e9713 0x2e361ab88589717) (w 0x2ddc5c7c84110bd 0x16dc588894906b2 0x230c29a849896ef 0x1d8a5c8ca8f10ae)) (q (w 0x2e563e88b938bde 0x2e5e3af85ef0f91 0x8525c5c35b1715 0xd6c32b4b998a62) (w 0x2bf657e87568caf 0x292e00680091495 0xe3a5cdc1af02cd 0x7da32bc1ad0cae))) (q (q (w 0x11bc08f4b9d805a 0x1a9c24587a0973f 0x26ce4d9879e9743 0x2ca51ac23d1469) (w 0x22c50040b385aa 0xb5611f87de8117 0x2b6a3efc2d915e1 0x133c2034a0189a6)) (q (w 0x133e26289ac880f 0x2b224d6c34b16f1 0x183449044d389a6 0x14162b485049243) (w 0xa3a290c4f50a41 0x15b44c5428f8bd2 0x8be262822e8bd3 0x1f9a262c18b01a5))))) (q (q (q (q (w 0x183c2e8498b8316 0x2b6e2b682489593 0xaf226bc4d712c1 0x157449042bd964a) (w 0x17a630a85e89243 0x15524b0c61113c1 0xd8c4ef455584fe 0x24d61ce893493c3)) (q (w 0x1a82578c51b0b19 0x298c37041d783ae 0x1a942f7869694c7 0x20ee41d875696f3) (w 0x1dfa5d1c357071d 0x123c3524395872a 0x4ac3d54ba58f3e 0x12243ad4ba78d7e))) (q (q (w 0x122442147578eae 0x1f4c2b187cc9753 0x2bee57d803c9757 0x19cc34381810db9) (w 0x19ce24489b08303 0x26c63b085630ebd 0x2eb635f85630d81 0x2ebe3d585630f59)) (q (w 0x1d8a3c6c5650f19 0x12243dd4bb18bd6 0x1d9a5d9c7d90f42 0x17bc5d24bb58eae) (w 0x1ee241dc83b16f6 0x2ede3ad8ba58bde 0x2ee655e8a9b0db5 0x28025ddc281071d)))) (q (q (q (w 0x26243694bbd8846 0x67433f4bbf970e 0x1d440cf8696833b 0x2f0e2f6876e9783) (w 0x1a62079c0f316a1 0x17bc3bb419d833a 0x3240d5811896a3 0x7340e78b68978b)) (q (w 0x1b4a5b4c6f50396 0x17bc3444b6596ca 0x139c2b98384978f 0x1ddc2f3877a9793) (w 0x1d442f8876e9797 0x2f265e4860a979b 0x2d940cc818f0d59 0x1dac0c786d696cb))) (q (q (w 0x1dd40c786e0979f 0x4741eb811897a3 0x1be40c7864e87af 0x1d8c2f887ae97a7) (w 0x1dd42b1877697ab 0x2f660d9811a97af 0x19aa026c0530099 0xe82029c6550ac6)) (q (w 0xdbc40a4655929a 0x2f6e0d5811c929b 0xcb251cc2c91471 0x1e343e44bdd8682) (w 0x1a942f386a88f1b 0x1f342f387c897bf 0x2f8e1b78b6c97c3 0x1e3a5f2c427082d)))))) (q (q (q (q (q (w 0x1e363c685630ad2 0x1b8a5f3c3610bf9 0x186a5f4c6e10ac6 0x1dea30dc0510096) (w 0x1ddc3ba8751156e 0x2fb6165836497d7 0x2fbe0d0819f0ce1 0x19fa5f8c46b0741)) (q (w 0x65e5a786b5032e 0x2b1a571c43915c5 0xd942fc4b4f87ba 0xfa42574bf39292) (w 0x141e0a0850697eb 0x2fde1cf83f913b9 0x2fe61f481490965 0x24525fdc08f0da1))) (q (q (w 0x2fd44a5491587d6 0x166e2cd85f497eb 0x276a265c7df0995 0x7c0f947df9216) (w 0x145c1ed8881049e 0x252a0f9c5250b16 0x5a5fec39f089a 0x28540e34bff86e6)) (q (w 0x72c29e4c0189de 0x248c2d4453d8382 0x107a491c5e1127a 0xb3406a4c0387de) (w 0x182a602c11b0242 0x244439c460b8042 0x2b5c2af87d09223 0x2b6e10e8ada980f)))) (q (q (q (w 0x263a604cb850659 0x2f3c3c5498f8042 0x1ee40c78776979f 0x30360c7876e9817) (w 0x1e2c3b581a10d01 0x30460d08688981f 0x1b6a609c02109c9 0x302c3714c0d981a)) (q (w 0x1b6c0c186ba982b 0x1ddc0cf86a4982f 0x138e01084e29833 0x1a1a608cc110f71) (w 0x66e5f786a10336 0x2fbe3b585650eed 0x306e3d685650f11 0x1dd260ecc0d0f4d))) (q (q (w 0x2a1a60fc76b0ad2 0x301c3c74a878a62 0x842534ad795ae 0x301e60c87b8894f) (w 0x1dc435e81830db9 0x15943dc4b6596ca 0x843fd4c198f16 0x30862f8898e8ff7)) (q (w 0x308e30986170ef1 0x66e0cd819d0ee1 0x6763c5860f0f29 0x309653b860f1449) (w 0x874460860f0f71 0x309e01083250122 0x30a63d9860f0f4d 0x13ba408c8110ef1))))) (q (q (q (q (w 0xa1442d4c2b8b32 0xbb44c24c2d84fe 0x1f2c0ef874a985f 0x30ce08581629863) (w 0x1ba24b6c02112d9 0x1b3a61ac7bf031e 0x1a7a61bc743031e 0x1d0234fc6a50bda)) (q (w 0x291c5c747358e6a 0x30e62b287d4971f 0x100c2724c3b8f2a 0x100e01084a90042) (w 0x139a23cc02108f1 0x8425244a98042 0x11f6010847c894b 0x11ea23fc02108fd))) (q (q (w 0x84255447b8042 0x102601084088957 0x1032205c0210815 0x84448440d8042) (w 0x139e01089f689cb 0x2632048c0210121 0x844f448918042 0x275e01089d6931b)) (q (w 0x128248bc021122d 0x844a844a18042 0x27a60108a6892a3 0xe524b3c02112cd) (w 0x845e443958042 0x184c18587d68043 0x29a61b686e693ef 0x17045e4c97b0be9)))) (q (q (q (w 0x175c26586ce987b 0x30fe17182ae8997 0x11ea620c0df08f9 0x132c23e4c438886) (w 0x16dc4158aa4988b 0x18041d3840c9057 0x31261d3847e988f 0x6e013801b07b5)) (q (w 0x1e1c39e89bb0dad 0x1b844dd87469897 0x1d7c14b8c4d8f3a 0x2a6c1964c4f8e8e) (w 0x314e1b4801698a3 0x1a0a62ac36b0121 0x8c42904ae195c2 0x102a118c57d0af6))) (q (q (w 0xde4048457d8746 0x316602c816498af 0x1fca62dc3710121 0x17044d04c5d8676) (w 0x31861b5877a98bf 0x2712631c36d0ef5 0xdd40484c658aa6 0x17842978ab498cf)) (q (w 0x1c42054ab58bc6 0x31a621084a88817 0x3e6002800b01f1 0xe8408783ff02d9) (w 0x2ce41d0410f8932 0x31ae1b7874c9673 0x162a636c55310b1 0x80c2904c6f8a5e)))))))))) (q (q (q (q (w 0xdcc5b6860a8a43 0x1ccc03f87930ada 0x185c098817b06f2 0x66436281a10d1a) (w 0x31c60c786e702fa 0x31ce03c80730cb1 0x56463ac2bf0141 0xb3c2fc4c77819e)) (q (w 0x284142815d10b2 0x27a052c0a7014a 0x206c495815d0cda 0x46c08c80a5057e) (w 0x158430540a598ee 0x1ec405287d718f3 0x4cc09a86590062 0x1ccc6388c7302f6))) (q (q (w 0x1a3430b837306f2 0x1aa40cc86c50342 0x5f40c786e7033e 0x1f5c2b08916814b) (w 0x33c63a49178e66 0x2db448b81650212 0x164099837306f2 0x3b40788c730cb2)) (q (w 0x1aa4362868d014a 0x67c0cc81a10dce 0x2162052c17d031e 0xd6c1ab815d11f6) (w 0x245e3098c7891f7 0x2162631c0a518c5 0x33404f8b8b0502 0x1f5a638c1090216)))) (q (q (q (w 0x245e3bd8287122e 0x27c01b81110cad 0x1ec46308733122e 0x164025813b027a) (w 0x44634686a90ef6 0x5b209dc31310b1 0x24843e6465798e2 0x1cb451d854f0a2e)) (q (w 0xc4c27081230fb6 0xa1c14087d710b2 0x56402f805d04b2 0xc6409d44e18d8a) (w 0x174270838f0277 0x7401588fb0cae 0x44432c80230052 0x1a34354877b0172))) (q (q (w 0xd7c1c741118d8a 0x17432bc13b09c3 0x3341ab8b9a8e5b 0x174396828110b2) (w 0xa04599472d8d8a 0x58c1ad835710b2 0x1cb6362872d18e2 0xa0442c80cd04d5)) (w 0x135c6570126 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048975366),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(11,12483739734),(13,8560262142083443318919),(16,316949526463956654769092100128),(28,1121528813870399654),(31,12953460790),(33,737845512785097024938428432422),(35,6936750478822166659216),(38,114363102224523),(41,1035908187906162799),(43,134703866249397),(54,122406174417886809864421391),(55,950361788171845811),(69,932341339932188702),(70,62871780463815627778539664),(71,481917598943272974),(72,1425454),(82,1089933788496535585),(88,534854176828936409132123234440),(89,134700644655253),(90,1085495067438227601),(93,98416425255046),(98,63475173277808086433841299),(101,842272646859301011),(105,4722659249833927507985),(121,6752197464743073595422),(123,1035927976296177703),(124,86871620378763),(125,100066162573463),(127,436896998114123801),(135,586849170669304654477867016340),(136,40212392441837342757060865759643893776),(155,842259452384034902),(157,8929093428119875035250),(165,837756402579759239),(166,981886983952621703),(169,9135411188751258165245873797788206449078548275226),(170,6715331001493094449206),(186,87421376192651),(191,319417849944453044246726025241),(192,86871888756769),(201,1094495119666118810),(203,864776900026572833),(205,105563317993505),(206,136353267327054),(212,2089335797133173826439968242941962),(222,37178785865093753489162280),(223,166077735810094322447788948107276836995106),(224,91819019944070),(225,95669055742090),(226,98416089710726),(227,124804368777350),(228,14905419600110310195234),(229,92918531571846),(230,95117554827398),(231,99515601338502),(235,45943424328888459748630559),(240,11031603344631304355874),(241,10847144907794660253702),(247,1040455772629491847),(249,72846304000435343800713398),(250,1035927981531660455),(251,1035923583082487942),(252,128106460790951),(255,770176012641493006),(260,8523413684433464967302),(268,2170465435547780508135207559380998),(271,119309226336310),(272,783688463341330481),(274,213862125977699),(275,102266125508746),(279,4722803382067185049629),(280,1427411047019658689603035964989734754109947938),(281,130304611541130),(284,61661120465599488792330378),(288,33550089841283958229434394),(291,7449788463),(297,1085497266528444559),(298,1044962122311000233),(307,123616834470152191827386402),(309,40213061803446946267658662735051350130),(315,119861331779735),(326,1080969475564880016),(327,4280162589091381600311),(332,11289920815357093109778),(335,119861331747017),(338,1094477525801844870),(339,837769598330101906),(340,1089973376620331187),(341,1089971177462849682),(342,1089973376486105234),(343,837771247731761298),(344,1121528809910419486),(349,1116992773347090489),(350,2596448045215144054438988616368194),(351,132505379938449),(355,116560246309013),(362,1080969473349263407),(363,4169432588351288246319),(376,123617129618052973334986786),(383,16712040629),(389,16712081601),(394,4243188036150669795353),(410,136903694672053),(420,247606446115881701997610811420),(422,6973711527561804357718),(447,1040450824424702118),(453,7121262966551994310710),(454,4501298320399858393117),(458,548886),(460,14794739153262386675778),(466,120410617634973),(468,12027736546106405347334),(474,1094498968963555515),(475,126458401448070),(485,55616823422433217888854151),(486,1121528813870252208),(491,455612715245090992391564951686),(492,1049431081818857606),(506,65894168840374084862853258),(513,2596450520188270024089781601042458),(515,481935193277063238),(516,495439944778072078),(517,4058644027621698297887),(518,495439394686681102),(519,14698496147),(522,1062919885166084128),(531,132505379938511),(537,977397131509285006),(542,1085494517279621265),(546,130306356682952),(549,12470512453668838203410),(559,1085497268072161446),(560,112434824135641616947281972),(561,4722803379867624931353),(563,1121523315976298665),(572,48384350765126),(573,48384350765078),(574,48384350666774),(575,47834259308566),(589,16644776088),(590,16309199036),(592,316945899096174978373127495705),(593,113808983597127),(594,414381199000682522),(595,549489738181656602),(596,576514084523606048),(597,549489187821797402),(602,1022437525493801114),(609,247616118703174372530829410332),(610,4722659249833927499793),(611,517963990832963654),(612,67077793390671),(613,100066162573335),(614,486447590205251631),(615,436899197137412125),(616,396364600662286361),(617,3800421135787424604191),(618,463919145969926223),(619,576527827814703135),(620,16711647413),(621,12483256435),(622,100067437764751),(623,1085495067505270953),(624,869295894964732061),(625,576514084792107040),(626,508960090112655377),(627,70376462598235),(630,120410818969754),(631,1884387),(632,1982691),(633,136355885244595),(641,4243233079294842822703),(642,3800470679781707800623),(643,120410818732179),(645,4665491537688714174054041782149218),(655,13282160193960348811304),(656,297137347494716231541116469282),(668,918845935957803149),(669,16308994229),(670,74962256293718157952106630),(672,36876517660846277668519979),(678,7489927593560938135594),(682,1121528812594897041),(695,4538295406734017486879),(698,16644776141),(699,136355079987412),(702,896276804355612686),(712,1819521877275213875),(715,112434602770209682158682194),(716,75264635322574957832405161),(717,1062916589986922546),(726,1040455772629557383),(729,1675403390463148084),(730,851247403742150682),(747,100065758928919),(756,4169450602749730758703),(769,134156257697949),(771,1121526065225236665),(772,837769589873303595),(773,8590934126),(780,14351864145614343323654),(781,1035941724151701638),(782,2312442300355490579888528234397714),(783,14315123789751604543522),(784,15089887040847405711394),(787,3318037),(788,14499591230488700059682),(789,14794739135668052885538),(790,133605360902291),(791,4169459582458711498769),(792,120410416038027),(793,1121531013564604623),(795,134156257730733),(796,1121528814205788361),(797,3186995),(799,1121528813870096557),(800,14315123807345938333762),(801,3187015),(802,1044962121035997319),(803,3318087),(804,14942313105852063088706),(805,15052993570294320398402),(806,3318099),(807,711649014735487006),(808,3187027),(810,9150670554528199868616),(812,1089951383434608754),(813,1080944184179867760),(816,1085481323139948679),(817,1116972981198831736),(821,80273610948714),(822,15906513073),(823,414381198463688735),(825,4464634545523806445655),(827,4722803380417313628177),(847,119856968982552),(855,8855364996965891448886),(868,936862535503962257),(869,396364600662482975),(870,1085466478122246230),(885,1099010816068944045),(886,986407629231849672),(888,819735405792378934),(890,837749804301860922),(892,864771402066083904),(893,927840490828922958),(895,98967590600790),(897,981883686357368922),(899,80273610948704),(900,4538173794148566745102),(902,122408203798455938494070850),(904,114363101438023),(906,1099011914909565140),(908,3948067152569081397327),(910,13761568335255637671942),(912,1121530463137489065),(915,1121528812930728141),(916,508960090113040416),(917,936862535436583047),(918,40213061773734571788492646406903709724),(919,111611974123661),(920,116009685147786),(922,119858982248502),(939,102262702284858),(966,15436726383),(1006,783705507583754289),(1007,8855355960081433428024),(1008,119311240405196),(1009,113813011112078),(1010,113261912383542),(1011,4722659247634904252433),(1012,1117019159009239136),(1013,120410080534685),(1014,932357836364963985),(1015,4722875425365424341009),(1016,837722313356206107),(1017,4722875425365692899360),(1018,4722911482202137567287),(1019,4722803380417380745247),(1020,436897547735801887),(1021,70376126898235),(1022,4464575972337149952047),(1023,119861063278730),(1024,119311240405195),(1025,977397681265098894),(1026,116562259992721),(1027,436899197540114461),(1028,4058747597217511890986),(1029,132504909906065),(1030,4464621008333423632416),(1031,8855419025868775497821),(1032,8855301932278463569979),(1033,833236307928842328),(1034,14631256187),(1035,16108011631),(1036,105563720646689),(1037,14564335804),(1038,716156463526002742),(1039,1085482420772519966),(1040,122105197422654854925770786),(1041,133605831172309),(1042,13282155690358707970088),(1043,869282699550081164),(1044,136905506832562),(1045,1121529914053034196),(1046,8043712772873949134986),(1047,133605361148051),(1048,55314591967526261657600136),(1049,105563720523806),(1050,105563317870616),(1051,105565599572026),(1052,119859653386330),(1053,1116994972370821209),(1054,120410416455834),(1055,1085481323139809415),(1056,98968060395688),(1057,517963990832963606),(1058,508966138500882511),(1059,100065759912075),(1060,1117024664621293736),(1061,16308936861),(1062,1116998272918667321),(1063,136351656386614),(1064,1116998272918749241),(1065,544999333096251417),(1066,7600923336362504347663),(1067,136905506881720),(1068,1089970077414260850),(1069,837768498281513018),(1070,1121528813870252237),(1071,136905506963634),(1072,136905507012824),(1073,1121528814205804751),(1074,136350046101534),(1075,16644964481),(1076,132505111470256),(1077,16644571265),(1078,1450157),(1079,1085494517078286505),(1080,136351656714294),(1081,120410617798795),(1082,131951999442974),(1083,113260301770782),(1084,927847088032440384),(1085,136349643120727),(1086,981870487116439579),(1087,136354877939814),(1088,132505111175335),(1089,9150670557827942441133),(1090,133054732320879),(1091,132505715417264),(1092,16107552879),(1093,819754099772031030),(1094,7449870383),(1095,11677851744),(1096,544988887132012576),(1097,1040445877024571527),(1098,614076294640081469416294187040),(1099,4722911482202070384665),(1100,517946946456313882),(1101,1116998273120780461),(1102,7084382987553988771984),(1103,8486484158686758821927),(1104,927841586246377526),(1105,38689795687284131097862161),(1106,1044962120431968425),(1107,810742502202261534),(1108,455616342022563348727372857480),(1109,1116998267818156087),(1110,936862532081139847),(1111,4501523500931586908202),(1112,292764214899187734),(1113,770182610516664346),(1114,797207507151323168),(1115,98410049232918),(1116,851250702679736352),(1117,8560329690570564231190),(1118,797207507151290400),(1119,1116976274834137143),(1120,1116994973847191595),(1121,133605831155925),(1122,120410617634975),(1123,864790096045736000),(1124,4722911482202070376473),(1125,100067302621214),(1126,4058747597217444741134),(1127,136905507045564),(1128,7600878270131204579382),(1129,1035948324778795213),(1130,4722911454162376327200),(1131,842261101785809043),(1132,4722659249284775673885),(1133,8375371309099063795754),(1134,517946396499173414),(1135,1998909),(1136,958525),(1137,7084261359569871495198),(1138,12886425686),(1139,1117027414004408500),(1140,463901001410535438),(1141,252231819058208793),(1142,517946396499173398),(1143,3894678253593903689401101198688392),(1144,1540213),(1145,1040445877024596103),(1146,1933493),(1147,75264635367613154874507462),(1148,134706416476306),(1150,16644243545),(1151,16376537293),(1152,4722875446807511826479),(1153,15839207605),(1154,851250702679670816),(1155,932356186829086859),(1156,132506722107441),(1157,1103452285570842680),(1158,16711852220),(1159,13825335343),(1160,9150449851754151936057),(1161,114363102093451),(1162,120410483581067),(1164,936862535503896711),(1165,8080520668986331078796),(1166,70376932335663),(1167,7600878300365559554063),(1168,544997684567400496),(1169,616567893005251421378190950552),(1170,851282596369686674),(1171,128107333427404),(1172,70375925309487),(1173,15839469781),(1174,463901001544753174),(1175,119310837670022),(1176,4464575989931483717654),(1177,7637843847213575487627),(1178,117112015798416),(1179,553978492321464352),(1180,131953610055734),(1181,4538335941879778246681),(1182,136905573990569),(1183,1085495067303846033),(1184,119861331779730),(1185,553991138517336086),(1186,1085497268072095913),(1187,127007620407462),(1188,1999021),(1189,120410617790668),(1190,14631231611),(1191,544971293066723360),(1192,67077793497153),(1193,1103452285570973784),(1194,1085497268139204777),(1195,1094495119397306507),(1196,132505110650929),(1197,72845455022300008735309849),(1198,396364601467789343),(1199,3800466176182080233497),(1200,4464404830053214715921),(1201,1085494518957547689),(1202,436896997308817433),(1203,4058720588815631785998),(1204,64382089016960390979043464),(1205,7637771781922016583734),(1206,67078330368097),(1207,1085494518957400233),(1208,869296444452053046),(1209,133605831123154),(1210,1121529913046163637),(1211,1094498968963309715),(1212,1085497266528559277),(1213,9187577559523492823249),(1214,4243215057748501389391),(1215,1040448076048335047),(1216,114363102478471),(1217,8523382166934332694682),(1218,508942495779250208),(1219,1035942277397692616),(1220,711652310518341665),(1221,4722659247634904244241),(1222,70376127029307),(1223,4501419935184131153951),(1224,1044962118284271751),(1225,4501523517975896342554),(1226,289712427268365160154757873716),(1227,1085481323207401670),(1228,1121523315976634537),(1229,1121523315976364201),(1230,1044962122311254216),(1231,70126220951324129169359015),(1232,1121530463808970968),(1233,936862535235461255),(1234,6936754982421794029713),(1235,16712098028),(1236,36876296263881447094837295),(1237,941365585442832528),(1238,106115557032059),(1239,4722659249834531463193),(1240,126456320352314),(1241,10201415769),(1242,9150404801458388541468),(1243,136355684163789),(1244,806210858115325990),(1245,391843957598208031),(1246,4058752127208774099023),(1247,1121528814205984944),(1248,16309387477),(1249,132505111339181),(1250,1121528814205984976),(1251,4722659247085215547417),(1252,4501442453732627988506),(1253,130305752514731),(1254,72846488431799445993488416),(1255,136905506963666),(1256,20106601897586841678289148997976522786),(1257,133605831123122),(1258,102261024219179),(1259,70376932335695),(1260,981899081869263046),(1261,16376529100),(1262,133055605539018),(1263,16174776493),(1264,16174653597),(1265,72846488431803294284185632),(1266,810743601982406702),(1267,15839273147),(1268,4058765631409378418702),(1269,136905036882101),(1270,72846303964404896910131344),(1271,1062916036875452448),(1272,515045623493308057539496787994),(1273,120410617815245),(1274,4501528034771005661266),(1275,9187568525928710422625),(1276,8080619762471717273746),(1277,6936791011218813034636),(1278,8486439136441965019275),(1279,8486484172988263006408),(1280,463918595744325646),(1281,508942495779258400),(1282,4243016880121228550169),(1283,16376094877),(1284,1098948682185113632),(1285,4722911466807431200800),(1286,2271889873848535090615370251567138),(1287,10671095866),(1288,36876480744838482845556810),(1289,71633356335695201200562250),(1290,1040445877024710791),(1291,131955691249868),(1292,833236304170188832),(1293,16376078517),(1294,136905037021384),(1295,833263246433067040),(1296,16711876789),(1297,9150675058121249792105),(1298,1116991675178483832),(1299,136905305456840),(1300,1121523865060974745),(1301,14697521227),(1302,136355684122836),(1303,127558852821031),(1304,891355518376336011034943488072),(1305,302092130261716851470801526863),(1306,130302598029450),(1307,132506990543021),(1308,1482931),(1310,1121523315305160857),(1311,932356186828923019),(1312,1085494518957547718),(1313,1121523315976560841),(1314,132506990485680),(1315,124806650757288),(1316,132507057684680),(1317,98967590600871),(1318,1044962120432017577),(1319,1085494517682217105),(1320,14352192925980401221638),(1321,120410080764061),(1322,127008761258150),(1323,15839223963),(1324,136903225057464),(1325,851282042989060128),(1326,130305752416427),(1327,132506990739537),(1328,7674777890850203615367),(1329,8486430102296889712670),(1330,1089991520575668428),(1331,1121521114201645228),(1332,133053859905566),(1333,1085484072322023559),(1334,98967590600810),(1335,950307905725718559),(1336,8486430115490425069607),(1337,1044962122311344334),(1338,136903761952921),(1339,98967590600800),(1340,9187564043226314375342),(1341,9187564043226314383566),(1342,136904768413877),(1343,15839223981),(1344,16711639221),(1345,1089991520172998857),(1346,127008761233513),(1347,1121528812863414441),(1348,65288746528717261354746001),(1349,4058499894839288782865),(1350,13758857389),(1351,136905507012792),(1352,950327147246575638),(1353,16174915772),(1354,132505379864764),(1355,15435948079),(1356,136905372803299),(1357,981870484633411611),(1358,130306826453197),(1359,1121529911972421813),(1360,53199119357155448965939336),(1361,134156593365165),(1362,1121529914053001416),(1363,9187573055922657452232),(1364,1080983764786307162),(1365,133055605498061),(1366,9187568540228267925657),(1367,4243246591743059877958),(1368,1121528264047395029),(1369,932356186828841099),(1370,9187564034978970435768),(1371,4243237584543737667631),(1372,75264524642109965081100456),(1373,486447588594638895),(1374,711654509138894875),(1375,1035926881885814886),(1376,120410617569427),(1377,9150620988537844391975),(1378,1085495067438088337),(1379,4058639521273291726862),(1380,544999333096521784),(1381,391843957598109727),(1382,4464621008332886630425),(1383,134703060787329),(1384,16107036768),(1385,3800385093794521276447),(1386,9187519004480322003148),(1387,16107815023),(1388,9187406391946964574286),(1389,3947959048583220944910),(1390,1121528812259319953),(1391,954873082702602381),(1392,711647911733485583),(1393,1085487920612253835),(1394,1121530463808970936),(1395,6641584557594231545942),(1396,36876296268389996135407695),(1397,47283362340895),(1398,1094498968896159890),(1399,72542264228618128427761696),(1400,1085497266528452713),(1401,136903694655641),(1402,16242131067),(1403,4243161012903638130719),(1404,132505111232685),(1405,8892123369431062618246),(1406,12483256406),(1407,4464503914743112024095),(1408,1085466478256726161),(1409,105560565874735),(1410,896279553872953431),(1411,1121529914052772018),(1412,136904835883177),(1413,8255176795),(1414,133054732394574),(1415,131955220668463),(1416,16712097980),(1417,9150404794861318774800),(1418,614073270923579871696223854624),(1419,8892285521011907362985),(1420,941305654340493343),(1421,7600923328665922953231),(1422,4722659247635306905629),(1423,123314123386407213708361757),(1424,12885958742),(1425,2474738731405440922702194254536730),(1426,70376865177688),(1427,72846488436349784127045776),(1428,1121528813870317752),(1429,981884780364947479),(1430,133056478109862),(1431,4095429416182511689750),(1432,6936754982421794078865),(1434,3570100274883991978216511746088991),(1435,134702188298408),(1436,1121515068162900152),(1437,779210707002671249),(1438,55617266144289887205113992),(1439,815239504021635225),(1440,1085494517749383337),(1441,1085481323140030609),(1442,1085494515601842257),(1443,62870046285209169762017416),(1444,55616823422429918951276689),(1445,569500175105554534359414202398),(1446,133051511169054),(1447,7489873533320495882254),(1448,105561371181115),(1449,1022417731935420554),(1450,131956026073200),(1451,9150512902143969075257),(1452,74960116241692341310070841),(1453,1121530463137374361),(1454,1080962878159519856),(1455,9003105606937009922230),(1456,71635238106271946609098888),(1457,65893541236683935987531798),(1458,105563720744993),(1459,864793391291850816),(1460,837749804301860987),(1461,837768498281513083),(1462,16241868923),(1463,16241352790),(1464,16174817453),(1465,106110926061674),(1466,113262180917326),(1467,136905506693288),(1468,102264782938136),(1469,136351925100664),(1470,102265185591326),(1471,136354072584312),(1472,1094494568299462824),(1473,102266796204086),(1474,1080966172666880043),(1475,864774697848676383),(1476,12470512453668838203399),(1477,869295894763380881),(1478,73147133381172415805235314),(1479,1121529909959033000),(1480,9187573047673971089560),(1481,1080966173405610091),(1482,131953878589552),(1483,126456320450662),(1484,75264524430413293931511944),(1486,1035937327380496551),(1487,65289853522526062416937096),(1488,1080947480969617497),(1489,7121271974300937879709),(1490,8255176763),(1491,8486484144393913065499),(1492,4464630033127280664598),(1493,133056342933615),(1494,126454307086364),(1495,126458467835994),(1496,1080966173405634672),(1497,136355548889177),(1498,136351924822074),(1499,12483256416),(1500,981871590654828571),(1501,7121289990348245041297),(1502,4169428084752130891790),(1503,864778000075071521),(1504,7084387477404552478753),(1505,981890280138301504),(1506,55616380669045303061651592),(1507,79173092073488),(1508,1121530463808848081),(1509,133053792870464),(1510,981890284366291008),(1511,927847086958428193),(1512,8486367051903113371681),(1513,58034269170230913495998497),(1514,1080983769819603056),(1515,126456723005504),(1516,4381475891122172345660233615540360),(1517,65288783368158364753363089),(1518,4501298320399321505818),(1519,133051108515864),(1520,133056343007334),(1521,16241844347),(1522,1085484072322023622),(1523,134156257763485),(1524,126454441304094),(1525,73148498453752361748267055),(1526,7084401006901038776476),(1527,113262583472192),(1528,119311173255368),(1529,1098983874678390940),(1530,120410617790603),(1531,133056813555917),(1532,120410282090635),(1533,56220880265119100404219918),(1534,133605361361102),(1535,12215115862),(1536,8375758671996754477194),(1537,8043712773423704948874),(1538,534854175943384603354314457224),(1539,105563317682209),(1540,594267438409104602340908195866),(1541,105560230076447),(1542,8043645194133748531233),(1543,927847086018904097),(1544,79171951271969),(1545,576514084792041504),(1546,105563720335393),(1547,8043492070646436339745),(1548,13825335392),(1549,119860592762970),(1550,981890282486972449),(1551,1035941176878686272),(1552,414381199000559647),(1553,131954281291873),(1554,1116991675178483841),(1555,1116988373757026347),(1556,136354072633434),(1557,9187577551823958278313),(1558,8892168412026620747834),(1559,833228057832972320),(1560,8855473083357954695207),(1561,465521373494125413362618785932),(1562,1116979577060073505),(1563,819741997962543137),(1564,136347495817295),(1565,136353267253359),(1566,1121528812863660241),(1567,102266997989522),(1568,396364600662482969),(1569,116004383023126),(1570,6715326495140191330374),(1571,4759723889612741492750),(1572,463918595878543382),(1573,7600878300367170240562),(1574,8486322015906839330866),(1575,69520097636378598817185848),(1576,65892213102620431249391647),(1577,12953534550),(1578,1581102),(1579,1302574),(1580,5903665253400882323595),(1581,1531950),(1582,6973445782741283364896),(1583,1121528813870317781),(1585,1089958528649273377),(1586,1121528813870252205),(1587,1499182),(1588,941322697374892064),(1589,133053457252406),(1590,8929309629489828135026),(1591,1121528812326690992),(1595,4888456902748681493528966683803784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1741ad8c331715 0x1b14088872d04d6 0x6340c286a90d1a 0x5f463186e70312) (w 0x5a2088c0a50ef6 0x1382135c05d06b6 0x4ec06688590502 0xdc5c644e184d6)) (q (w 0x4ec270811902c6 0x2eec42c416384d6 0x58609d80cd02c2 0xdc04c8ba310b1) (w 0x4ec0b181610232 0x61434686c504d6 0x5f41b686e7031a 0x58608880a50ef6))) (q (q (w 0x5641c780990231 0x288c2e9409982ba 0x943d185170912 0x12c4248659004e) (w 0x44c064809f0152 0x58e3ed87d705da 0x33c0b182bf0151 0x1f6c307816d0226)) (q (w 0x1741ad8b8b063a 0x21620b1c1d104f6 0x4ec1ab815b1692 0xa044fd885882b7) (w 0x4ec04c815b071e 0x61434686c502c6 0x2943bd817d031a 0x1dec53481610222)))) (q (q (q (w 0x6245344099814a 0x2943bd80990d52 0x26e04d816c8133 0x182a04cc0990f79) (w 0x1dc5a340a58ada 0x59408a80a88223 0x4cc0b2411580be 0x17fc505413b80b2)) (q (w 0x5861b3877a82b7 0x12ba0b1c8f11591 0x1c4563426b969e 0x108c30a84a886af) (w 0x2bd419984b086b7 0x11c42fc846b16da 0x185c3e985670c16 0x2eac30544e18f7a))) (q (q (w 0x1b16247895a8caf 0x18ba396c56112a1 0x27dc3ed462f8ac2 0x51425947b18c1e) (w 0x21261d1847e8f9b 0x26ea0f6c1ed0a31 0xac437448f1852e 0x28c0248a3491f7)) (q (w 0x185c53b49178836 0x17745678951918e 0x18e429789f78aa6 0x1eec30a87708c73) (w 0x1bac1444a0b9846 0x17dc1a989508dd7 0x17042ee49eb93d6 0x27ae29889ea9447))))) (q (q (q (q (w 0x28d63db86170ee9 0x28ee3dc86170eed 0x29a63bd88f10e71 0x1ef4599c8f10e85) (w 0x21aa534ca690c2e 0xc5434c486390c6 0x218a18ac7710e72 0x10c41d085c112f6)) (q (w 0x137a431c86b086a 0x14bc4ff44df8a62 0x16241e6858b0aa2 0x27fe165895092f7) (w 0x16043034b479386 0x2b3c2ee460792f6 0x181c4fb85849693 0x21ac43184df168e))) (q (q (w 0x13ac30b87bc8c0f 0x18042ff854717d6 0x20dc51d821d146a 0x1d0c30b87388a8f) (w 0x2d3e2c085e293ef 0x17ec47a89c312a1 0x2d3c2c28531171b 0x21ac431897b0c0e)) (q (w 0x4a425546079416 0x17844a489fe90c7 0x27fe2e085f9127a 0x14bc31c84df0bc5) (w 0x20ac4ee83e50742 0x18e650589ff084e 0x27fe3de86170ef5 0x20da00dc01b107d)))) (q (q (q (w 0x181a534c83314d2 0x28d2303c86b0c72 0x13c44ff8a431422 0x153c30085ff1622) (w 0xf7450583d50b0a 0x181c43583cf1476 0x21ac26f8b468c73 0x18e42f985df169f)) (q (w 0x282c1ea858510d6 0x282c5f28607079e 0x18e6303839d0792 0x151427588c313fd) (w 0x23dc51d84ef146a 0x11c41ee86010bfe 0xe84495854f08d6 0x21ac303863907ca))) (q (q (w 0x20dc55d8c5691ef 0x20d255dca3b118a 0x2c8455d883309a2 0x23dc1d1886b14ea) (w 0xe84495846b0a9e 0xf7431c86070902 0x115a268ca0b07ca 0x12bc207846b154e)) (q (w 0x282c26886390c0e 0x94459644d190d6 0x2b945a7889d1622 0x31942a883a108e2) (w 0x106c4bd8523138a 0x18e443584d1130e 0xb145c042518c0e 0x81c58885ab0c7e)))))) (q (q (q (q (q (w 0x148c287851709e2 0x1334048483595ca 0x20dc005822704ae 0xcc4274850d187e) (w 0x169c31f854f0b06 0x28ec58889a70b56 0x131c4ff422795ca 0x20d41d18413044e)) (q (w 0x134441c8b210902 0x181c213846b08e2 0x181c2a9892a91ef 0x6600c871c9257) (w 0x14c42bf88f512a1 0x185c0eb471d8bbe 0x151c1b983151066 0x29a20ebc9ff1642))) (q (q (w 0x75c048837906e2 0x82c18785870a9e 0xbb459082cb12a2 0x24ac38e85db0bf2) (w 0x29d426888390902 0x23dc21384710862 0x169c435860704a2 0x11c423588f709de)) (q (w 0x181c4358251084e 0x14c437541d79416 0x15444bd85850baa 0x94626886070862) (w 0xfbc4fe85830be9 0x9441d0847109a2 0xc5630381d70c72 0x161c2a785a70a8d)))) (q (q (q (w 0xd8c0068531062a 0x13bc0b5835506c2 0xfbc002861b0092 0x11cc235847109a2) (w 0x18e411f82510742 0x24ca18ac60703ae 0x1ad40bf86d302ea 0xedc2108315036e)) (q (w 0x1a6400289fd0ee2 0x282c1288a7507de 0x75c268876f0eda 0x21ac11f86390c0e) (w 0x12ec4c7883282eb 0xd8422386b506f2 0x2a942fe883713fe 0xe7c2a88acf1502))) (q (q (w 0x9bc13983ef12a2 0x1db42ff897b13fa 0x18e40eb84d10ede 0x1dc450581750122) (w 0x5fc0b286b4836f 0x1a643b88833036a 0x14024861b06f2 0x10c4239849307de)) (q (w 0x282c0db84211002 0x75c268876f0eda 0x21ac0ba80910c0e 0x165c06c801882eb) (w 0x13ac2238843098e 0x1a8402085a713fe 0x11c4235849307de 0x17fc400843108b6))))) (q (q (q (q (w 0x282c43586110902 0x28d426888391642 0x181c0eb87050f02 0x5d430b87b909de) (w 0x1af443188328033 0x111c2fe836106f2 0x9cc4ff85d512a2 0x944552858504de)) (q (w 0x25ec1f7839f07f2 0x2c8441c801913fa 0x5d430b886b1416 0x134431c86070bfe) (w 0x17e200cc1d707ba 0xe842388ae5169e 0x282c47b89c50aa2 0x6431c860710d6))) (q (q (w 0x18042ff850a8033 0x217c4ff84eb0a9e 0x28d451d8a3909de 0x2b3c2fc8b4f15ca) (w 0x2b745c6855312a2 0x178443580191416 0x254456785f9169e 0x282c56e8b8d0aa6)) (q (w 0x282a020c01910d6 0x6602080190872 0x643b586170f15 0x12044be8b208083) (w 0x230c38a40d98082 0x20e406c89ff0b6e 0xf542ef40d990d6 0x169c55380c3187e)))) (q (q (q (w 0x1ad20bac5b710be 0x1c9c376417f8c2e 0x6d41cd8a82836b 0x6427780d902ea) (w 0xc9451a8a0b10d6 0x16142ea89ea81b3 0x31120baca0b10d6 0x6d6590836f06e6)) (q (w 0x6d20dbc5b714c9 0x154453a8b21074e 0x28d406c883702ea 0x104505886b0902) (w 0x82c5a385f881b3 0x29cc27885b7151e 0x6406c8523079a 0xaba06cca0b10d6))) (q (q (w 0xb0c0618951061e 0x5d6435885f0b4e 0x13ac30085ff15d1 0x2c6c30b8686836b) (w 0x75e020801900d6 0x94641c89e91475 0x1043008a570966 0x26ac50585830842)) (q (w 0xb0e00c80d9079e 0xb0c41b8adb1475 0x2542161c2590082 0xbfc161828504fe) (w 0x364505886b0b06 0xc5653d8a348587 0x10430089e91071 0x252c06c8a3b0842))))))) (q (q (q (q (q (q (w 0x6415f843b08d6 0x27d21dbc0d91416 0x17d451d84430b62 0xff44d585ff095e) (w 0x24d455289ff087e 0x13464358a0b0032 0xff44df8a3504a2 0x180416183b7087e)) (q (w 0x104505886b0032 0x94606c83cf0842 0x104240897d0629 0x10ec4a588391642) (w 0x11c42d389ff0032 0x282c06c82bf08d6 0x89c41a42c390d6 0x252c16184f109de))) (q (q (w 0xafc21d847108d6 0x64128806503ae 0x75e06c8a0b10d6 0x20d41d98027044d) (w 0x11ac27884ef1296 0xafc21d82c308e2 0x3641e7886b0032 0xbfc4a842279416)) (q (w 0x282c435826f04e6 0x161c2ea88fe84a3 0x89c21f83fd04a2 0x3641e781d70122) (w 0x36600c886b1416 0x75e34c80df0e71 0x2262113c2bb1221 0x310c54e42518682)))) (q (q (q (w 0x239217fc0dd0587 0x169a18ac44706e6 0x27fc43085b71532 0xc5443583b381b2) (w 0x2c9a18aca0b0886 0xd944e182350aaa 0x17d447a85fb0b82 0x15444a543b78032)) (q (w 0x231409a83b70a17 0xede00c84af0962 0x36456789030bc9 0x21ac1db88388a8f) (w 0xc565058443062a 0xede43583b71415 0x364430839d08ad 0x15441f6800b10d6))) (q (q (w 0x288c1d045978032 0x21ac06c85510b2e 0x17e45f685e48b2f 0x3641d085c10f9a) (w 0x17722edc7eb10d6 0xe740db886b01b2 0x21ac00c85970bb6 0x2c822cbc5510aa6)) (q (w 0x28d44ff84eb137a 0x146c2978523154e 0x282c3008a3b0b2e 0x28ea2cbc3b710d6) (w 0x23fc4ff85b113ea 0x148c50e8aa7146a 0x176e43585ff0a5e 0x8d451a84d10b19))))) (q (q (q (q (w 0xe6c49f85fb0c7e 0x8d42c344d190d6 0xa5c2cd45e58bf6 0x17944a88a8713ee) (w 0x27fc2a385ff106e 0xedc2cb85db10c2 0x21ac06c8a0b062a 0x1704229431586e6)) (q (w 0x21ac18a89a70bea 0x3640ba8856876f 0x28444ff417590d6 0x13bc2e08a8102ea) (w 0x148c1d08951146a 0x18042ff852f0a62 0x28ec1f0886b1416 0x21840da89fe82eb))) (q (q (w 0x114a0dac86b01b2 0x21840da8a3518be 0x154c2a88a3b02ea 0x282c06c83b70a9e) (w 0x6d618a883910d6 0x364278837914f1 0x21ac0da83b30b1e 0x2bc428043b79416)) (q (w 0x2c844a883a7046a 0x13ac30085fb11ea 0xecc1db8a351476 0x114e505886b036a) (w 0x10842a3c7191641 0x28ec51a883908a6 0x20e2229c315076e 0xedc51d8a350a8e)))) (q (q (q (w 0x114c2988a5f062a 0x28ea229ca0b10d6 0x28d4229854f1466 0x20e40da83b3076e) (w 0x18042ff886b062a 0x185c33f41b59416 0x30f415f43158d0e 0x282c43580d90767)) (q (w 0x154c2a88174876f 0x282c2c585890a9e 0x24418a8279076e 0x20cc41c807100d2) (w 0x2ad20bac1b51416 0xe844a8846d1436 0x14bc29885530a16 0x202c00c858b0b12))) (q (q (w 0x244034831504f2 0x21ac0ba883300e2 0xecc50581b501b2 0x21ac4198069062a) (w 0x5d606c8a0b036a 0xe6c1ce882b14c9 0x282c06c886b0032 0x154c26883a0862b)) (q (w 0x29f42ee89510b82 0x282c06c886b150e 0x26842db88f88767 0xf7451a840f095e) (w 0x180421084091402 0x5d44358a0b01b2 0x27142a881b6876f 0x10320dbc9a118be)))))) (q (q (q (q (q (w 0x114e074847f1456 0x2a9c4ff8aaf1475 0xc541d9851b04d6 0x28d41d3845313ee) (w 0x6430083b7036e 0x5d44358a0b01b2 0x6659081b51066 0x20e40dbc3e11475)) (q (w 0x5d430083a7081a 0x13c44cc426b8032 0x28d218ac53110c2 0x21ac18a8b2104d6) (w 0x2542135c0d91416 0x284c4ff43b393c2 0x28ec58885fd07c2 0x28d44a88acf06c2))) (q (q (w 0x18042ff852313c2 0x20e4135886b1416 0x3645a443b78032 0x21ac50583b70766) (w 0x311c590426b84d6 0x148c51a8a3b07c2 0x20e40ba886b1416 0x5fc43e41758032)) (q (w 0x2c820bfc8390252 0x20e42ff84ab088e 0x3640ba886113fe 0x64135817f10d6) (w 0x20e40db81b51066 0x4bc25540198032 0x6600c804081b3 0x303c13787e70e45)))) (q (q (q (w 0x154c2aa89bf0d02 0x317c00c876b0df6 0xbb44d085c3062a 0x154456a40419652) (w 0x109c63289c5148e 0x317c18a85c30082 0xdcc61640419342 0x22741c284cd17a6)) (q (w 0xbb412c801913ca 0x6841c24175918e 0x13ac0ba82790022 0x231c42c8abf14ee) (w 0x3c006800914da 0x154c17684df0b86 0x178c2ee82590a9e 0x64430858b0b0a))) (q (q (w 0x140438885448023 0x217c42c85e709d6 0x21045368abf00a6 0x291c007800d0012) (w 0x14c428d854f0aa6 0x6430541758022 0x217c42c85e702ff 0x14c3358a471082)) (q (w 0x14c4007800d0012 0x28840ba8a370022 0x14e28383a08023 0xb440e7844f08ed) (w 0x46020801082eb 0x1dc43ad88d90d79 0x18cc5e441b58032 0x158c3dc40118022))))) (q (q (q (q (w 0x64445c8aa2836f 0xc44301869b0d6e 0x1bec2a985e105da 0x182a0c8ca87066a) (w 0xdbc3aa426b8bd6 0x16dc3c9878d04d6 0x64020876b0322 0xd4c15341918022)) (q (w 0x2bcc56c80c31546 0x16dc49185a70b52 0x646008819110ae 0x104008878d02fd) (w 0x13bc0c88b0c84d7 0x106020801104d6 0x143a0c8c187138d 0x1daa135c99d078e))) (q (q (w 0x10e42c443b396ae 0x10363f38c5a876f 0xdcc36c44778032 0x13461be8aeb11ca) (w 0x13443b6836718a5 0x13ae1bb8bfe89a3 0x20c2280cc5311c9 0x2252283c03301ea)) (q (w 0x17c12c850b94ea 0x10840b68047014e 0x48c24087990fee 0x8c01981d10666) (w 0x134427586d9026e 0x14041b3876d0032 0x1e741368920808f 0x14d429687a10f4a)))) (q (q (q (w 0xdc4146452d8a66 0x14b410a83db0b06 0x14b62a7876d0d06 0x1e843928b0f0af5) (w 0x9641388421086e 0x14b404f80a118ee 0x6409b80330a9e 0xccc2fd815906ce)) (q (w 0x4dc01580230052 0xf844b3410d821a 0x1a42a8879f15ae 0x28420c86830f0e) (w 0xe842fd83fd07f2 0x33c0ac8799021a 0xccc09f8797008e 0x4dc01580230066))) (q (q (w 0x11e27586d90a02 0xb7411682b50691 0x1db4034c381070a 0x11c17683190032) (w 0x134437e879b01ae 0x140439f8325029e 0x1034341404783f6 0x6401984d1013e)) (q (w 0x43610582ed0eda 0x10363b684d108ed 0xafc39289850f41 0x103434180a900f6) (w 0x46c0678159021a 0xd2416085d10902 0x1e941c08385045a 0x1e6c176820b063e)))))))) (q (q (q (q (q (q (q (w 0xc940a784d10dfa 0x11c09b803303f6 0x14041b3876d0032 0x1e8436680a8821b) (w 0x1e1c3fc85e90842 0x1ec03e87990e4a 0x1e82206c4eb0db2 0x29d43cc855109ca)) (q (w 0x174220cc48109a2 0x106423bc7a5109a 0x74c20686830833 0x12040ac876d0032) (w 0x153c2fc85b10242 0x11c08681190bf6 0xccc1b381370066 0x6420c440d8a02))) (q (q (w 0x17ec09086830902 0x11c08685f90b62 0xd9c19981370066 0xf3c22244198a02) (w 0x17ec20684190142 0x46409080cf02b2 0x4dc0198047021a 0x1bfa023c5010666)) (q (w 0x436066815916c2 0x10362ec82cf0645 0x8dc2ab87e10151 0x106606681590dfe) (w 0x464087849508ed 0x16c4238840d0832 0xc42fc84810032 0x14040238333026e)))) (q (q (q (w 0x564011811a821f 0x106601880a9014e 0xafc03d82210f41 0x88601880cf021a) (w 0x48c0b682cf15cd 0x96420c85f90442 0x432110c76d0062 0xbb409081230046)) (q (w 0x13440878221070a 0x4dc01880470666 0x11e3b680190a02 0xd9c0238a570a01) (w 0x20343d040478a02 0x43e1a8834c821b 0x59209bc1ab008d 0x35c0344221812a))) (q (q (w 0x1e6c091811b05da 0xc9439f84d10dfa 0x1db400c81fb029e 0x432034c01706ce) (w 0x1c943d2810d857e 0x1d418f820b0152 0x4040e5812100b2 0xd9c3b6873f09a2)) (q (w 0x1a406480cf002e 0x2b7a03ac1ab006e 0x1e9408680a907b6 0x48418f820b0422) (w 0x1ec01180270e4a 0x134403480cf00ea 0x1db401b81ab0e7e 0x142a013c01706ce))))) (q (q (q (q (w 0x108c3d086cd022a 0x6ac26884a90842 0x1db400c81d30f32 0x120409b801706ce) (w 0x464067849680d3 0x162a03ac21107aa 0x1d410a81170442 0x2e6203ac0370356)) (q (w 0x9843d08075063e 0x1c943c3806904b2 0x1ec03e8023004a 0x5c1b3876d006e) (w 0x32446b4075826e 0x5c0d580450396 0x6ac59a802700ea 0xd9c3b680370f32))) (q (q (w 0x1b640138481002e 0x436064816480f7 0x1a43c381110396 0x1ec12c8093012e) (w 0xdc0d5802700ea 0x17c2854027826e 0x134425484210142 0x6401b87990356)) (q (w 0x9c00b83670eda 0x178c426406984b2 0x1d63b684d1130a 0x82c107872500d2) (w 0x1a600b836704e2 0x1a403dcb19014d 0x1db401b87990356 0x9c36c801706ce)))) (q (q (q (w 0x1e84366807a80d3 0x74c3cc81ab00d2 0x5c1b3876d006e 0x59a034c0270db2) (w 0x48c17683810676 0x6401b81ab09a2 0x4dc00b83670eda 0xba03dc0690902)) (q (w 0x17c0e583a1078e 0x82c103809f00b2 0x33c01b81ab0216 0x17c49340938192) (w 0x1c9204bc09f042a 0x25c138820f00ea 0x24c09081010052 0xd9c0d582bf0f42))) (q (q (w 0x12040138037002e 0x1ec06480cf00d2 0xe8401583da80eb 0x16402f81210396) (w 0x29c050820b041e 0x1ec06780c900ea 0x6ac01380690902 0x5a013c4eb006e)) (q (w 0x43c598406986e2 0x6ac0238017004e 0x1bfc066816680eb 0x5c013810f00ea) (w 0xd22013c1ab008e 0x138a023c22d03fa 0x1bfa03ac4810032 0x14fc317407b86a6)))))) (q (q (q (q (q (w 0x98c2ad860b0af6 0x25e2d88ac88127 0x642066c33b126d 0xd9c00b410f84c2) (w 0x45653a88568223 0x98430984d10709 0x4de5b7860a822f 0x1fca0c8c5610b1e)) (q (w 0x184c03681c9068e 0xa44277885e8443 0x1e8c11080e105c2 0x213417982ef0322) (w 0x1a7401386b9022e 0x1bf43cd876d021e 0x77c27c84d10efe 0x1b6457086130e7e))) (q (q (w 0x5c1b3872517fe 0x98447440278f32 0xd9c392873f0eda 0x2612013c027002e) (w 0x14ac03d40e189a2 0x21345478b111502 0x9c3ce801701c2 0x9e08887250eda)) (q (w 0x106c20e83e512fd 0x9c09b407b900a 0x1c9408880190ac2 0xbb40708724804f) (w 0xd9c3b64027804e 0x182a013c017004e 0xdc401340e18ab6 0xff44694027802e)))) (q (q (q (w 0x283208bc5f513b6 0xbdc4a741378402 0x8064b086828323 0x17042fc8a5b0bc1) (w 0x1c94123860a8443 0x1072034cb6f00d2 0x17e2123c51309ba 0xd9c00c42cf8b8a)) (q (w 0x802034c01700d2 0x80626889e3057e 0x964199c2bf0b15 0x13444b083850d06) (w 0x2a3a1a4c3a10a66 0x1e84176884d0a62 0xd360888069004e 0x8021a8c2bf0b19))) (q (q (w 0x233c2de87a5109a 0x1cfc1a985531546 0x6403480270f42 0xdc439281110eda) (w 0xcdc25843db802e 0x15441a444198b46 0x1bfc3d2884d0402 0x1cfc2df85b70b7a)) (q (w 0x6403480270f42 0xdc439281110eda 0x9e2fc83db002e 0x11ac2c388871491) (w 0x2a3c43085ab0416 0xe02034c5b70a62 0xcec1a786ff069a 0x643b683db004e))))) (q (q (q (q (w 0x5e00b84d10222 0x782013c56b1011 0x9c02182f30376 0x192a013c1df070a) (w 0x5fa021c483090e 0x15a4305411186fa 0x10a421686408377 0x8060c188d883c3)) (q (w 0x1b6a1a4cc170edd 0xd36263847d1656 0xf6e3b382f70ea1 0x10b600c83850da5) (w 0x7360e681cb0515 0xa2e3d7812f0ec5 0x1d343bd880d0fb5 0x120e5c3877088ef))) (q (q (w 0x310226ec9bb0db9 0x13411944eb891e 0x1224271423384ae 0x1f4c5b6891c8a17) (w 0x641b983790122 0x159c3e9452d86da 0x151662e85fa8a5f 0x21222a3c23d0bf5)) (q (w 0x3843e945558886 0x8ca2c1c37d0032 0x2b141db841d03f2 0x10e41ba82790102) (w 0x8ce00c891c83f3 0x14bc305459786fa 0x2441be80190a5f 0x166e2c187d703f2)))) (q (q (q (w 0x2ca22e2c5970121 0xbdc35487db14ea 0x1e8a2ecc2ed05ea 0x10c44e245db81d2) (w 0xbdc2ec87db0aa2 0x2640888bab070a 0xf322eec37d0032 0xbdc2ec87db0862)) (q (w 0x148c23087da8bb3 0x18ac28886650a36 0xe0416f833d03b2 0x1c4c3e285db0bb2) (w 0x6429686e70132 0x9a4132865706fa 0xdf400c85dd04b2 0xdd43a684f10fae))) (q (q (w 0x160c3b287d30b8a 0x11fa132c59b0d1a 0x2214305426981d2 0x9961be801904ca) (w 0x14ba296c3ab132d 0xdac04887bd0f62 0x922132c2650ef6 0xc9c1c145838c0a)) (q (w 0x166e2ff80710b06 0x29c054804500c5 0x2db41324045806e 0x996130859a80c7) (w 0x1b9a2e2c36700c5 0xd408f45d986e6 0x177613089008bb7 0x115c05e80b7023d))))))) (q (q (q (q (q (q (w 0xe6c01d8a75063e 0x17fc48245e5873a 0x17ae51c82aa8bd3 0x1f9a04dc09d0135) (w 0x6c4054409d8bfe 0x18e60cf84a88c0f 0x192e37286130db9 0x1a8436e81870905)) (q (w 0x122c3384483977e 0x199657a860a8caf 0x1db229cc3fb0a71 0x2e843dd467196c6) (w 0x1a1c3ee8a8a8d07 0x183c3ad469d8ac2 0x67235cc8c1184e 0xf04290419d8616))) (q (q (w 0xc1c2dd8ae48a43 0x11c44438498860f 0x186a238cae51652 0xfdc20e45bb800a) (w 0x2e744d1461b883e 0x183c34741f783ee 0x122425446cd8d0e 0x1bae1b88b6c8dcf)) (q (w 0x1bb617b848902b5 0x1f6c04c874d002e 0xd9c5e58be30f7a 0x271c5ef46fd96da) (w 0x252c34685e504be 0x14c42c58633057e 0x2f2c04c874d0bfe 0x17e42e083a10616)))) (q (q (q (w 0x2f8c37e85fb0aa2 0x31b457a86eb0122 0x2db437e8a810bf6 0xe7421a8a648b83) (w 0xe8427082208bcb 0x162c2c383fd0bca 0x17041a988590a62 0x1bf41858bcb1502)) (q (w 0x2db457a85ff0132 0x2f2a110c6eb0122 0xdbc2e2874d138e 0x96404c8b6d0bfe) (w 0x2ab402044e18442 0x17061858af5161a 0x2642ff85510829 0xc2c5e5822104b2))) (q (q (w 0x29e45698be0882b 0x13c42e0841514ea 0x1bac11082590122 0x10563a684e10d52) (w 0x96404c85ff11a9 0x10543ed874d0442 0x2db41b78b6d02c2 0x1962110cb6d0bb2)) (q (w 0x9840b044158292 0x11da270c6050496 0x145429485e586ce 0x8843eb8b6d09e2) (w 0x2f841d782d90132 0x1f5c27081d903be 0x10721d7cb6d0442 0x2c3434683ad100a))))) (q (q (q (q (w 0xebc032807100ce 0x31ac5b68c5b073a 0xebe5b685d916da 0x2fdc4f385451795) (w 0x8843eb8b6d0bfe 0x1792270caf50132 0x1bac04884e1144e 0x26411087d716da)) (q (w 0x10521d7cbe3075e 0x30c2584415828e 0x196457a841509c3 0x7fa28acb6d075e) (w 0xd4c0e4833900da 0xbbc17986050452 0x70c2f4833880db 0x1f143c2871300da))) (q (q (w 0x2bd45b684150132 0x8843eb8261047e 0x19640558be30e9a 0x1f5c04c8985075e) (w 0xdcc5a685150442 0x2fe4513406d96da 0xd4c11183388157 0x3429a8a288387)) (q (w 0x43c354849515e6 0x1f5c2ff8373169a 0x2db4110806d0156 0x365f1874d15ea) (w 0x340ea82ab0385 0xebc20a806d0016 0x11dc5f18af516da 0x8843eb837d17c6)))) (q (q (q (w 0x316c5b681610132 0xd44344400d96da 0x1b6130825f0fa2 0xe84258846b173d) (w 0x20f4019802f075a 0x17fc17a89ae8133 0x1b041a58bcb0676 0x2f8c3a48b6d06aa)) (q (w 0x1ee2055c00d0bce 0x1f5417b894f0332 0x1b041a58bcb0676 0x2f8c3a48b6d06aa) (w 0x1632087c00d0bce 0x17cc4ee83f7116a 0x178c2ef8a750926 0x2f2c19d8af50bfe))) (q (q (w 0x29b418f85310696 0x1a945b6834f06a6 0x43c00685e70156 0x2f2c1aa86c10332) (w 0x342f38b6d0696 0x2ac3f987d08157 0x17fc0cc86eb0122 0x1b041a58bcb0676)) (q (w 0x342f38b6d06aa 0x2ae00685e70f72 0x43e30283a708a5 0x162a0b0c8d50fa9) (w 0x5441c041c38a62 0x9a0a8c5ff020a 0x2444c2826105de 0x1f442ac83710452)))))) (q (q (q (q (q (w 0x2db419286050bfe 0x342f387490f82 0xbd40a8893a804f 0x9c2e08bdf1366) (w 0x24341d08a4317c2 0x3a44a587d50802 0x2dbc47c8bf70dda 0x51c5f1874909e2)) (q (w 0x2d3409f86c10306 0x2db42fd8af5028a 0x179c3dc80ab0bf2 0x1f441f4027801a) (w 0xce41b88a5c828b 0x54406185ea82a3 0x9c2fd84b10966 0x2f8c0558b6d15ea))) (q (q (w 0x9c1b38776804f 0x3600685e716da 0x17fc3b783490701 0x2ae5a88750804f) (w 0x23942448ba51769 0x3744a141838b92 0x16dc2e88b7a81bb 0x37422185ab0b62)) (q (w 0xddc5be800d0bfe 0x2de447280dd86de 0x299a0ffc2ed06de 0x20ec42f85b71292) (w 0xdbc006836903fe 0x276c17f88e483ff 0x13bc4d3852b16ee 0x2a3c42f85b70902)))) (q (q (q (w 0x2df440a800d10ae 0x7fc1b78b7906ee 0x20ec18180dc8443 0x2ac5bd8b7915fa) (w 0xdbc11080dd86d2 0x2c1c1b780dc8443 0x37600681ff0442 0x142417580d70585)) (q (w 0x13bc57e89a70742 0x217c2408493092a 0x341888857151e 0x7fe06e836f102a) (w 0x8862de844d0b55 0x17fc54889530b55 0x341b781ff16f6 0x35c28081830a36))) (q (q (w 0x2dec28482eb06d2 0x88e277836f03fe 0x9843b184cd0fa1 0xcec2a78b650706) (w 0x167c2fc85f511fe 0x255c1f4813d095e 0x2054274800d0bfe 0xbaa155c0910156)) (q (w 0x13bc5a981c71322 0x9845c9806c8587 0x1b45b2838280db 0x1614007833b10da) (w 0xfdc0f485bf0bf6 0x18b417585ab153a 0xb0c0778451081e 0xddc1ba80910556))))) (q (q (q (q (w 0xe8411184ef01ba 0x2ac00688150442 0x3e1b785ff06d2 0x93412582611709) (w 0x17bc3ad406d8c0a 0x7a60558c0b031e 0x1ec125cbc70cf9 0x194033807116ea)) (q (w 0x1a22155c4ef102a 0xe0c12c825f087a 0x97e2ff85ef0e12 0x1084212808d16e9) (w 0xb0e2ff867d0952 0x30b41c185bf11bd 0x97c161843d04b2 0x764286818300da))) (q (q (w 0x7a400780ab16f6 0x2edc2ff81ff06d2 0x13bc1ba80910556 0x2df400688150442) (w 0x11f2007c36f06ee 0x35c1d18afd0306 0x2dec00782eb0a2e 0x7fc1b783690446)) (q (w 0x167c4f9400f89de 0xe8443685f50b12 0x1b62a982e508be 0x88e1d0855713dd) (w 0x2dec00783090305 0x97e1b780dd03fe 0x13bc03685b113b5 0x2df40f482230736)))) (q (q (q (w 0x2ac186830516d6 0x3c17680dd0612 0xddc0ff8b7b0442 0x1744006836f102a) (w 0x7fc5bd82ed0bfe 0x3e1b7800f04be 0x1b617685ff0ba1 0x2e5c1d3818308f1)) (q (w 0x2bf42d7844316f6 0x7fc1b4800d001e 0x2a142e640dd86de 0x60c23c83a30bfe) (w 0x110c2d485b116f6 0x340078afd0b5e 0x3741b781ff06d2 0x7c40f381f681bb))) (q (q (w 0xbac63489150382 0x2dd40c18bb706ea 0x2dec4bb80d701ba 0xda40068815001e) (w 0x1b41b785ff03fe 0x2dec2d481830b62 0x7fc1b4800d001e 0x60c23d406d86de)) (q (w 0x2bf42d7844316f6 0xda41b7800d001e 0x7a2007c06d03fe 0xddc5be800f06d2) (w 0x884006400f86de 0x72a06ec81500db 0x2ac4d681ff8796 0x88e2e882ed05ee))))))))) (q (q (q (q (q (q (q (q (w 0x15641d088871055 0x8844a483fd0cda 0x205400685b7134e 0xaae1b68b7c84bf) (w 0x6840c682c38156 0xbfe15f82e58496 0x2de2184c3fd13b6 0x2ac44d819f0162)) (q (w 0x20540be891b06da 0x7a4409838e8693 0x156411e834916fa 0x16c42df85f305fe) (w 0xf4c00b84890612 0xff433683a1079e 0x2edc0be800d0bfe 0xc6405842ff96f6))) (q (q (w 0x26b41af8b790163 0x2edc0be81e90312 0x17fc4648b788613 0x5f44d6835f0162) (w 0x2c61d083d3079e 0x122405887f50155 0x2edc5c185ff002e 0x17d42d885fb11ea)) (q (w 0x1fac0a182228163 0x17fc4648b79102a 0x26b2111cb7b1706 0x2df40f48309006e) (w 0x2edc244817d0446 0x2e0c2ff88c916f2 0x50c0ff422396f6 0x2df44d6835f0632)))) (q (q (q (w 0x92c0d0818d0156 0x125c4648b790446 0xfdc20784b3002e 0x17d42d880b10736) (w 0x17fc17f88f50bf6 0x2edc5c1881502fa 0x3c12f80dd16f6 0x1acc2f786c08163)) (q (w 0x2ac0c282aa83ff 0xc641c742238332 0x44c0b642ab8502 0x9ec11e8b8b0c0e) (w 0x17e42df82ab16d6 0xbfe006835f0bf6 0xfb40e5807f0e55 0x17e02f80590742))) (q (q (w 0xa1403c80730399 0x17c05480a104e2 0x113459f8b6b006e 0x4d43f584b11676) (w 0x5f417f81e916fa 0x88c0ff800d0c5a 0xb0a0e5c2e5102a 0x72c5bc819f0312)) (q (w 0x12ca058c0b1176e 0xd5409f85fb02a2 0xdcc1b38b648397 0x1e9a0e6c0b10396) (w 0x17b460a41e99616 0x7340588373181a 0x2c41b381cd03d2 0x3ce07a80f28163))))) (q (q (q (q (w 0x62020c30b0081 0x6c4155419d833a 0x88e2b6840a839b 0xd5a09dc1a50275) (w 0x21cc5fa42718ada 0xb0e21a801a8557 0x272172c5f101b1 0x18543f7409d8316)) (q (w 0x4de27a81368317 0x174a17fc1890941 0xb4c0ba43098c1a 0x8630b802082eb) (w 0x1bb2169c6010805 0x18443054319831e 0xdf400c83828693 0xd5e30988a286a3))) (q (q (w 0x13f428f87290751 0x190c22580af05c2 0xe64320865f0ca6 0x138c260845d0c92) (w 0x6f42e843af877a 0xd420dec5ff08f6 0x2f0c3bb43bd8676 0xf4e2f687c88797)) (q (w 0x17a1f4c5ff1179 0x5a40bd872f012a 0x74409a81a30fd6 0xfde4b0824a80bf) (w 0x7445bd8575008a 0x125a022c3790122 0x2c408d8045079e 0x374078800f1706)))) (q (q (q (w 0xde44b08090808b 0x1140d384038496 0xfa4066805f01aa 0x3c400388150162) (w 0x2e0c5bd82f701ba 0x69c1fb4045801e 0x151c48d405f96f6 0x205402f811901aa)) (q (w 0xde404880f1000e 0x1141918b6b019a 0xbdc06e837d0162 0x3c1b98b8316f6) (w 0x1140188402808b 0x2dec0078b830162 0x261462b404586e6 0xe8447f8b9500bf))) (q (q (w 0x3c5c182f70162 0x462066c00d0b7e 0x12cc16582d102e2 0x342df88150bf2) (w 0x142ac866107da 0xd41cd81d501e2 0x342df85f482e3 0x37402280cd02e2)) (q (w 0x2682022c37316f6 0x3362db8aa7092a 0xd6c12f8c0116e9 0x2e5400380050162) (w 0x16ac42f84ef019a 0x33600688150b6e 0x2bcc51e8949148d 0x13bc5db80cd0902)))))) (q (q (q (q (q (w 0x34022885f0b6e 0x3fc5bc404586e6 0x17fc2db8a08819b 0x2de417a80b1001a) (w 0x3c1b98b83008a 0xbd42ff889681bb 0x16c462185aa82e3 0x3745bd883b02e2)) (q (w 0x340228b7901be 0x11600783731706 0x1bd406eca510c3d 0x37433541718de6) (w 0x3760b885ef0e16 0x5ea0b8c25d18ad 0x4f40d187eb009e 0xcf41a286f503fe))) (q (q (w 0x17bc3ae404f902a 0x12244a1425d8f82 0x1e0c2f7875284bf 0x8b40b880dc85a3) (w 0x9742ff8381070a 0x13c1c040dd85a2 0x3940758b7901ba 0x114412f80d701be)) (q (w 0x205400685ff0886 0x25c2d5404f85ee 0x2c40068489009e 0x2e0c5bd82f7008a) (w 0xdcc5db800f06e6 0x29d40668bb6809f 0x255c1cd852910c2 0x110c22881c70286)))) (q (q (q (w 0x217c2db85ab09de 0x2e0c0068045009e 0x1161b98815001e 0x2ddc27789490b31) (w 0x13e006885f0b6e 0x2dec2d582fb012d 0x122c0078b83001a 0x13945ca40978886)) (q (w 0x1141b680aa819b 0x12243fb404586e6 0x17fc210804f16f6 0x2edc0228b7d0162) (w 0x336066824a81bb 0x25c4ae40e58506 0x1145be800f1706 0x12240b140978b92))) (q (q (w 0x3ae1c382ed176e 0x3ae075804f16f5 0x12240068a6f0b55 0x1145be804f16f6) (w 0x58e5db800f1706 0x2e41d0803b0231 0x12bc4fc80b307ca 0x1ca45ba8a6f0962)) (q (w 0x17cc1c48589172a 0x122440a89ad06be 0x734072403b96fa 0x9ec13e80cc8167) (w 0xec1c780b316d6 0xee244800d0b7e 0x58c01d809716f1 0x3ac0278b7b0912))))) (q (q (q (q (w 0x20545db80dd0442 0x2c4007800d1706 0xeba01dc367008a 0x19442e882031712) (w 0x138c25484bf03c2 0x7fc2e6895d08fa 0x17fc0d881ad0496 0xb4412e800d0b1e)) (q (w 0x12240748815093e 0x2dec24480968167 0x2ca04bc367009e 0x15bc22185ab0b62) (w 0x34244809716f2 0x3c5c1803b0162 0x13c5bd804516fa 0xee1b38bb706ce))) (q (q (w 0x3a4221825f176d 0x3c5c1804516fa 0x174401d8182809f 0xbdc02785ab0b62) (w 0xec055800d0bfe 0x2daa027c00f1706 0x17e44d382cb0476 0x15bc2408857127a)) (q (w 0x2dec2db85ab0886 0x345c18b7d009e 0x291a027c045001e 0x17e404bc353069e) (w 0x217c2db893d0167 0x10f205cc04f001a 0x244262868f050a 0x11341d089db06e2)))) (q (q (q (w 0x33604b833b09de 0x1f641c1826118b5 0x17e419d80cd11fe 0x2c400685ff0b52) (w 0x2dfc01d877d009e 0x120405c80450dd2 0x3760a48630819b 0x20143ec80930d1d)) (q (w 0x24e2ff8421084e 0x1cac011807d17b1 0xf941d088fd006a 0x37433180931302) (w 0x11443ea81cb01aa 0xdc404885bf089a 0x1ba401d8b7f019a 0x13c24080b9008a))) (q (q (w 0x55c06a40dd801a 0xd4c08f81210672 0x292c19188bf042e 0x1cc400f82df049a) (w 0x1403881d903d6 0xe9c3e785190412 0x110c30282690746 0x2443a780e90efa)) (q (w 0x39406e879481cb 0x3342df859f06e2 0x1ba45bf8451089a 0x3c00684810172) (w 0x2e6027803b008a 0x3c374895d0e9d 0x33605c8443008a 0x3762db852b0165))))))) (q (q (q (q (q (q (w 0x250a072cb110019 0x39404b831f0996 0x217c27780dd151e 0x3422180b9019a) (w 0x25e0278045001e 0x13c2f98a570961 0x25c41485ab16fe 0x9440140b9801a)) (q (w 0xaac417894b0382 0x13bc28b83c90736 0xf241ea800d0b5e 0x342de882916fe) (w 0xe8454e85fa819b 0x2dfc02780b9019a 0x25c41485ab0b7a 0xcc10a40b9801a))) (q (q (w 0x12c454e8a56819b 0x16ac2de83a1009e 0x25c4148b7f01bb 0x252c5bf40e5801a) (w 0xe6c00680971052 0x252a075c40101ca 0xd5c34741578736 0x7cc47987bf0fb2)) (q (w 0x295c048854f0126 0xaac41781c706e2 0x1f5400786050962 0x13bc1d5882916fe) (w 0x3ac3ca800d0b5e 0x1ba402780b901ca 0x20a42d585bd008a 0x32049c00d012e)))) (q (q (q (w 0x238c367409781ba 0xf0c15a81368173 0x9842e785d10702 0xe144dd81b904b6) (w 0x25a06ec0e905be 0x274204bc40102ae 0xe0411684f70582 0x76c0dc838501ba)) (q (w 0x12243b880e905be 0x9a4087839112ba 0x2441d0807107e2 0x113422185ff06e2) (w 0x24c027803b0162 0x56a072c00d012e 0x3c0728739109e 0x24c2e4803b0162))) (q (q (w 0x24c058815a81cb 0x3ae01d800f0e72 0x43e3a587290e85 0x1724007884f01d5) (w 0x110c13440eb8126 0x1fa209bc0eb012e 0x12242e48bb30a1e 0x4dc2e783a30a36)) (q (w 0x17fc4ed85b10b3e 0xe6c04b8093001a 0x149445d413781ca 0x3a41d183a70f6e) (w 0x25c221813704d2 0x24c24480eb01ca 0x25c22180eb12ba 0xa142cf80b281cb))))) (q (q (q (q (w 0x4de0ad86d281d7 0x39409b84890db9 0x24c01d80450162 0x172417b884e81cb) (w 0x1d0c2ff8676826f 0xbdc2e48b13026e 0x221c0758a72826f 0x22075c577092e)) (q (w 0x1bc42df886d050a 0xe845fc88ff1016 0x11e41d180eb03e6 0xafc22884430802) (w 0x13543a340eb889a 0x1d0c577844301d6 0x13c02280b9026e 0xec2e4800d0162))) (q (q (w 0x24c07282f7012e 0x172417b884f001e 0x3ae007809301ca 0x214209bc48912b9) (w 0x3ac39c895d0912 0x25c22180e50172 0x172401d8045001e 0xbe41d740978126)) (q (w 0x1b2c00985d10b9a 0xaac2d886b50df2 0x17fc22185ab074a 0x1da424f80b10b1e) (w 0x3c39c80e90ee6 0x13c41780930912 0x1ce44ae800d0076 0xec3b88489001e)))) (q (q (q (w 0x12243b840e58126 0xcec0a885fa81d7 0x2c42ff84b30702 0xec428804f01ca) (w 0x24c2e4800f0912 0x55e27e83a882a3 0x55e0ab80af08fd 0x19a431d84610532)) (q (w 0x724310861f0c8e 0xe1415a834703fa 0x1c1c35e80130702 0x52409f89bb05be) (w 0x213c42880e902a2 0x3c2ff87b50e0a 0xc9401d80b10b1e 0x122407280970b92))) (q (q (w 0x13c4178093091a 0xc640494151801a 0x3c5ab815a82c7 0x25c04985c90162) (w 0x16aa04bc15101ca 0x17fc4ae84431216 0x5c60a88093001a 0x245433d88f30de1)) (q (w 0x6c63fc8421085e 0xfcc25f842b0579 0x1d1c28e850b0952 0x2c4006858f0bfe) (w 0x172402781cb136a 0xbdc007874b0e76 0x5443a581b10126 0x340278097105e)))))) (q (q (q (q (q (w 0x3c04980e505ee 0x2441a380d28363 0x2c7c58980890c42 0x6e61dc8145107e) (w 0x7062fa83fd1301 0x5442ff81b10ba1 0xc6437881c10b62 0x20bc5fc809301ca)) (q (w 0xf94007800d009e 0xc643788a6b012e 0x24c00783e517f2 0x25c41780e500da) (w 0x6e20e0c00d009e 0x34c0ad82b90602 0x19ec04480910a16 0x24543788145107e))) (q (q (w 0x1cec2e485ff084e 0x1f7a0adc7450dde 0x17fc358815b0362 0x39404980b1001e) (w 0x72c006882f02a2 0x1b40e083a1009e 0x1b60728163012e 0x39404982f702e1)) (q (w 0x1b6007806d0e86 0x118414c800102ad 0x187c32386690c76 0xad41a381c90c42) (w 0x26ec1c0838503fa 0x25e17b80e91596 0x130c3338b1d0b65 0xfcc23283c10c92)))) (q (q (q (w 0x142c25485d30ba2 0x2c4006858f0bfe 0x1b7c36a86d3093e 0x11401d806d0172) (w 0x1b740498489001e 0x1b6a036c04500da 0x6f2072c6e30bda 0x12341a3815183fa)) (q (w 0xb7c04b8381070a 0x3a417b85ff1376 0xe1415a804682af 0x3a44dd82df0702) (w 0x163c2ff8157008f 0x13c19280b1001a 0xf2c007873505ee 0x1b407280930076))) (q (q (w 0x17b43e0870b008a 0x2c42ff804682af 0xf2c17b804f064a 0x11407280930076) (w 0x3c036815b8e6a 0x58e2f687c10e16 0x12f41ef84490949 0x6f431e870d0532)) (q (w 0xd1c0fe862b0392 0xb7c1c08385068a 0x55c0b181291376 0x17b438587c10f06) (w 0x2c4006858f0bfe 0xf2c17b804f064a 0x39407480930076 0x3c0368735008a))))) (q (q (q (q (w 0xe9c06e81e282af 0xa6400080af08fe 0x18f431a84850b66 0x18ac31481bd0cd2) (w 0xd1c1c281fd0c42 0x9c4dd82df068a 0x53c3d4870101d2 0x342c785ff05ee)) (q (w 0x1cd402783250162 0x24c01d83cb001e 0x1b40ab804501ca 0xc9405885ff008e) (w 0xec1e582f7009e 0x1cd402280e50126 0x55c3d48701001e 0x3c0ad400180da))) (q (q (w 0x1b40ab87a90e02 0x12340a88384808f 0x26ec16f8347012e 0x4023814f004e) (w 0x3a40ab87010f52 0x1cd41e582f701ca 0x13c192809300da 0x3c2ff80450076)) (q (w 0x6058800d0b1e 0xf2a013c37301c9 0x5a01dc81506ce 0x106a007c00f0002) (w 0x145a022c7e3088a 0x13e29380479102 0x14ea035c06b0499 0x2f043ad406d86b2)))) (q (q (q (w 0x2be51c8840812f 0x1d82058c36b1815 0x1814169812f06e2 0x15b404885651836) (w 0x12ec4f086c081bb 0x15b404880b101ba 0x30642b28c1b15ae 0x269c11d88408163)) (q (w 0x1df206ec85f1622 0x2e43744151986a 0x56e1ed873682af 0x1d2c3bc82f70fb1) (w 0xafc1e3843e82c7 0x5c62c3858b0aa2 0x6c6588823b134d 0x6e6372826d0ce9))) (q (q (w 0x6f62c4820f0b09 0x6d20e0c1b31151 0xf4c44f41b590a2 0x63c01341cb83be) (w 0x2dfa013c3cb102a 0x1cd20edcb55101a 0x2bd400782a10396 0xddc40c41cb902a)) (q (w 0x1de42ae877483c3 0x1d1c07486e083c7 0x1dc40ca868683d7 0x70a0cac1970d7a) (w 0x69c08d419784e6 0x45c5ba41c38062 0x2e5428d852b108a 0xc7c5528bb7151e)))))))) (q (q (q (q (q (w 0x269c2a784950926 0x3c51c8841127a 0x342db88150362 0x14ac2778b90822f) (w 0x3c51c8841151e 0x45e08b800d0362 0xc3c157862d06c9 0x28e442081170636)) (q (w 0x2c440d88815001e 0x2fc4144117801a 0x2fc42d540c18182 0xe82101c5bf1472) (w 0x80c4208a4713a6 0x257446881ea8407 0x11e4531847b08f2 0x54e1df8152842f))) (q (q (w 0x120a116c4890a01 0x34305423b86d6 0xdf400c80d284bb 0xaae396809084bf) (w 0x1d82157c3711361 0x1d2215cc7630ab6 0x46a0b0c77702c2 0x1b02160c121059a)) (q (w 0x2af435942cd8aca 0x4a654d87590252 0x5fa17cc5b71279 0xb3435b430f8796) (w 0xc661418b40859b 0xc6e44c88e1051d 0x29b218fc36902fd 0xecc62543398aca)))) (q (q (q (w 0x1ba42478690868f 0x11f420287f8869f 0x304c0a984e286af 0x54e1a083830702) (w 0x3a1adc1990f7d 0x165a14ec00d053a 0xda433f86890496 0xe0e1ba867906de)) (q (w 0xe1e1d0842718dd 0x215c17c82cb171d 0x2d7c2f043899622 0xe6e26e87428723) (w 0xe221d4c48908f5 0x81455c43898362 0xf621d7c039137e 0x1b9c3be43bf8426))) (q (q (w 0x3c40bd43c38032 0x2ac30543c780f2 0x1ddc055891c8797 0xf662d8867287a7) (w 0xf2a1edc01907a5 0x122444843cb8032 0xdd41e9809087bf 0xf4e1b4801906de)) (q (w 0x1b921f4c46b0235 0x1eda1f6c68b00ce 0xfc63ce87cf0dce 0x17d41fe83f91301) (w 0x28e415681150b6e 0x3d41b782eb000e 0x11d41d041158622 0x29d408f8a590bc2))))) (q (q (q (q (w 0xc4407a81f70c36 0x79c0f8802506ea 0x7e08a801f005a 0x961b78117063d) (w 0x16aa016c5230c89 0x186c1d0844d0b72 0x14a41d8802305d2 0x1fdc3dd41158c8a)) (q (w 0x186c51341f78dca 0xb41d886450a52 0x280c34181f6855b 0x7c24182eb05da) (w 0x260425784210b4a 0xb541e98a2707ca 0x24408a82ad00fa 0x16b41b4801906ea))) (q (q (w 0xddc0f8802d0a52 0x4562d684f10c8a 0x2764220807d083d 0x7c24c839f07de) (w 0x191429483b1000a 0x17720fbc02d022a 0xf4c322851b0032 0xab61b483750122)) (q (w 0x1eec35386830c71 0x7c1e983690032 0xddc24142d5805a 0x168417542e986d2) (w 0x7c444985e10046 0x108461781f70b5a 0xdd404883d3055a 0x1b920f8c01f05d2)))) (q (w 0xb5417f8421142a 0x7c43dd86a70f5e 0x641ba801f1112 0x4541b7850106d2) (w 0xdd4155401f805a 0x16b400f84f0805b 0x3f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11946385495),(1,14942159955973048975366),(4,98967590600839),(6,1982587),(7,1458299),(8,9187564034978701901902),(11,1491030),(12,1572993),(13,72846340893923491622494343),(15,1121523314701295751),(16,36876406899304394916298784),(18,16711606382),(19,981890280138219553),(22,100613502148673),(28,1121528813870399654),(29,14630740032),(31,12953460790),(32,136905372663886),(33,123314123386405015691821122),(34,1067469673812541582),(35,8892375605649107108009),(38,114363102224523),(39,1085494517749563561),(41,986400482003247251),(43,134703866249397),(47,716134467521413152),(49,16241868914),(52,1121529914052722857),(53,4058639506428005761041),(54,16309035189),(55,950361788171845811),(58,977386678765977632),(61,8523382166934332252302),(69,932341339932188702),(70,62871780463815627778539664),(71,481917598943272974),(72,1425454),(73,97864790245463),(75,864793393237540897),(76,36391815299013045614430805538592899207),(77,7711585796857854591121),(78,4538191806897808728081),(82,70376932106287),(85,105565599522880),(87,12013895848),(88,8043708252775808360479),(89,134155653832872),(90,1085495067438227601),(92,7084369466306188484638),(93,98416425255046),(96,136905506381971),(98,63475173277808086433841299),(101,842272646859301011),(102,70124486732194071539032199),(105,4722659249833927507985),(108,4501415426636164587551),(110,1121529913046106280),(112,70376932384875),(114,119857371635742),(117,864757654882017344),(121,824242854582894622),(123,1035927976296177703),(124,86871620378763),(125,100066162573463),(127,436896998114123801),(134,5903665253401217884300),(135,8855256858896579870752),(136,8188182593),(139,16711630971),(148,8043618172539943247899),(155,4464548962835825614879),(157,716158662347989131),(162,1085481323139833991),(165,837756402579759239),(166,981886983952621703),(168,1116998271308333089),(169,174241189181089337212774003788819126788122),(170,6715331001493094449206),(171,9150449851754554531870),(173,9150449853955188408377),(176,74960485185556821339144224),(177,9150666030035837517881),(184,8892375595203612434608),(186,66196658576711426468036742),(191,12885901422),(192,86871888756769),(193,864793391291899993),(197,508942495779127313),(200,544971293066715168),(201,1094495119666118810),(202,105563586428961),(203,1121528812326477993),(205,105563317993505),(206,132504976629838),(212,2089335797133173826439968242941962),(216,16712097965),(218,74960485203600910018412576),(219,7449927776),(220,8855148803290908991518),(221,70376932302927),(222,132506990543017),(223,166077735810094322447788948107276836995106),(224,31905204307911225325734336770589458568),(225,65287861012938631364616327),(226,98416089710726),(227,124804368777350),(228,14905419600110310195234),(229,1035947769317416999),(230,869298093518168209),(231,99515601338502),(235,7084369463005371957271),(237,614090803078059888729798336544),(240,105565398368289),(241,1080990367291924544),(244,14630740064),(245,8486322015906839584791),(246,1040455772025577647),(247,1040455772629491847),(249,72846304000435343800713398),(250,1035927981531660455),(252,1085481322133446801),(255,102265051373596),(256,4722659249284775665693),(257,8966095013105590698152),(260,8523413684433464967302),(267,69520835506141545387188306),(268,2170465435547780508135207559380998),(271,119309226336310),(272,133605361361074),(273,360331405596942367),(274,213862125977699),(275,1116998272919207993),(278,102262702350425),(279,4722803382067185049629),(280,1427411047019658689603035964989734754109947938),(281,105561304424495),(284,61661120465599488792330378),(285,96217871876129),(288,33550089841283958229434394),(291,574474002033364376239985836209),(293,102264246067216),(296,4243043903368260198426),(297,1085497266528444559),(298,1044962122311000233),(302,16241393774),(303,292766964282294289),(306,304567404733485990960005644319),(307,123616834470152191827386402),(308,391858252256043039),(309,1044962122311278798),(312,355825057190502431),(315,119861331779735),(325,8855419042361449373723),(326,1080969475564880016),(327,4280162589091381600311),(332,11289920815357093109778),(334,12550840443),(335,119861331747017),(338,1094477525801844870),(339,837769598330101906),(340,1089973376620331187),(343,126455582154810),(344,1121528809910419486),(348,131953878491194),(349,1116992773347090489),(350,2596448045215144054438988616368194),(351,132505379938449),(352,7969808679346279465096),(353,8892375597402702815367),(355,116560246309013),(358,113260167553052),(359,14295728309),(360,12483256387),(361,302090920856209824533436432410),(363,4169432588351288246319),(370,409872651033993247),(372,12282167329),(376,123617129618052973334986786),(380,136905506881705),(383,38689684948263547164680217),(387,9187573055923462529205),(388,544997684298842168),(389,16712081601),(391,119859653230656),(394,1121528813870317737),(396,1085494517749522601),(397,4243161012352003268634),(409,1085495067773632657),(410,136903694672053),(412,810742502201876559),(419,74961001739456571784151090),(420,67078330368065),(422,65893172495472089247703110),(423,9150296712869919252510),(424,35738154827808),(427,274852008419498889360626147350),(429,1116958682647896093),(447,1040450824424702118),(449,12282101776),(451,9187564032779678744752),(452,16712098008),(453,7121262966551994310710),(454,4501298320399858393117),(456,75264635376617605148655798),(458,548886),(460,14794739153262386675778),(461,6715326464353798389810),(466,120410617634973),(468,544988887064920086),(471,75264524664630714949877934),(473,9150512907648506642489),(474,1094498968963555515),(475,1085497266461343889),(478,103908211294240),(479,128102769434758),(481,74960484802728311279583264),(483,5903674260600472608903),(485,105565599416384),(486,1121528813870252208),(489,1499200),(491,455612715245090992391564951686),(492,9039449593801912098903),(493,105565599039535),(495,544988887064903712),(500,64383085141138172070232200),(502,8855148803294063091727),(504,9150620958849822752800),(506,65894168840374084862853258),(507,460557220482111602338044436512),(515,481935193277063238),(516,495439944778072078),(518,9039881982802352586920),(524,1103515514066919603),(531,132505379938511),(534,7084261323835139424286),(537,977397131509285006),(542,1085494517279621265),(549,12470512453668838203410),(561,4722803379867624931353),(563,1121523315976298665),(568,9187564043223495475352),(572,48384350765126),(573,48384350765078),(574,48384350666774),(575,47834259308566),(577,105563720712225),(589,16644776088),(590,16309199036),(593,113808983597127),(595,549489738181656602),(596,576514084523606048),(597,549489187821797402),(602,1022437525493801114),(609,247616118703174372530829410332),(610,4722659249833927499793),(611,517963990832963654),(612,67077793390671),(613,100066162573335),(615,436899197137412125),(616,704545),(617,3800421135787424604191),(618,463919145969926223),(619,576527827814703135),(620,16711647413),(621,12483256435),(623,1121528812326559913),(624,120408536989843),(625,576514084792107040),(626,508960090112655377),(627,70376462598235),(629,544983388365709337),(630,120410818969754),(631,1884387),(632,1982691),(633,136355885244595),(640,1523798),(641,4243233079294842822703),(642,3800470679781707800623),(643,6752269527285920596103),(645,4722911471757045719072),(656,297137347494756763937762803746),(662,1085494517682487497),(663,1089941486756053039),(668,111611974221965),(670,74962256293718157952106630),(672,36876517660846277668519979),(678,7489927593560938135594),(682,116011832107030),(698,16644776141),(699,136355079987412),(702,896276804355612686),(705,553969145600098318),(712,1819521877275213875),(716,75264635322574957832405161),(717,304557128347483404903075020831),(726,1040455772629557383),(730,851247403742150682),(733,126457729998987),(738,16241926258),(747,100065758928919),(749,65289410679054060817121415),(769,134156257697949),(772,837769589873303595),(773,8590934126),(780,14351864145614343323654),(781,113813212414094),(782,2312442300355490579888528234397714),(784,15089887040847405711394),(787,3318037),(788,14499591230488700059682),(790,133605360902291),(791,508932599234945041),(792,120410416038027),(793,1121531013564604623),(795,134156257730733),(797,3186995),(799,1121528813870096557),(800,14315123807345938333762),(802,1044962121035997319),(804,14942313105852063088706),(805,131951999590430),(806,3318099),(807,711649014735487006),(810,9150670554528199868616),(811,5608458770086332391440),(813,1080944184179867760),(817,1116972981198831736),(818,133055537741934),(821,80273610948714),(822,15906513073),(823,414381198463688735),(824,8043645170493644341270),(833,131951596798041),(846,52593586324489135056011295),(847,119856968982552),(855,8855364996965891448886),(860,1116994973847265323),(866,72845455022299458979495961),(868,936862535503962257),(869,396364600662482975),(870,136349106577424),(888,819735405792378934),(892,864771402066083904),(893,927840490828922958),(897,981883686357368922),(899,80273610948704),(908,3948067152569081397327),(912,1121530463137489065),(916,508960090113040416),(917,936862535436583047),(918,67077793128495),(920,116009685147786),(922,119858982248502),(939,102262702284858),(966,15436726383),(1009,113813011112078),(1010,113261912383542),(1011,4722659247634904252433),(1014,932357836364963985),(1016,837722313356206107),(1019,4722803380417380745247),(1020,436897547735801887),(1021,70376126898235),(1022,4464575972337149952047),(1023,119861063278730),(1024,119311240405195),(1025,977397681265098894),(1026,116562259992721),(1027,436899197540114461),(1029,132504909906065),(1031,8855419025868775497821),(1032,8855301932278463569979),(1034,14631256187),(1035,16108011631),(1036,105563720646689),(1037,14564335804),(1038,716156463526002742),(1039,1085482420772519966),(1040,122105197422654854925770786),(1041,133605831172309),(1042,13282155690358707970088),(1043,869282699550081164),(1044,136905506832562),(1046,8043712772873949134986),(1053,1116994972370821209),(1054,120410416455834),(1055,1085481323139809415),(1056,98968060395688),(1057,517963990832963606),(1059,100065759912075),(1060,109407246106646),(1061,16308936861),(1063,136351656386614),(1064,1116998272918749241),(1065,544999333096251417),(1066,7600923336362504347663),(1067,136905506881720),(1069,837768498281513018),(1070,1121528813870252237),(1071,136905506963634),(1072,136905507012824),(1074,136350046101534),(1075,16644964481),(1076,132505111470256),(1078,1450157),(1079,1085494517078286505),(1080,136351656714294),(1082,131951999442974),(1083,113260301770782),(1084,927847088032440384),(1085,136349643120727),(1087,136354877939814),(1088,132505111175335),(1089,9150670557827942441133),(1092,16107552879),(1093,819754099772031030),(1094,7449870383),(1095,11677851744),(1096,544988887132012576),(1097,1040445877024571527),(1100,517946946456313882),(1101,1116998273120780461),(1102,7084382987553988771984),(1104,927841586246377526),(1106,1044962120431968425),(1107,810742502202261534),(1109,1116998267818156087),(1110,936862532081139847),(1111,4501523500931586908202),(1112,292764214899187734),(1113,770182610516664346),(1115,98410049232918),(1118,797207507151290400),(1121,133605831155925),(1123,864790096045736000),(1125,100067302621214),(1126,4058747597217444741134),(1127,136905507045564),(1129,1035948324778795213),(1132,4722659249284775673885),(1133,8375371309099063795754),(1134,517946396499173414),(1139,1117027414004408500),(1141,252231819058208793),(1142,517946396499173398),(1143,3894678253593903689401101198688392),(1144,4243142982560129671199),(1145,1040445877024596103),(1146,1933493),(1148,134706416476306),(1149,1085462078800461854),(1150,16644243545),(1151,16376537293),(1155,932356186829086859),(1156,132506722107441),(1158,16711852220),(1159,13825335343),(1161,114363102093451),(1163,586846450401634976841080094856),(1164,936862535503896711),(1166,70376932335663),(1167,7600878300365559554063),(1170,851282596369686674),(1172,70375925309487),(1174,463901001544753174),(1175,119310837670022),(1176,4464575989931483717654),(1180,131953610055734),(1184,119861331779730),(1186,1085497268072095913),(1187,127007620407462),(1188,1999021),(1190,14631231611),(1191,544971293066723360),(1194,1085497268139204777),(1196,132505110650929),(1197,72845455022300008735309849),(1198,396364601467789343),(1199,3800466176182080233497),(1201,1085494518957547689),(1202,436896997308817433),(1204,64382089016960390979043464),(1205,7637771781922016583734),(1206,67078330368097),(1207,1085494518957400233),(1208,869296444452053046),(1209,133605831123154),(1210,1121529913046163637),(1212,1085497266528559277),(1216,114363102478471),(1217,8523382166934332694682),(1218,508942495779250208),(1220,711652310518341665),(1221,4722659247634904244241),(1222,70376127029307),(1225,4501523517975896342554),(1226,289712427268365160154757873716),(1227,1085481323207401670),(1229,1121523315976364201),(1231,70126220951324129169359015),(1232,1121530463808970968),(1234,6936754982421794029713),(1235,16712098028),(1236,36876296263881447094837295),(1240,126456320352314),(1242,9150404801458388541468),(1243,136355684163789),(1244,806210858115325990),(1245,391843957598208031),(1247,1121528814205984944),(1248,16309387477),(1249,132505111339181),(1252,4501442453732627988506),(1253,130305752514731),(1254,72846488431799445993488416),(1255,136905506963666),(1257,133605831123122),(1258,102261024219179),(1259,70376932335695),(1260,981899081869263046),(1261,16376529100),(1262,133055605539018),(1263,16174776493),(1264,16174653597),(1270,72846303964404896910131344),(1272,515045623493308057539496787994),(1276,8080619762471717273746),(1277,6936791011218813034636),(1280,463918595744325646),(1282,4243016880121228550169),(1283,16376094877),(1287,10671095866),(1291,131955691249868),(1292,833236304170188832),(1295,833263246433067040),(1298,1116991675178483832),(1299,136905305456840),(1301,14697521227),(1302,136355684122836),(1303,127558852821031),(1304,891355518376336011034943488072),(1307,132506990543021),(1308,1482931),(1310,1121523315305160857),(1311,932356186828923019),(1312,1085494518957547718),(1313,1121523315976560841),(1314,132506990485680),(1315,124806650757288),(1317,98967590600871),(1318,1044962120432017577),(1319,1085494517682217105),(1321,120410080764061),(1322,127008761258150),(1323,15839223963),(1328,7674777890850203615367),(1333,1085484072322023559),(1334,98967590600810),(1336,8486430115490425069607),(1338,136903761952921),(1339,98967590600800),(1342,136904768413877),(1343,15839223981),(1344,16711639221),(1348,65288746528717261354746001),(1350,13758857389),(1351,136905507012792),(1353,16174915772),(1354,132505379864764),(1355,15435948079),(1359,1121529911972421813),(1360,53199119357155448965939336),(1362,1121529914053001416),(1363,9187573055922657452232),(1364,1080983764786307162),(1365,133055605498061),(1368,1121528264047395029),(1369,932356186828841099),(1370,9187564034978970435768),(1371,4243237584543737667631),(1372,75264524642109965081100456),(1375,1035926881885814886),(1376,120410617569427),(1377,9150620988537844391975),(1378,1085495067438088337),(1379,4058639521273291726862),(1380,544999333096521784),(1381,391843957598109727),(1382,4464621008332886630425),(1384,16107036768),(1387,16107815023),(1390,1121528812259319953),(1393,1085487920612253835),(1394,1121530463808970936),(1398,1094498968896159890),(1401,136903694655641),(1402,16242131067),(1403,4243161012903638130719),(1404,132505111232685),(1405,8892123369431062618246),(1407,4464503914743112024095),(1408,1085466478256726161),(1409,105560565874735),(1410,896279553872953431),(1412,136904835883177),(1415,131955220668463),(1416,16712097980),(1417,9150404794861318774800),(1418,614073270923579871696223854624),(1419,8892285521011907362985),(1423,123314123386407213708361757),(1425,2474738731405440922702194254536730),(1426,70376865177688),(1428,1121528813870317752),(1429,981884780364947479),(1431,4095429416182511689750),(1433,55010367975995977589260319),(1435,134702188298408),(1436,1121515068162900152),(1437,779210707002671249),(1438,55617266144289887205113992),(1439,815239504021635225),(1440,1085494517749383337),(1441,1085481323140030609),(1442,1085494515601842257),(1445,569500175105554534359414202398),(1452,74960116241692341310070841),(1453,1121530463137374361),(1454,1080962878159519856),(1458,105563720744993),(1459,864793391291850816),(1460,837749804301860987),(1461,837768498281513083),(1464,16174817453),(1465,106110926061674),(1466,113262180917326),(1468,102264782938136),(1469,136351925100664),(1470,102265185591326),(1471,136354072584312),(1472,1094494568299462824),(1473,102266796204086),(1474,1080966172666880043),(1477,869295894763380881),(1479,1121529909959033000),(1480,9187573047673971089560),(1482,131953878589552),(1483,126456320450662),(1491,8486484144393913065499),(1492,4464630033127280664598),(1494,126454307086364),(1495,126458467835994),(1496,1080966173405634672),(1497,136355548889177),(1498,136351924822074),(1499,12483256416),(1500,981871590654828571),(1502,4169428084752130891790),(1506,55616380669045303061651592),(1510,981890284366291008),(1511,927847086958428193),(1512,8486367051903113371681),(1513,58034269170230913495998497),(1514,1080983769819603056),(1515,126456723005504),(1517,65288783368158364753363089),(1518,4501298320399321505818),(1523,134156257763485),(1524,126454441304094),(1527,113262583472192),(1529,1098983874678390940),(1533,56220880265119100404219918),(1534,133605361361102),(1536,8375758671996754477194),(1537,8043712773423704948874),(1538,534854175943384603354314457224),(1539,105563317682209),(1540,594267438409104602340908195866),(1544,79171951271969),(1546,105563720335393),(1548,13825335392),(1549,119860592762970),(1550,981890282486972449),(1551,1035941176878686272),(1552,414381199000559647),(1554,1116991675178483841),(1556,136354072633434),(1557,9187577551823958278313),(1558,8892168412026620747834),(1560,8855473083357954695207),(1563,819741997962543137),(1564,136347495817295),(1565,136353267253359),(1567,102266997989522),(1569,116004383023126),(1572,463918595878543382),(1574,8486322015906839330866),(1575,69520097636378598817185848),(1576,65892213102620431249391647),(1578,1581102),(1579,1302574),(1580,5903665253400882323595),(1581,1531950),(1586,1121528813870252205),(1587,1499182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9208ac0231159 0xdd4048801f152e 0x961b481e0803f 0x26a0f0c3051679) (w 0x8d40508805019e 0x125a04dcaa100ba 0x2a2401780cf075a 0x26c00481e70a0e)) (q (w 0xc41bb8b6503c2 0xda40be802500fa 0x1ee2012c0f5003e 0x34a047c75b011e) (w 0x34e3058583064e 0x13ec17e82190a91 0x11e42e685d101c6 0x130c22e846508f6))) (q (q (w 0x1d7c3b084a90852 0x34c3ae87670ea6 0xda400c849f0706 0x2441dc85010902) (w 0x2fec37140d386ea 0x78454b80d283c3 0x153c0478075053e 0x1f41ee828d0b0a)) (q (w 0x9644c0809100ca 0x8541e783750e56 0xf4c2bb84970c8a 0x7c1b4801306de) (w 0xc340f381fb004a 0x11cc06a814f0027 0x74c18685070242 0x1d61bb80f5000e)))) (q (q (q (w 0x3014004823502d1 0x1c2ba83fb0582 0x1f4044828c811f 0x53404783ee81a7) (w 0x1403a837701ea 0x482047c01f06de 0x3d41b48019143e 0x16120a6c3d3004a)) (q (w 0x20fc0448289046e 0x200a0f0c369028a 0x15dc40081e101a6 0xf941d083ad029a) (w 0x7c03a8369011e 0x265c0698a60811f 0xda424b83cf075a 0xdd414641e1803e))) (q (q (w 0x29ac1b480d30136 0x7841608c050012 0x1d407a8007011e 0x11cc50c81188013) (w 0xda400c8009029a 0x9641e9802501ea 0x1d623783e88013 0x1b12047c3e51299)) (q (w 0x14044c5824b0872 0xddc5be81870606 0x2dec5bc83750122 0xda400c836f0156) (w 0x109c51b409b803e 0x53600685531382 0x61e4e084270379 0xb0c009814f0381))))) (q (q (q (q (w 0x3d400383690742 0x208c142820f0066 0xddc107864509de 0x25ca009c1870aa2) (w 0x13bc0c983a1095a 0x26042c58b410a66 0x8520a7c1870aa2 0x61c009814f0afe)) (q (w 0xb8c0a68b6b0066 0x26c14d82a105ce 0x4e4a6800d001e 0xbc2d28411095d) (w 0xf4429b83b10b5a 0xce10981e7003e 0x48406a815f0bf5 0x27041d083d50bb6))) (q (q (w 0xcc4c0808f0ab2 0x2534009800701ea 0xa845b582110426 0xce006800f0536) (w 0x2df40198acd16f1 0x2dec1b480ab06ee 0xa840098b95003e 0x20ea019c00d001e)) (q (w 0x3400782a1003e 0x2ac5bc83030612 0x7c5bd851d06d2 0x3400782a1172a) (w 0xc34066408f8026 0xcc3228b97011e 0x2dac0f383750122 0x34007829b0542)))) (q (q (q (w 0xa340d580088067 0x3d404c83750296 0x82c1b480d303ce 0xddc5cb808f041a) (w 0x2dac019820f0c8a 0xa8414d894d0026 0x2522004c00d001e 0x3c00485ad0b42)) (q (w 0xf644a44033801a 0x2dec5cb8bb70a02 0x240098b95003e 0xcc006800f0542) (w 0x4e13082d68013 0x3a012c02505d1 0x241b78b690546 0x13cc5f94009801a))) (q (q (w 0x12cc09e800f0536 0xdbc08b8369095e 0x2534006800907d6 0x643078b728013) (w 0x16c02680548067 0x13603b891307ce 0x156099807302f5 0x16e344826d0eed)) (q (w 0x1de5258a470071 0x152047c99f0a21 0xdc40314055834a 0x64006852e80c7) (w 0x277a04cc7330b8a 0x18c04c409b86a6 0x11f425184a880c7 0x33610788a48133)))))) (q (q (q (q (q (w 0x34e1b483750e3d 0x1ad206acb0302fd 0x158406940f58256 0x52e5bc860a8257) (w 0x18a0a6c55b1319 0x9e4562414f8712 0x1a4c2b386a482bf 0x12e4320418786f2)) (q (w 0x2c4403141a5896e 0x185c1b9814a837b 0x52e3508989030e 0x184c355830b0d4d) (w 0x1a7436e41878c1e 0x3de048861301ee 0x3dc3a58c3105c1 0x184c3a140f78122))) (q (q (w 0x61c35041e18e96 0x79e17689ba830f 0x27520f8c8430f65 0x1ae41858b850c26) (w 0x2fc27041f78122 0x20540078a39054e 0xce3098032841f 0x6210ac36d0dc5)) (q (w 0x641b3823f03ee 0x61e0c3801883ef 0x1ee211bc51b0a05 0xdb443240338066) (w 0x9f414180ae851b 0x2c44433427d8032 0xd9c2fc82c90552 0x9f600c836904fa)))) (q (q (q (w 0xaae2a788db0b4d 0xa9c2db88cf0186 0x17fc43384d90552 0x641b383690c02) (w 0x153c46d42ad8066 0x17fc15585f68583 0xda415380c30c02 0x24b443f42ab8032)) (q (w 0x5c59b80e912c6 0x16f41d08a450aa6 0x9f414882ab0b42 0xc2c43288710066) (w 0xd9c1b681f7055a 0x2a4c51c801906d2 0x21fa13ec1f7055a 0x28e41544237846e))) (q (q (w 0x641b4836704fa 0xaae093832e84fb 0x1d9a156c9bb002d 0xca2161c75b0c1e) (w 0xa4413e833b03ee 0xd2c18582c30bfe 0x291a164c27d0032 0x16dc4e784ef0b32)) (q (w 0xd7449282a90186 0x641b488670696 0x9f613e82c9058a 0x2332154c8af00c5) (w 0x16bc03142c98c02 0xb5e484824885ab 0x30941d08359059d 0x6418585530aa2))))) (q (q (q (q (w 0x23d411a8c24859f 0x6418585fb0b12 0x162c278824685c7 0x309429283ab00da) (w 0xc641718553059e 0xb8e00c830b06d2 0xb8c173c8cd10fd 0xc2c43881f70c02)) (q (w 0xba60ce801906d2 0xb9a175c8f51849 0xda443881f70c02 0x2194366806705cf) (w 0xbaa181c0190616 0xbae00c830b128a 0xb0c14b8a2f05c1 0x15fc00b836701d2))) (q (q (w 0x18c2788b7105d6 0xba4181836910e2 0xc2c43286cd00ce 0xd7c62843038032) (w 0xb0c11085f90676 0x109c18183670b7a 0x9f40fb85ff05d2 0xc2c43286cd00ce)) (q (w 0xbaa181c19d0032 0xb8c43f42eb859e 0xcc0368063156e 0xd9c161854f0872) (w 0xc2c0ce8287076e 0x245a161c3030032 0xba403280a7035e 0x154c1618c250426)))) (q (q (q (w 0xa1c05a83b70872 0x67400c830b0606 0xd741ac8c24816b 0xdb405a419d8032) (w 0x91c2c540b58032 0x25544a282368427 0x64185836910e2 0xafc03586cc846f)) (q (w 0xda443881df0c02 0x18c4e9806b8032 0x13bc43f8589046e 0xc2c13e81f7128a) (w 0x641418033016a 0x274c0358b16846f 0xc2c05a827d03ee 0x8dc2a880190506))) (q (q (w 0xa32035c4f909de 0x152a123c01900e2 0x932146c6010bfe 0xe84161c94703b2) (w 0xa341f08c290442 0x9f40fb8601048e 0x15442a78033016a 0x1ac43f8b41046e)) (q (w 0x1ae00c82830616 0x143c21086010af9 0xb2443f85271682 0xa0c03584f1048e) (w 0xc2c43880b503ee 0x17ea035c01906d2 0x64185819d059e 0x8de30082c2833b))))))) (q (q (q (q (q (q (w 0x5c11b8a0110fd 0x7dc210819d06d2 0x1ac00c830b016a 0x6418582e6833b) (w 0x180429282d6846f 0x67611b819d03ee 0x1ac00c8b7105d5 0xc2c1238237033a)) (q (w 0x1d6a035c0b50032 0x1af205ac7630c26 0xb520cec6c30c26 0x8de22184e90b2a) (w 0x91e5ae861314ed 0xfb2141c35909b1 0x192c03386870c26 0x9ec140824680cf))) (q (q (w 0x2a3412342818032 0x144452a852b0742 0x19c07b824d03b2 0xda4300890d035e) (w 0xdb414181f7047e 0x67207bc06b0032 0x36c07b819d8556 0xdb432581f70bfe)) (q (w 0x2d4031829709e2 0x3de035801906ce 0x3dc0c381ad0339 0xdb432581f70bfe) (w 0xd9c05a8063052e 0x92207bc06b0032 0x180412c828100ce 0x641b6828303ee)))) (q (q (q (w 0x28140c3406780d6 0x19c1c782ed063a 0xd9c05a806301ee 0x1ac00c836d0c96) (w 0x217c16088ce80cf 0x7dc30085ff00ce 0x782019c03304fa 0x19e00c836900d6)) (q (w 0xdb436740338066 0x16dc6158b8e81ef 0x17fc05a82a910be 0xcec035827d03ee) (w 0xcc1a5835906ba 0x1ac43380670032 0x19e097831a8067 0x3152035c82900c5))) (q (q (w 0x182c00cc0190066 0x3c152800c8067 0x275a05ac00b000e 0x6e421641878032) (w 0x2920cec1570da6 0x52c0eb40a58032 0x6426b414b81be 0x6e62b68c66835f)) (q (w 0x18a0a6c0190299 0x16fc03141d78536 0x7de2d4806283c3 0x171a123c5ab00c5) (w 0xa94031427d8b1e 0xa0e2c784f08503 0x12a2146c0190709 0x64271429b8032))))) (q (q (q (q (w 0xaa62db8062854b 0x1742155c5bd00c5 0x642e942c18032 0xb2600c85cc8587) (w 0x18a167c0190b9d 0x163c22b42d5889a 0xb8e2c7845885af 0x18a173c45100c5)) (q (w 0x642bd42e98b46 0xc0e00c857885d7 0x18a150c2a100c5 0x641c042a38546) (w 0xc262c788f8860b 0x18a186c58f11cd 0x643fb4311934e 0xc7e4e080628637))) (q (q (w 0x28c2193c58f1459 0x6427343298032 0xd662c789dc8697 0x26da1c0caa700c5) (w 0x230c03143838b1e 0xe261da8062870b 0x18a1dac62d00c5 0x64c03143cf92ea)) (q (w 0xaf600c82bc8327 0x18a1e8c0190ff5 0x644c643d390be 0xf66547806287ab) (w 0x24a21f0ca9f00c5 0x215c03143e78032 0xfb6576806287d3 0x8ba1fdc58f1555)))) (q (q (q (w 0x64592422f8032 0x101600c87e68807 0x262a205c0190989 0x6417f440f8032) (w 0x10465c8806285ff 0x8c220acbfd00c5 0x2e0403142318032 0x10ae4e780628853)) (q (w 0x18a216c86100c5 0x64100443f954a 0x1a603480628403 0x2c52222c01911b1) (w 0x6423144498032 0x6ee00c81ba889b 0x142a20cc41900c5 0xc1c03144518032))) (q (q (w 0x114e2c78af4860f 0x18a006c58f0019 0x6c403142218442 0x30606080628363) (w 0x18a22bcb8f00c5 0x212c031406d80da 0x37606e806288b3 0x18a22fc0191239)) (q (w 0x163c33242f985f2 0x80c03144618032 0x54e00c81528407 0x22f20b0c01902c1) (w 0x127403144638032 0xfc600c83f088e7 0x18a070c01901c1 0x6404c40638722)))))) (q (q (q (q (q (w 0x163c00c825c8133 0x976589867e8033 0xca1c8c8110ec5 0xcec182447795ae) (w 0x12162b2876088f3 0x5343a5448b8eaa 0x154402b414d8e6e 0x1eca02bc5fb0bf2)) (q (w 0xca246c7a70912 0x159c048448f921e 0x126625d8450892b 0xc0a24ecaa90f59) (w 0xca181c2eb0a42 0x61437144a1902e 0x222401944a38d82 0xd7c4d28970894b))) (q (q (w 0x12f61b387388953 0xd62262c21f0031 0xe3a266c4af08d6 0x63c25e403f807e) (w 0x135e1b98b82897b 0x1d0a26ec1990e85 0x137439c80f7030a 0x28402c881c81ef)) (q (w 0x2e0c24744dd82f6 0x44c0648aa112d6 0xc4c25489710716 0xd7c1b5803f0e36) (w 0x1b3c61b84bd0e72 0x1bc201fc74302fa 0x1cc03c8155021a 0x135c0194095812a)))) (q (q (q (w 0x1cf415f874b0abe 0x462086c0cf100a 0xd8c40e888b0416 0x4340b6813b06c2) (w 0x70a04fc095013e 0x5540ac815d1036 0x27c02c881d02f6 0x82c2064095812a)) (q (w 0x20740e181190bf2 0x1640aa815902ba 0xdb405380a109ba 0x2ef43a3409f812a) (w 0x162c00b85170e96 0x82c1038211125e 0x3245e2888b0236 0x5543788b3b167e))) (q (q (w 0x1cc03c873d103a 0x25404f806500fe 0x2cfc44540958e86 0xc401b81551676) (w 0xde0be803f012a 0xde01b80f70d61 0xdb439c819f0e85 0x1d0a01fc0370d2a)) (q (w 0x1a5401f86cf0312 0x6343a14037806e 0xdb401b867b0d9e 0x1ce40d08742807f) (w 0xde01b867b007e 0x1c6a01fc5610065 0x45c01940959196 0x17e419882a6813f))))) (q (q (q (q (w 0x12ec16640f79472 0x60c448410d9836 0x30ea08dcb7b176e 0x46c0198c1907be) (w 0x109c15f8195002e 0x26c1ae89c30842 0xc7c16c85fb13c2 0x27a08dc1b10aa6)) (q (w 0x1754020413b86e6 0x5563c685870802 0xca0acc1251131 0x18fc11a811702aa) (w 0x154c2fd809b1292 0x67e1bc8b6482bb 0xc9c23681590961 0x277c2a9833b1292))) (q (q (w 0x253a0acc11b02ba 0x1d840198495033e 0x5643b3875102b6 0xcec5b882d9001a) (w 0x5744ef836306a6 0xa3c24541598236 0x9fc1db80331836 0x474091801d007a)) (q (w 0x7541918453002e 0x23b200ec1d105b2 0x5f400e80970296 0x291200ec2d9002e) (w 0xe7413e85530c6e 0x5642a981d5003a 0x154c193401d96e2 0x2a5c0194097873a)))) (q (q (q (w 0x10ec13f8588823b 0x9f41d08603032a 0x48e5b8855303aa 0x52e3be835b0d8d) (w 0xde404883b7091d 0x180c11a819516ca 0x25c09184750bfa 0x5642298553003a)) (q (w 0x123c048401d96e2 0x564229809786f2 0x2d942a9827f076e 0x2dc42a98603032a) (w 0x252200ec01d0b62 0x29fc0ea801d061a 0xc7c15f401d8aa6 0xd8c1ae819512f2))) (q (q (w 0x762a9801d13be 0xca091c87912d9 0x2f34091415d8ad6 0x2d9417b83b706f2) (w 0x154c0a58851032a 0x8d41b1835302b2 0xb644ef801d06ba 0x1acc0cc875a803b)) (q (w 0x4ec5b241238ea2 0x9fc1db89bf0f1a 0x154c00e830b032a 0x9bc55c401d93c2) (w 0x1b4209dc1d1137e 0x1d643ad8757045e 0x564230414b8d66 0x1d7c54b8c5a833f)))))))) (q (q (q (q (q (q (q (w 0x15ac15780908387 0x17d20e1c19f0386 0x244137888302aa 0x1dd20aac5530ad6) (w 0x5545d386bf04a2 0x70c0ac8b7113c2 0x1dba0aac15908c2 0xa0c09d40f581ea)) (q (w 0xc143a8413b8aa6 0xb3c3ca41c382b6 0x2ee444c41d58766 0x67c2b6809106f2) (w 0x29fc4ef833b0386 0x4ec2a9801d16e2 0xb640ac89e102aa 0xde42248090833f))) (q (q (w 0xedc44c8bb901ea 0x25242d8819f03aa 0x8d42c3851b0386 0x4ec4ef8a7f0676) (w 0x5642a982d902aa 0x765b889e1003a 0x46a07ac3790929 0xde45e8401d803a)) (q (w 0x109c434413b8f6e 0x1a8c020849314ea 0x55617b82f50f9e 0x162209dc37d0275) (w 0x1d1a0acc5510862 0x313a0aac15506ea 0x65c55f8a8106f2 0x1d1c00e829b0842)))) (q (q (q (w 0x1edc0aa842b06ea 0x13bc0ac838708d6 0x12043c684950276 0x5563e485650082) (w 0x29f42c083bd0bf9 0x96409d82f50e8e 0x9bc1398abf0b86 0x205c185877502aa)) (q (w 0x4ec14687c9092a 0xc2c3ba815504b2 0x4ee3e48495102e 0x1eac4038be70d7d) (w 0x109c3db855111a6 0x4ec351849314ea 0x9cc1378abf0b86 0x1043ba848102aa))) (q (q (w 0x159440b878d0616 0xf4209dc7c9092a 0x1d1c39b87410ac6 0x56624a817e82ab) (w 0xca0cbc3c906fd 0xddc01b419f892a 0x75658780328387 0x107a108c03f0121)) (q (w 0x8d604482571396 0x1cf2128c4210535 0x43e4278037021e 0x46409080d1092d) (w 0x46632b868681a3 0x2b5c13983390df5 0x9be2b180328243 0x82157c0090065))))) (q (q (q (q (w 0x1c1a166c2f70912 0x57437042cf97a6 0xc3624a86e282bb 0x2f404580090066) (w 0x3cc00f834e8117 0x35c07c847b0c9e 0xc7e05e86d90886 0x53c36c83a90dd1)) (q (w 0x110c06b894105c6 0x107a191c6dd017a 0xfac23f83a30116 0x1b6422180d70646) (w 0xca045c31f01e6 0x36433e40f390ea 0x6dc3db431f8d0a 0x1dbc06c8750836f))) (q (q (w 0xdd408e80908647 0x23f423d43278012 0x11541cf8c028673 0x251c16a83a0869f) (w 0x146408a861b0506 0x8c1a783538046 0x2f41938519038e 0x1440b243278e62)) (q (w 0x8745ee41658092 0x1dbc3d687590d76 0xc8a094c1290956 0x6ac19d831f0816) (w 0x244094816502d6 0xf74024805106ea 0x3e400483690886 0xdbc22a846f0116)))) (q (q (q (w 0x11ca024c0bd064e 0x67c3bb840b0676 0x1a22028c9070122 0x241b48051033e) (w 0x902028cab3120e 0x1ddc3b086c10682 0x12402840f9892a 0x22c193845505c6)) (q (w 0x28fc2594049817a 0x126193804907d6 0x35c1b785550a01 0x6ac62c40498092) (w 0x22e0c7877880a3 0xb52094c4950cd5 0x104220416b8032 0x3ec53a81150802))) (q (q (w 0x40401580230c36 0x2f416b839d0092 0x87421c84a0843b 0x2f40808115001a) (w 0x3ec53a814f0092 0x404011802b0c36 0x1dc210ec049017a 0xba44ed431f8786)) (q (w 0x109c40b8033001e 0xac08a861b05aa 0x12405e81010046 0x244224831e8647) (w 0xc7c1b88234863f 0x13b42fa833b0cda 0xc8c16b83090842 0x12b408a8029002e)))))) (q (q (q (q (q (w 0x404011802b083e 0x206410e8049017a 0x1f541d487b8846b 0xc7e5bd80328613) (w 0x2edc019432386ce 0x11ec2448367064f 0xc241f885630646 0x108400b844301ae)) (q (w 0x12405e8101022a 0xe3a10ec235043a 0x209c1af806110da 0x5f40c082390216) (w 0x1407d8235043a 0xac20f84ad0c36 0x12405e81010046 0x201440b816a80c3))) (q (q (w 0x40408a80610872 0xa41a98049017a 0x12405e81010056 0x3ee0ef8aca80c3) (w 0x11541cf80231805 0x4040158061000a 0x1152011c049017a 0x109c08a40498ffe)) (q (w 0x66c08c829a80c3 0x8a085c4210872 0x23b4507411986ee 0x17c3dd806105aa) (w 0x4643a1802301ae 0x2f407e88470092 0x4643a1877105ea 0x9bc3db40498d42)))) (q (q (q (w 0xce400b405f8f72 0x5ae08c844301ae 0x454085840518ad 0x8c05e801701fa) (w 0x3a085c0490232 0x11ac55a4115916e 0x21c01580610c36 0x46401180bd01fa)) (q (w 0x46408582ed044e 0x1ce407f80168217 0x464221810b0d32 0xd4c41640498092) (w 0xac01180870052 0x2f408c80fd108e 0x53c55882d68053 0x8c043816b0866))) (q (q (w 0xa405e80fd0056 0x1152014c1190092 0xa2024c39f07ca 0x1f52014c02306da) (w 0x12543d686c10932 0x3f640a817f111e 0x18c27789a10949 0x5cc0b2881501fa)) (q (w 0x11b41b6837306f2 0xb8c22a83ef08de 0x12408c801704ee 0x67a024c0bd0046) (w 0xde405d866b001e 0xa4078804907d6 0x12ca014c023017a 0x5a024c02302ee))))) (q (q (q (q (w 0x110c06b83a308fe 0x3c51c82a680c7 0x18a07ec0330177 0x5e420f40ff8232) (w 0xa6011802901fe 0xdcc5b481290065 0x3fe05e802306f2 0x107c398835307dd)) (q (w 0x3fc043802b0c36 0x2a5c07e402b8046 0xac1bc809106e6 0xae08c8023017a) (w 0x65405d84390949 0x5941b6837306f2 0x18c041817d083e 0xac05e845508de))) (q (q (w 0xa608c80290046 0x1072024c3eb0091 0x20c024802900c6 0x8e08c80230056) (w 0xc9a014c88f0065 0xae3dd87b90ab6 0xca024c8511375 0x98c175862f0a7e)) (q (w 0x1dfc074839480c7 0x24424a89a88107 0x1d4c16883970726 0x3f604186d4810f) (w 0x20e04183730da9 0xde404180870f05 0xd041a8408381fa 0x1cec1b7808681fb)))) (q (q (q (w 0x1cec1ba87830106 0xdd424a40838106 0x104458483d8810f 0x12e425b899481ff) (w 0x3a400b410b8106 0x4a6597828c8233 0x3400782a11729 0xdac1c6877882cb)) (q (w 0x4e436181410dca 0x51c3b182971762 0x494120416b8e96 0x4940078c0882e7) (w 0x51c1c88763017e 0xca0bbc0910272 0x6143dd41799762 0x6420c0c6c30dca))) (q (q (w 0xdac3ec87790722 0x1d2c09c81470182 0x5aa060c88906ea 0x2c8c3d0416b86ea) (w 0x2440bb83690e96 0x504372812502d6 0x30430281470ec6 0x50409c81810066)) (q (w 0x1aa060c0bf001e 0x12c20a0c2e70546 0x1f2a0a3c2e70182 0x13a427f81d90a26) (w 0x47c2ce82e1077e 0x9a423d83a30902 0x110c0a3800701d2 0xde437287a1016e))))))) (q (q (q (q (q (q (w 0x1a0c23d4007817a 0x79c00340b78f42 0x1b940748443016e 0x205a003c7a106f2) (w 0x1a05bc08100f6 0xcc22780b70c0a 0x51c3b18bb1052e 0x1e1b883750e96)) (q (w 0x1c061800f0949 0x752003c0c10962 0x1c1b88091016a 0x2b5a05bc14702f2) (w 0x5ea05bc0b7000e 0x1aa03fc1a700fe 0xcac4ae82910886 0xcec240876317aa))) (q (q (w 0xaa40de814f140e 0x308430e40bd901e 0x1ac15a81fd0886 0x8a41488305051a) (w 0x2d7456589bb0ef2 0xfa457982ed063a 0x1a0c3e1870f05f2 0x1ebc05e82a50902)) (q (w 0x42a05ec7a10f76 0xeec16082a5056e 0x63c365831b1376 0x1d2c3e1877902c6) (w 0xf0408540c18fb2 0xb0416182a5056e 0x862061c31b05ba 0x20c001410b8106)))) (q (q (q (w 0x47e04184c28007 0x19220a3c0830731 0x20c30c416b8106 0x5e604182bc82ef) (w 0x2c7a0bdc0830351 0x20c02141818106 0x54e04181528087 0x196a041c0830349)) (q (w 0xc942804185810a 0x66e1b881f8832b 0x244a058c4010161 0xe4412f868b100a) (w 0xdd404883690ef2 0x1ddc03186d2834b 0x108439685610cfe 0x12c1f5841b00f6))) (q (q (w 0x4f41b48b65034a 0x2441b7837705aa 0x18e2dd800906ea 0x12c03184270835) (w 0x1dda031c2d507d6 0x12ba03dc68904be 0x18e1f5863100c6 0x1a1a0d2ca9718cd)) (q (w 0xa6a0d3c77104be 0x6cc0d380d110f6 0x19b45718b6515f6 0x74c19a82cb13b6) (w 0x17d42fc8bf30676 0x2441bb8369000a 0x133428083fb027a 0x8c1ac846d073a))))) (q (q (q (q (w 0xfac031836f095e 0x18c448984210c62 0x21ec23e406386ea 0x69e0e085d701a3) (w 0x10041c084cd0021 0xff41fd83108353 0x1f8c25781a9144e 0xdac1f580850836)) (q (w 0x34626580d08353 0x74444d803d034d 0x23d42fd819d06ca 0x106c3f18045100a) (w 0x285a01ec0170202 0x34201ec03d073e 0x2fcc16581d307ae 0x6cc236846f0bf2))) (q (q (w 0x12bc01e8ae3084e 0x21420d89070746 0x2c080814907d6 0x50c1b58b65000a) (w 0x18c00b81a9027a 0xf62ad86c08017 0x2e1f5800b0965 0xca042c14d0e91)) (q (w 0x136c01940d196fa 0x4f622f86e28203 0x524005830d01a1 0x12920a1c6310286) (w 0xfac20d800b084e 0x12ba0a6c6310096 0x5361f5814d05aa 0x2dec3658489176d)))) (q (q (q (w 0x5240a68b83022e 0x107c1d18063002e 0x50c318804b07d6 0x9a40cf8748829b) (w 0xe8c00584af0886 0xfac00b8143083e 0x53426d80630096 0x242005c6310292)) (q (w 0x164c16e404b952e 0xca031c2f70582 0x150c197414396ce 0x111c1a5814981b2) (w 0xa5c16c87d1002e 0x6764dd8500829b 0x6a63b181a7852e 0x4b425c85931391))) (q (q (w 0x5dc0a385910532 0x188c31286270c76 0x540568469018e 0x6240838105078a) (w 0x214c16182df056e 0x5624880db11d6 0x2b608183790475 0x2b4063c36d0619)) (q (w 0x12540818c070312 0xdac06340ad815a 0x31c0c68688818f 0x2062063c36b092a) (w 0x1254344410386f2 0x1dda081c0c70206 0x206408181a101ea 0x22c37240c7818e)))))) (q (q (q (q (q (w 0x1d440c786d08117 0x40e0748ba881eb 0x4163c4855f0f5d 0x15a083c42112b5) (w 0xa145a0412d86c2 0x5de4108c66828f 0x6263b7812f0ea1 0x1ee2056c0ad0065)) (q (w 0x2cf4153418d8946 0x2f443db41a1987e 0x3d607a875a8367 0xd2a0e0c8150065) (w 0x66c04841d38abe 0x79e13c809083ab 0x20540fcc3b50175 0xda41b68367031a))) (q (q (w 0x7e4013418d801a 0x1b04006837706e6 0x6343bb8c150332 0x25e60a8097004f) (w 0x30040c6c3b107e9 0x141f684ef012e 0xddc1b981a100f2 0x1b040be83c7026a)) (q (w 0x1ddc60880310332 0x3c66038c1501e2 0x16002818d11e5 0x474002890f0031) (w 0x1e41e3813501e2 0x66436083790122 0x9c60387771822 0x282002cc1502fa)))) (q (q (q (w 0x1440678109100a 0x16402a8073012e 0x5f4002866b0266 0x30440cc86c1182a) (w 0x123a002cc070eee 0x14076813100fe 0x66436083790122 0x1ddc60a8c071822)) (q (w 0x13243e84005804e 0x14640282bf0f1e 0x129202ac35f0009 0xc4c1c78275050e) (w 0x9c0be805d14da 0x1660028055039a 0x5f45c589fb14d9 0x1640028055039a))) (q (q (w 0x1640be816c80bb 0x144054407380aa 0x9ec03980cf0226 0x5f402e831314da) (w 0x1402a81cd004e 0x2b4352405180b2 0xca028c02700a2 0x9e0138051018e)) (q (w 0x9c251836d0009 0x14618e83e8804f 0x1d8202aca9718a9 0x1b4536405986ce) (w 0xc641b48749003a 0x5e42b8832880bb 0x6f42fc87d50b62 0x12e40b5835f0cbe))))) (q (q (q (q (w 0xeec23d82a508ba 0x1d841e8831b0d96 0x1f0411786c106ce 0x1d243cf80e9004e) (w 0x1eb41b686e306d2 0x122402887d480e7 0x1e7c27c80730902 0x1d8402a83d080a3)) (q (w 0x1463d6805106ce 0x1441b380670ec1 0xda43a4879f0f5a 0x3152028c36d0dc6) (w 0xcc19782e1048a 0xdb4371879f01d2 0x1d243b08297001a 0xc2c2ac405586d2))) (q (q (w 0x33c11e83ff04fa 0x59c0b485fb0bf2 0x1b040d6835f167e 0x1b8c02a8125024e) (w 0x1561b3876106da 0x222454b842100b9 0x1b8c01380330636 0x176048805506da)) (q (w 0x110c0078ac10175 0xd9c028847b00ba 0xda43a4879f01d2 0x1461b5836d0dc6) (w 0x1204244814f0fa9 0x14602a879f00a2 0x222202ac367022d 0xdac02a80330616)))) (q (q (q (w 0x23ac14b80c280ab 0xdb437180db002a 0xbec01387c10e16 0x1f5424883690e92) (w 0x5602886a500aa 0xf0402ec3f3023d 0x214c16182a508ca 0x1f0424882fb0636)) (q (w 0x5402a87d5004e 0x1a941b487490dc6 0xca00ac36d00a2 0x19e0b5865f104a) (w 0xda43a480db0429 0x452039c0510d4a 0xf0414d407985f6 0x29b40fd82c300ce))) (q (q (w 0xdac04885b11292 0x1cc03c849105f6 0x14435280550faa 0x1f0401383690e92) (w 0x5403684c1097e 0x1f5424882fb1592 0x1d2402886a500aa 0x1f5424882a506d2)) (q (w 0x9c02886a500aa 0x544768058802b 0x1543ea82fb00e6 0xda43a480510d4a) (w 0x5844ac82c2802b 0x10842e48015004e 0x9c01087d10536 0xb6400680150eee))))))))) (q (q (q (q (q (q (q (q (w 0xb84148823680a3 0x43202ac1df0a0a 0x100c061405988b2 0x1b64c2874a80cf) (w 0x1ce17d81150065 0x11ea01dc03b0065 0x9641e6406380c6 0x1fc43d3407f8842)) (q (w 0x3a41ab8346812f 0x18a050c297002e 0x18c0f840a981d2 0x129a056c0e90ce2) (w 0x111c09787c70106 0x6542468489090e 0x2b605681948107 0x1d1a061c52302bd))) (q (q (w 0x158c3ea40c79142 0x158c3a440db8f9e 0x2fa40f580e901db 0xe001882081e3) (w 0x26d4363848900cd 0xbdc100410981d2 0x4363a086bb0f66 0x1b0a089c2b90065)) (q (w 0x123423e403d807a 0xeec22e805c8263 0x3bc09c80c480bb 0x1b2a062c2e70546) (w 0x10941ef40ef8912 0x4d620187c68267 0x53e0b5817706a1 0xa5c0afc2f70339)))) (q (q (q (w 0x30e45f784010fca 0x7040dc84850802 0x5ae24281c082d3 0x21bc0b8847908e5) (w 0x16453681210a4e 0x2fbc3f282d31156 0x159430280b11832 0x15b40b48c670122)) (q (w 0x5ac09784010382 0x2c6074850080b3 0x159402c80050f71 0x5bc60e40058382) (w 0x7040028c1a80b3 0x243c63340058802 0x9020b5c46102d3 0x2ed4263416d8676))) (q (q (w 0x12540f683a30a02 0x105a0bbc2830ec2 0xa6c1ee8421160a 0x12240bcc44705ca) (w 0xdd444784950faa 0x5ac23081770a02 0x1cf41d981a682d7 0x636002875502ef)) (q (w 0x3a43b38bb500c5 0x5ac3a887370a02 0x1f5414b814880c7 0x526223812f0e9e) (w 0x122414b82f70735 0x5e43a14195909e 0x5e60b7819515ee 0x5e439c81030ee1))))) (q (q (q (q (w 0x63403185010292 0x18e230845302d6 0x1d520a4c0870ec1 0x162a0b5c00507a2) (w 0x2a5412c8525128e 0x76419d828d08e6 0x140407482df060a 0x243c633873d0766)) (q (w 0x18c002876b02d6 0x5e62938a4c82d7 0x6364f0845910b5 0x24415785670ec1) (w 0x2ed4128419986ea 0x149c139858b0eb6 0x6641bd814b031a 0x5ac031816f0ece))) (q (q (w 0x3e607c83d08297 0x162447a827f0851 0x5e44ec855113da 0x4bc07c419d86ea) (w 0x3e60a583750122 0x9641d083bd08e5 0x10a45278b4113da 0xeac07c812d13c2)) (q (w 0x18c0b58375033a 0xcec0cf807a81f3 0x10e421382ab0bf2 0xdd404885f101f2) (w 0x354031816b0296 0x52c2f883750122 0x1d2407787b881f3 0xd0408440ef8faa)))) (q (q (q (w 0x19bc2a181b5065a 0x8ba0cec12f0be2 0x1f543dc86c10912 0x10742a882528343) (w 0x12ec08441a793b2 0x1ac2084c19d036a 0x4243a1884f100e 0x42628085f10066)) (q (w 0x3ba0cec2731681 0xe8c0a585010212 0x5bc07c837b034e 0x10a2077c06302d6) (w 0x674077812d13c2 0x5bc1bd81a70756 0x3be031816b01f2 0x42628081090341))) (q (q (w 0x21bc20988b304ad 0x10a419d866d03ca 0x4b44f084730bea 0x10d421382ab0212) (w 0x52c09785f101de 0x5ac07c816f06f6 0x3ac365406380c6 0x1dc2075c1a70746)) (q (w 0x1df4075842107be 0xdec28080630e72 0x18e0b7816b01f2 0x2762075c375033d) (w 0x67c3d640ef8746 0x18c3c4800906ea 0x123428040f9800a 0x3e43a08759015a)))))) (q (q (q (q (q (w 0xe8c09840ad80c6 0x43422c870310de 0x741bd85011656 0x1d043b7875902de) (w 0x18e056806301f2 0x29da056c16f179d 0x3e6527845913c2 0x241ba818f0051)) (q (w 0xa60028063015a 0x293c22c89e1118d 0x2401480d48213 0x18c05683750122) (w 0xf743644029800a 0x25c00c8993111e 0x5bc40c843900b2 0x114c2688005015a))) (q (q (w 0x105a04bc063031e 0x6244c983dd1092 0x1642298447012e 0x206400280ad0872) (w 0xa401b80e902de 0x2d92014c06309a2 0x2b4014818f01f2 0x18c0b78819000a)) (q (w 0x2b40148b650212 0x5bc00280631032 0x1d540e98762800b 0x1661ba82108053) (w 0x18e3a581630351 0xb342804097800a 0x114c0528c6681f3 0xd2c2b08c668213)))) (q (q (q (w 0x140848791021b 0x74c00280630213 0x14084802902ee 0xa408280328053) (w 0x1d8a014c453000a 0x18e0028759021a 0xf44082c3751111 0x1eba031c00500c6)) (q (w 0x114c002806300b2 0x1d6a04bc09700c7 0x4265da815b0042 0xa32086c297037d) (w 0xcfc19e810d05e6 0x43627c826d06a2 0x2bdc2ce82250105 0x1efc2298501088e))) (q (q (w 0x156c27c874f052e 0x18c04b810908c2 0xf7c280408388a6 0x4c6428825d085e) (w 0x62c33d80f90d0d 0x33c5ed41318262 0x133c06b88050d62 0x213c223884313e2)) (q (w 0xaec42884c50a02 0x33e09782ed05ee 0x65457b80210e85 0x4c404080cf0a02) (w 0x158404881090106 0x114c0b7809708c2 0x1d02014c0630052 0x1ecc3d787a701f2))))) (q (q (q (q (w 0x18c22980050052 0x63c02c87ba8053 0xdc42888f080b3 0x140b780f500b2) (w 0xa40c784d108a6 0x16609583d08053 0x1d42031c1030a01 0x172c147405980b2)) (q (w 0xa5c2808af71376 0x1d443b780590e72 0x14014877d0ef2 0xcc05881148053) (w 0x2054002847680b3 0x2407587d08103 0x2040048005005a 0x1d0c4278020805b))) (q (q (w 0x205400281128043 0x14045d980c08103 0xb401480050f76 0x20e2ad83d08053) (w 0x24e41e840978faa 0x20c3dc40b185ee 0x14040588021059a 0xb40028029012e)) (q (w 0x612010c081102a 0x127408840298112 0x860028021102a 0x1d443bc80830eed) (w 0x14010802d8ede 0x1eec0708c148043 0x1440a818f02de 0x3843bb40218042)))) (q (q (q (w 0x8401640818ef2 0x2ed414d4005800a 0x1402010c7630846 0x454088402d8152) (w 0xc403a408385ee 0x140424480a080eb 0x122c0b487e502de 0x22600c8c3b1832)) (q (w 0x22404bcbef0065 0x21c3ea4089801a 0xb241dc88248143 0x29b42d8865d025a) (w 0x277c2fc86290d82 0x2c619d833f0682 0x116c1d089831481 0x127c360811f0272))) (q (q (w 0x30425f814e8183 0x33e00585ad0cd6 0xe8422781730961 0xfcc05880cf0772) (w 0x12244b7845107be 0x2c14185ad0cd6 0xdd404884950706 0x2c6280830105fa)) (q (w 0x162c060825901f9 0x10841f9851b0782 0x122422883df0586 0xdd424a866b0706) (w 0x5242d6800b0162 0x28605082830a02 0x1c2a058c0870f81 0x21e05880a1010e))))))) (q (q (q (q (q (q (w 0x4140438375111d 0x260c2928212810f 0x12c422784270742 0x7bc33140a18272) (w 0x2c14183830142 0x125414b838d0d8e 0x343b387d50e9e 0x140448019010e)) (q (w 0x1cdc5da802c8163 0x140448019010e 0x7bc378402d8162 0xa0c1a086b10142) (w 0x15a060c3830016 0x14945ac83a102ea 0x6742c4858b0aa6 0x96400583df0842))) (q (q (w 0x125406081ef06a2 0x214417b8749098a 0x64043802d0a02 0xe0c14180890162) (w 0x23c43a44057800a 0x2a40608304819f 0x2ccc24a85010912 0xb42808057019e)) (q (w 0x2c40028019010e 0x156c3ec402d8112 0x1c32d40578faa 0x15c17b80cf0ab6) (w 0xae4444850103de 0x64043802d1272 0x14044800b0506 0x640cd8494805b)))) (q (q (q (w 0x5bc60a88190112 0x156c00c4087805a 0x63c04387bb0153 0xb60b7802d182a) (w 0x21e06985670031 0xbc40c040b18eee 0xeec44c84510686 0x49c47886cb0636)) (q (w 0xe0c05040c18912 0x140406086b50143 0x6424a81ef0df2 0x2c14180b10e72) (w 0x1dcc37b80050112 0x1dc43bb877d0ea2 0x21c05040b1805a 0x206421c88f317a6))) (q (q (w 0xa0c0b780b116ca 0x1ddc00280890016 0x1de2043c02d0ee2 0xb43bb80870152) (w 0x21e61d831e805b 0x562044c54d0a59 0x2a63ea8b7b06ea 0x1934021844b08f5)) (q (w 0x130425f81c90c42 0xa4c0a982f30436 0xe34100832d052a 0x2c607481270682) (w 0x198c060c3b110dd 0x11641bd83b5144a 0x1b1c005874f0236 0x127c0b785010162))))) (q (q (q (q (w 0x2dec3b387170f8e 0x2c6002874f0faa 0x21c05880570065 0x5445bd87bf0152) (w 0x2fca02bc02d02de 0x75c15189f905d2 0x140b78033001e 0x88a043c48b005a)) (q (w 0x30b4019824b084a 0x149c0bc83a302e2 0x24422c8415031a 0x122c3ad875506ea) (w 0x84002802d010e 0xca010c7550eb6 0x10541d0408796ea 0x96403d880b087a))) (q (q (w 0x7fc2f7859b0682 0x141ba8091014a 0x5e203dc169010e 0x2dac12c852702e2) (w 0x105422c80a50b36 0x8403d800513c2 0xdd40488087005a 0x9940b2407b82d2)) (q (w 0xdd4048847716ea 0xc9a010c07b0042 0x30545e7818f0aca 0x162010c16f0042) (w 0x84245873702b6 0x1ee22286c080b3 0x20a043c34900ad 0x21c5c1808381d2)))) (q (q (q (w 0x84043c0570a02 0x4845a286fa8153 0xd5c35b84590536 0xbdc074811b0402) (w 0x140424480a90fca 0x15c016802100b2 0x166010816f06f6 0x1645db8c190221)) (q (w 0x1404041810e80b3 0x16456b802100ae 0x5bc1ea80f48043 0x2f3c2f7818680b3) (w 0x5bc01080f5182a 0x1494322866a8043 0x20f4258819305ce 0xeac0bc40a98016))) (q (q (w 0x78415583a114da 0x17ec2fc85510aa6 0x1254054812502da 0x66415783750122) (w 0x2a6010802d000a 0x2a40108105055d 0x2c607087ba8153 0x2d9401280c5059d)) (q (w 0xb40b780a90906 0x9600280210016 0x17e42a981e116b1 0x9404340a98bf6) (w 0x21bc0578246810f 0xb041d184430b62 0x46c074847d08f6 0x5bc1bd873702b6)))))) (q (q (q (q (q (w 0x10d40f940c58912 0xaac54a40e18756 0xe82075c33b0bf2 0x2d6411081e111fe) (w 0x67405489c3015e 0xaac05f80f68153 0x10c421381930442 0x2fc0548304817f)) (q (w 0x2a610f80e101d6 0x2244152813500b9 0x3a4100895d08fa 0x122406280a905ee) (w 0x5bc24f837b0a02 0x940108087000a 0x29da02ec02d00ae 0xed422c87070182))) (q (q (w 0x46c1bd82010d7a 0x84005802d02de 0x21443a1875b000a 0x21402ec02500ba) (w 0x9444494025804a 0xb34003865b0052 0x9404186051112 0x8400585010912)) (q (w 0xac02e800500ae 0x223c02c400580ba 0x5bc60a88190336 0x63c2f780b1031e) (w 0x8400280f5182a 0xf6c069400582de 0x7841234007800a 0xe8c43780af118e)))) (q (q (q (w 0x310c39c811b0d96 0x1de4280848901d2 0xb401984950ab6 0x1dc43bb80ab0efa) (w 0x1600280070e72 0x62003c20f0065 0xf42010c0051362 0x9600287b301b6)) (q (w 0xdd40488a9702fd 0x1d22015c00d000a 0xae002802b02aa 0x2eba016c00d0221) (w 0x14012802d00c6 0xf42012c0210056 0x1401287a7036e 0x36c01940258042))) (q (q (w 0x1d1a015c00d000a 0x33c280402d81da 0xcba02bc02d05ee 0xcec2fc85b10a82) (w 0x4da02cc2971132 0x49425885010886 0xdd4016805700b2 0x3400280190096)) (q (w 0x17c01080250056 0x50c010c005001a 0x86010800517ae 0x1e52012c3dd04e1) (w 0xf7a015c0e91892 0x28ac26a404b8d5e 0x2e5c5ba818309a6 0x244004800516f6))))) (q (q (q (q (w 0x704019850106ea 0x2e0c148815e80af 0xcc02b8b7b001e 0x15c00289b080af) (w 0x122417b806680b3 0x6dc5d7802d01e2 0x15c0d2816f0a02 0x15c06d80050042)) (q (w 0x16c4123405d800a 0x11ec16082a70886 0x8045d683b508b2 0xbdc28080f10912) (w 0x6dc0b781a5005a 0x1402b805901b6 0xf2a010c02100ba 0x86002802117ae))) (q (q (w 0x15a02cc075059d 0x84002818f036e 0x206202ec3cb00af 0x78c60f856b03aa) (w 0x8402b877500ba 0x27c010c16f000a 0x2204127828880af 0x2ae202ecc65079a)) (q (w 0x51c03b827914fa 0x9ac2918c65079a 0x65c101405f8a46 0xf3442e805d0416) (w 0x148c1ec842d18ca 0x6c4390807680bb 0xcaa031c3070552 0xc1402182670566)))) (q (q (q (w 0xa0c02f40438636 0x19e2a9888a80bf 0x19ea03acb830065 0xda4003408391e6) (w 0x541b58494810f 0x223c0434015810e 0x223a00ac36b002a 0x1ee2043c495004e)) (q (w 0x1bc2154027804e 0x13ac352406f87a6 0x71c29e40a98faa 0x2c611f81f4815f) (w 0x222205fc23f06f5 0x8fc44e40c1847e 0x33e3f68090818b 0x27b2046c23f0119))) (q (q (w 0x21bc04840d3847e 0x3b611f820881b7 0x242078c23f1571 0x95404840f588ce) (w 0x3f611f83ae81f3 0x242047c23f011d 0x8fc186410383de 0x30e0618090820b)) (q (w 0x242043c23f010d 0x67404840298052 0x4262948b388123 0x1b4a087cc570da1) (w 0x1114356411398ae 0xa5c16c82ac8237 0x29d408485e2823f 0x28f418b80768213)))))))) (q (q (q (q (q (q (w 0x1282090ca751652 0x54040412589b6 0x33a095c4db0103 0xfec513412d87ba) (w 0x1462b8874825f 0x160808125002a 0x43406c812d0d11 0x136c1fd849d088e)) (q (w 0x5c43a85c915ae 0x49409582b9000a 0x156c38587c105b2 0x42435240d98202) (w 0x23c417680d905ea 0xae400280170ab6 0x21d416c81250256 0xa2c0a640d98202))) (q (q (w 0x21d406c812f093a 0xa0c56b8a4309b6 0x49408082b9000a 0x63c568400598ae) (w 0x140808c5710ea 0x315c04540058256 0x22e013855b0f76 0x3663e8826102c1)) (q (w 0x59c23780c905ad 0x30401940c98962 0x1626d8005021b 0xf4c03782c509b1) (w 0x49600282d900df 0x43e00a8021021d 0xae4003c2d9000d 0x2fe00a80be8257)))) (q (q (q (w 0x315c00a802101e5 0xfe4067412d821a 0x112067c9db0bea 0x36462b404587f2) (w 0x2ac2f78b7d004e 0xb6400a8021025a 0x45c04040d98256 0xd84536408181b2)) (q (w 0xf640de852b06c6 0x156c02d828d05da 0xaa400a80cf013e 0x16e002812509de) (w 0x33e00a8ad700ad 0x13041a885730085 0x49c1a0801702a6 0x156c01e87c10e16))) (q (q (w 0xb64067805b013e 0x20406c81170256 0x1ee42ad809e807b 0x3ca01ec03d01b2) (w 0x36408b803d18ae 0x276c1108044807b 0x2dc07b80290622 0x16d40de40298552)) (q (w 0x4ac14580bd052a 0xf462b86e5022e 0x33c014800501b2 0x36401e8c570dca) (w 0xca002c2d9000a 0x45c00a80050116 0x27c06c400581b2 0x44a002c0050182))))) (q (q (q (q (w 0x2ac11980150042 0x46a014c0150eee 0x2c081864f0142 0xa41418157000a) (w 0xb6408780150042 0xd3421080ee807b 0x8b4002829b0706 0x5401086e9002e)) (q (w 0x21dc5f4803d05b2 0x75440c80150042 0x8436e810110ee 0xf662b8005002a) (w 0x242021c3490dd1 0x116414d88a70842 0x2fa4116811b003a 0x55c3748b7d0086))) (q (q (w 0x8416c86d10dba 0xf40028029002a 0xe8c06d404398ae 0x307438c84070366) (w 0x162c21082bf082a 0x2f3c45382c30a36 0x12240f381d508b2 0x55c3748b651032)) (q (w 0x315c01384d10dba 0x8400e82d90086 0xf601e8005002a 0x843718b7d08bd) (w 0x7e2021c03d002a 0x11626d881505b2 0xf401487fd172d 0xa202dc00f0522)))) (q (q (q (w 0x14c05d40818322 0x1440a8a93087a 0x10c014846305b2 0xa417b803d07ee) (w 0xcc02d80810676 0x35c4b44053863e 0x2a423e83a10346 0x8341d183ab002e)) (q (w 0x2d0406980c5019a 0xa6c5368421149e 0x7416c805108b2 0x8b403d87d51156) (w 0x22343b088ab0faa 0x14c54b8567121e 0xf40148005002a 0x17bc09140298086))) (q (q (w 0xcc0138015008a 0x9e01e8029010e 0x1544103810908e1 0x144407e80f1011e) (w 0x1fc14640298a46 0xbb4572403d8536 0x1dc0ec85c311ba 0x7414180f50a22)) (q (w 0x47c4d840438a46 0xb6401384ef00de 0x14662b82b0808b 0x9c54b801d008a) (w 0x2bdc0284045800a 0x29d400b83fb0f5a 0x1bc02282f50d4a 0x15a42b180410902)))))) (q (q (q (q (q (w 0x2f5c54b813b0f1a 0x7416c801509de 0x1160038027000a 0x10c3ad89650d2d) (w 0x170c5728317002e 0x143c07c83a300ee 0x7416c82830052 0x10e00280270a46)) (q (w 0x1ac0cb846b087d 0x26ec565829103b2 0x148c1ec82ed085a 0x23ec028c2d9002e) (w 0x10c2e4801d18ae 0x14e0138005008a 0xf6417682430519 0xc5c22b405b8a46))) (q (q (w 0x37c14886a500d2 0xbb400e82df05b6 0x14c2b3877700b6 0x148c02183d9002e) (w 0xb6400a8007008a 0x112003c027000a 0x315c24140438086 0x23fc0908033010e)) (q (w 0x1c02280430552 0x5400e8027022e 0x319c3674005800a 0x1e00a8021000a) (w 0x212013cc67006d 0x10e6338037800a 0x1d2022c0210129 0x102016c005005a)))) (q (q (q (w 0x10c2008045098a 0x1a52022c005002a 0x23fc53a8421089a 0x100400882a900ba) (w 0x8428080c3008a 0x10c00a80050d9e 0x315c0028743005a 0x9e002802718ce)) (q (w 0x143678009027a 0x9a004c0150042 0x145c1874908be 0x9a004c00906ee) (w 0x27c004402d817e 0x7da022c0270182 0x2c0a081c7038a 0x27a00fc2a9003e))) (q (q (w 0x240138053952e 0x18fc31985fc80b7 0x266c525855318ca 0x148c53e82830072) (w 0x114016800900b6 0x13bc1c2843e8073 0x54008801f053e 0x114004802d0802)) (q (w 0xb401c80630072 0xc1200fc009008a 0x22457282ed01d6 0xaa403784e909de) (w 0x45c2008041098a 0x182400a87390012 0x9c00287490ace 0x70c00f8377008a))))) (q (q (q (q (w 0x15a004c005003e 0x15c367401f802a 0x9e6338005002a 0xddc00a802101a1) (w 0xdc0048043161e 0x240218b0f013e 0x1b5c0528006805b 0x540108b7d0012)) (q (w 0x2400280c6800f 0x1c029802718ce 0x7c63387e4802b 0x7a010c009000a) (w 0x260048021121e 0xb4158881f18c9 0x1e0048007002a 0x10b4632863f1035))) (q (q (w 0x51a004c5230562 0xf9c3a440158842 0x1439b800718ae 0xd9c002c00706ee) (w 0x7e1408004800f 0x12010c13f0009 0xdbc002402786aa 0xde62d8004805b)) (q (w 0x1201cc3730009 0xcc40024041866e 0x11654080048087 0x12029ca570009) (w 0x32c00240578712 0x1761e7800480b7 0x12031c3a50009 0x1064002406987c2)))) (w 0x1d614e800480df 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11946385495),(1,2028401908288117789427740214116358),(2,186),(3,193),(4,9187564043221750136862),(5,14698537099),(6,1007731),(7,1458299),(8,9187564034978701901902),(9,4169432588351288385583),(10,1085494515131883601),(11,1491030),(12,942190),(13,72846340893923491622494343),(14,16174653495),(15,98415552807026),(16,14698127515),(17,14161666199),(18,914274159763513375),(19,1548445),(20,9187564043226314096687),(21,614080523592941266038633717791),(22,183),(25,999534),(27,46),(28,159),(29,14630633536),(30,616566985867583817908081852448),(31,8188207151),(32,1466523),(33,1548467),(34,2039989),(35,8892375605649107108009),(36,614076294639937354777303072799),(37,594273485251852517071418474528),(38,936862535705043083),(39,1085494517749563561),(40,9187564043218796863519),(41,1933467),(42,31133049962387730183086102),(43,124259512524914),(44,289955638899647230498850300613547086921761),(45,99516541018259),(46,136904365744242),(47,9187564043224971616371),(48,1085484072321605767),(49,14698561693),(51,8892398096707329785910),(52,136903292002418),(53,136903291977842),(54,72542264084485346488082464),(55,134704872710258),(57,544996031742550038),(58,1482875),(59,9187564043223227007144),(60,554009278311243798),(65,69823140860624685496713232),(67,7449468961),(70,62871780463811778883747887),(73,97864790245463),(75,113262583562304),(76,62567150477271541508997142),(77,16174768301),(78,4538191806897808728081),(86,927847081589350431),(87,9150666051473898553478),(88,1035927981128998959),(89,134155653832872),(90,12550561915),(92,7084369466306188484638),(96,16107036719),(100,66195625320334924484649075),(106,105561304072239),(110,1121520564110164082),(112,8892371093803075444918),(114,119857371635742),(118,8523413684433464639535),(121,131951999533086),(123,134152633868434),(125,3800421123141765816351),(127,1121497473627652210),(130,86868868063262),(131,72842245140208547279405081),(133,264949393471234821048244518918),(134,16107126831),(136,8188182593),(138,67623723655190),(140,100059249369111),(142,15436038191),(144,9187564043224837619865),(148,33550089823267360696696854),(153,4464548962835624099857),(158,86869606260766),(162,1085481323139833991),(163,1085494517749325969),(171,9150449851754554531870),(174,1035914783901474846),(177,9150666030035837517881),(189,255045873156951779398740230154),(191,12885901422),(201,986400482003206258),(215,67075511279647),(216,16711524466),(221,8188125263),(222,16711647346),(229,1035947769317416999),(231,99515601338502),(237,614090803078059888729798336544),(244,14630740064),(267,69520835506141545387188306),(272,120410818887794),(275,1116998272919207993),(280,163354313698808544749995540239617727201314),(302,9150449851753615007760),(321,1859699),(326,35737886392352),(340,16712114290),(342,819685922198405151),(351,132505379938449),(352,66528238829624),(353,66527433523256),(355,116560246309013),(372,134704335839346),(383,4058720595413574082585),(385,19940712121438404135620792215157440546),(386,35738154893344),(391,119859653230656),(394,1121528813870317737),(397,436897547735531551),(409,1085495067773632657),(420,67078330368065),(424,35738154827808),(450,124259378307186),(473,9150512907648506642489),(489,136904365719666),(495,544988887064903712),(516,495439944778072078),(519,292764765259030545),(531,132505379938511),(542,1085494517279621265),(550,436896997979717657),(553,14630740083),(559,8188157999),(560,14630674542),(575,47834259308566),(577,105563720712225),(589,16644776088),(602,1022437525493801114),(613,100066162573335),(616,704545),(623,1121528812326559913),(626,508960090112655377),(630,120410818969754),(631,1884387),(668,111611974221965),(807,711649014735487006),(810,9150670554528199868616),(847,119856968982552),(855,8855364996965891448886),(866,72845455022299458979495961),(892,864771402066083904),(916,508960090113040416),(922,119858982248502),(1020,436897547735801887),(1029,132504909906065),(1036,105563720646689),(1037,14564335804),(1054,120410416455834),(1056,98968060395688),(1063,136351656386614),(1064,1116998272918749241),(1066,7600923336362504347663),(1093,819754099772031030),(1097,1040445877024571527),(1107,810742502202261534),(1109,1116998267818156087),(1112,292764214899187734),(1115,98410049232918),(1143,3894678253593903689401101198688392),(1145,1040445877024596103),(1149,1085462078800461854),(1150,16644243545),(1159,13825335343),(1164,936862535503896711),(1167,7600878300365559554063),(1176,4464575989931483717654),(1199,3800466176182080233497),(1205,7637771781922016583734),(1217,8523382166934332694682),(1218,508942495779250208),(1244,806210858115325990),(1245,391843957598208031),(1254,72846488431799445993488416),(1280,463918595744325646),(1283,16376094877),(1319,1085494517682217105),(1321,120410080764061),(1336,8486430115490425069607),(1355,15435948079),(1377,9150620988537844391975),(1379,4058639521273291726862),(1390,1121528812259319953),(1394,1121530463808970936),(1404,132505111232685),(1407,4464503914743112024095),(1408,1085466478256726161),(1440,1085494517749383337),(1441,1085481323140030609),(1445,569500175105554534359414202398),(1453,1121530463137374361),(1458,105563720744993),(1471,136354072584312),(1546,105563720335393),(1550,981890282486972449),(1569,116004383023126),(1574,8486322015906839330866),(1586,1121528813870252205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1203dc0b30009 0x26c002407f940e 0x21605a80048103 0x1f3a002ca530009) (w 0x213c24486e90056 0xab2015c017042e 0x1d0a044c29105ee 0x9c06440498092)) (q (w 0x9e0be8b650906 0x22e006811d006d 0xda02ac05508fd 0x4a2047c00d021a) (w 0x159c3bb88ab0232 0x23c01480070032 0x4f4141808b006e 0x1d2200cc00d006e))) (q (q (w 0x3401b801908be 0x66085824c801b 0x159c3bb88ab0251 0x32014c0e90066) (w 0xd14182400d805a 0x845b2408f85fa 0xdf4013c00d004e 0x25600380268123)) (q (w 0x1c04a8453012d 0x15b42308091012b 0xdc04a837d015a 0x8c02c4091801a) (w 0x5f41d08063089e 0x120c5b288190016 0xb414180ec8047 0x8c1d5843711e6)))) (q (q (q (w 0x24401b800507ca 0x160068b651032 0x1dc026805b039d 0x23cc56e8c650242) (w 0x21c23040238872 0x22c0068005006e 0x9c2294005800e 0x13600280f3004f)) (q (w 0x16616085b100fd 0x122402c802d0171 0x16e268805f0dd2 0x1ba4244815700b1) (w 0x2d94241805b0046 0x13440be804d1032 0xb400286dd001a 0x9c01b800502ba))) (q (q (w 0x21444c24005800e 0x29c4458869a801b 0x9e1d380548047 0x1a52002c0390009) (w 0xb74626874312be 0x1a6c17a873c809b 0x98408a874a80ab 0x16601b81af051a)) (q (w 0xdc17a80270d45 0x1a544af8746804f 0x3da013c0270e86 0x1dbc000808500de) (w 0x243c00b82ff035e 0x1a643b586d30ee2 0xd2202dc005006e 0x26ec036405f80f2))))) (q (q (q (q (w 0x1de03d80dc80df 0x206a03cc2a901fe 0xc541058b410676 0xbb4190830500de) (w 0x5c002803700f2 0x1a54083874e80df 0x12402c89bb0ff2 0xa44037822711fa)) (q (w 0xdc0d7800100ea 0x1040c94049802e 0x1e44580880b087a 0x1e2400080750d02) (w 0xbfc088840f130a 0x1243c5869b00aa 0x243c00280170996 0x12602d8483006e))) (q (q (w 0x9c00082910099 0x132c00b8037035e 0x9c011873c804f 0x16c01b80490996) (w 0x7402f88fa8047 0xbd426589850dca 0x16c01186910d9e 0xb401b890f0906)) (q (w 0x11343b840238072 0x10c0de40278d32 0x1dbc2b582fe8093 0x1b4c34c87710eea) (w 0x1240498032809b 0x1401680170b92 0x1df202ac0370182 0xb434c873900e6)))) (q (q (q (w 0x44445b800080b7 0xda02fc0370182 0x5c02d805f00da 0x89c01b80c10996) (w 0x137a02ac02d00aa 0x1a401388410842 0xb400b8c4300d6 0x140d882a915ca)) (q (w 0x14401e8742804f 0x2b941768481005a 0x1424080270552 0xb426580110012) (w 0x8c02a80050802 0x1ddc2b3805a8013 0x2401684cb006e 0x64c0208220804f))) (q (q (w 0x20f201ec0050742 0xf601e855100a6 0x210417f8a4f0d09 0x403a869f03d2) (w 0x103c00e81290222 0x159c17f4051806e 0x1a543a087430e92 0x146016803700a2)) (q (w 0x414029c0e50065 0x384013803d00a2 0x132c00b80370936 0xb4004822700aa) (w 0x109c26f40098046 0x1741c280790642 0x8c200802d0022 0x242778055000a)))))) (q (q (q (q (q (w 0x1ce407d87748023 0x6a013c2270da6 0x1d4420801f0a66 0x1400e81110002) (w 0x2d0c03a80668037 0x1d3c33d8033139a 0xb401b840f0036 0x1b14374401b8016)) (q (w 0x1954013801b0d22 0x15400b8057084e 0x242778037152e 0x14011802d044e) (w 0x2dfa00dc0110936 0x44400081cb1372 0x1d0a000c037152e 0x434a874105fe))) (q (q (w 0x1340298037152e 0xdc54b80170036 0x601680110012 0x2004c73502fd) (w 0x108404140018906 0x601c80008023 0x6e01b8ac305c1 0x2011c29105c1)) (q (w 0x1abc5004001800e 0x1d0c39e8747123e 0xaa45ad8076804f 0x1160008005008a) (w 0xbbc115853f0605 0x9844dd83510492 0x1402483d2809b 0x19fa022c04509de)))) (q (q (q (w 0xc6c04c842f00fa 0x1dac00586f901d2 0x21400b84890e52 0x1dc401987790efa) (w 0x132024c0370182 0xbdc1d9871700e2 0xa44130828d1156 0x58c02c4051801e)) (q (w 0x30427c80510f22 0x8c2028c0e9006e 0x108418d8351090e 0x13413080651126) (w 0xbbc17b81630e2e 0x17c05788ab05e6 0x5c07480510016 0x21401b80c109f2))) (q (q (w 0x1eea026c00f0522 0x12401b804d001a 0xdc06080490222 0xdc060830e801b) (w 0x1240ed81108093 0xdc0608045001a 0xf7c2728010801b 0x2c3a58085015e)) (q (w 0xcc3a780170096 0x1d0c01b80c1109e 0xfa008c00d008a 0x343a580110e6a) (w 0x5412e400d806e 0x1dac16e81330812 0x463be80e910aa 0x109c00ac08d0a2d))))) (q (q (q (q (w 0xf740088983149e 0x210425984ed0a4e 0x1d414880410086 0x159c00e8033001e) (w 0xec00b80370eee 0xdc3b887770ace 0x12d2008c00d008a 0x145c28883a3004a)) (q (w 0x9614882e103b2 0x26ea01dc2bf028d 0x109c027403f8766 0x5c012803f1306) (w 0x210408c84ed0a4e 0x1d414880410086 0x9600e8037001e 0x94014c029002d))) (q (q (w 0x960068045006e 0xa45bf8089001d 0x11401b8011004a 0x2c0457c888a8023) (w 0x1cf2012c03b057e 0x149400a40298266 0xa401e84271306 0x10c27680250cf6)) (q (w 0xdc00780750082 0x1d0c0068033002e 0x1d242b380450e9e 0xca006c0370022) (w 0x1d242b3800d0e6a 0xda006c0370022 0x8c007401181aa 0xdc3ba801103be)))) (q (q (q (w 0x3a400d401181d2 0xa4457f800f0522 0xdc54b8033001e 0x11400680170022) (w 0xf8c047817a8023 0xa3456386b104b6 0x110c25887450042 0x1d2439c8a970056)) (q (w 0x24c407183a7123e 0x1143a787430e7a 0x5c01b800d0e8e 0xf8c00140158022) (w 0xbf40858ac70492 0x1bbc54b81dd002a 0x247c3a487390e8a 0x24c407180e7074e))) (q (q (w 0x1143a787430e7a 0x5c01b800d0e8e 0x2c0419940038022 0x274161867b0a36) (w 0x15c427874f0e72 0x4400b8045004e 0x1400684ef006e 0x6200ac00f00ea)) (q (w 0xc00a830105fa 0x1d2439c8745152e 0x24c407180e7123e 0x1143a787430e7a) (w 0x5c01b800d0e8e 0x1d1c39e81bb0022 0x14e2001c011001a 0x74405180a70356))))))) (q (q (q (q (w 0xdc0588919040a 0x3da00ac0010062 0x6e002801985d2 0x12bc1f280570741) (w 0x35c01783ad0036 0x25ac01880150132 0x4c27284210cf6 0x13bc00080370a3a)) (q (w 0x5c3a3874f0e86 0x3c00f8085109e 0x23ba009c00b000a 0x82c00c8063058e) (w 0x20444585330b16 0x18432a8145006a 0x4c3a58057084e 0x3c03a8085003e))) (q (q (w 0x1ce400684ef0002 0x2c0028011008a 0xdc54b80330006 0x440044001801a) (w 0x40068037152e 0xec09986748003 0x229c020804309da 0x1b5c4c286e5003a)) (q (w 0x10d40234003806e 0x7401e88a70a4a 0x193c1d889850dca 0xdc00b80030016) (w 0x2141488b4b0d9e 0x1b3c01b800f00ea 0x1b4c01b81050692 0xd22001c6e902ae)))) (q (w 0x1b74374800301ca 0x11400081050da6 0x12c2000c02d006e 0x17b460e80210032) (w 0x145b2800f010a 0x21c0bf8001182a 0xe40168001006e 0xe))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h59 h95 h97 h107 h110 h112 h114 h117 h126 h143
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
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
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z983 18),Z1958,(R u63 Z3234 63)⟩,⟨Z336,Z1225,Z2223,Z3906⟩,⟨(R Z564 u107 107),Z1412,(R (R Z2615 u59 59) u179 179),Z3997⟩,⟨Z779,(R (R Z1629 u31 31) u160 160),Z2898,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z118 65),Z1048,Z2011,Z3328⟩,⟨Z401,Z1274,Z2282,(R Z3931 u112 112)⟩,⟨Z616,Z1441,Z2671,Z4020⟩,⟨Z797,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2947,(R Z4120 u107 107)⟩⟩,⟨⟨Z194,Z1133,(R Z2063 u112 112),Z3632⟩,⟨(R u65 Z450 65),(R u18 Z1306 18),Z2344,(R Z3956 u117 117)⟩,⟨Z657,Z1503,Z2713,Z4040⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1811 34),(R u126 Z3003 126),(R Z4143 u117 117)⟩⟩,⟨⟨(R Z296 u66 66),Z1191,(R u34 Z2131 34),Z3800⟩,⟨Z524,(R (R (R Z1367 u31 31) u59 59) u155 155),(R Z2457 u176 176),Z3975⟩,⟨Z714,(R u126 Z1545 126),(R u63 Z2815 63),(R Z4060 u117 117)⟩,⟨Z936,Z1866,(R (R Z3120 u123 123) u128 128),Z936⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1000 82),(R Z1982 u167 167),(R u63 Z3244 63)⟩,⟨Z345,Z1229,Z2229,(R Z3913 u117 117)⟩,⟨Z593,Z1426,Z2624,Z4006⟩,⟨Z784,(R u95 Z1634 95),(R (R Z2909 u119 119) u128 128),Z4104⟩⟩,⟨⟨(R u65 Z128 65),Z1076,Z2026,Z3488⟩,⟨Z405,Z1283,(R Z2300 u173 173),Z3937⟩,⟨Z622,(R (R Z1469 u31 31) u157 157),Z2681,(R Z4025 u112 112)⟩,⟨Z811,Z1769,(R (R Z2960 u123 123) u125 125),Z4125⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1153 u31 31) u151 151),Z2077,Z3639⟩,⟨Z486,(R u82 Z1323 82),(R u63 Z2390 63),Z3961⟩,⟨Z664,(R Z1525 u62 62),(R Z2723 u181 181),(R Z4045 u117 117)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),Z3071,(R Z4153 u117 117)⟩⟩,⟨⟨Z309,Z1199,(R u34 Z2137 34),Z3849⟩,⟨Z531,(R u95 Z1379 95),Z2488,Z3979⟩,⟨(R Z721 u110 110),(R u127 (R u95 Z1586 95) 127),(R u63 Z2823 63),Z4065⟩,⟨Z952,Z1887,(R u63 Z3136 63),Z952⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1011 82),Z1988,(R u63 Z3271 63)⟩,⟨Z380,Z1235,Z2242,Z3919⟩,⟨Z599,Z1430,(R (R Z2642 u119 119) u123 123),Z4010⟩,⟨Z789,(R u34 (R u1 Z1663 1) 34),Z2919,Z4110⟩⟩,⟨⟨Z172,(R u18 Z1094 18),Z2040,Z3496⟩,⟨(R u65 Z434 65),Z1288,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3944⟩,⟨Z645,(R u95 Z1474 95),Z2691,Z4030⟩,⟨Z820,Z1791,Z2965,Z4130⟩⟩,⟨⟨(R u65 Z238 65),Z1161,Z2109,Z3697⟩,⟨Z501,(R u82 Z1331 82),(R u63 Z2398 63),Z3965⟩,⟨Z690,Z1534,(R u126 Z2793 126),Z4050⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),(R (R Z3094 u59 59) u188 188),(R Z4158 u117 117)⟩⟩,⟨⟨Z320,Z1214,(R u98 Z2157 98),Z3895⟩,⟨Z543,Z1398,(R (R (R Z2539 u97 97) u114 114) u117 117),Z3984⟩,⟨(R u95 Z753 95),(R u127 (R u95 Z1594 95) 127),Z2865,(R Z4070 u112 112)⟩,⟨Z963,Z1905,(R u63 Z3140 63),Z963⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1027,(R Z2006 u111 111),Z3317⟩,⟨Z391,Z1260,(R (R Z2271 u107 107) u112 112),Z3925⟩,⟨Z612,Z1437,(R (R Z2646 u119 119) u123 123),Z4014⟩,⟨Z793,(R u34 (R Z1729 u2 2) 34),(R (R Z2934 u59 59) u185 185),(R (R Z4115 u107 107) u112 112)⟩⟩,⟨⟨Z185,(R u82 Z1119 82),Z2047,Z3517⟩,⟨(R u65 Z443 65),(R u18 Z1299 18),Z2331,(R Z3950 u107 107)⟩,⟨Z651,(R Z1498 u125 125),(R Z2696 u114 114),Z4035⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,Z2994,(R (R Z4136 u112 112) u117 117)⟩⟩,⟨⟨Z275,Z1182,(R (R Z2116 u97 97) u107 107),Z3756⟩,⟨Z516,Z1341,Z2448,(R Z3970 u107 107)⟩,⟨Z702,(R u126 Z1539 126),(R (R Z2802 u114 114) u117 117),Z4055⟩,⟨Z917,(R u98 Z1841 98),Z3113,Z4163⟩⟩,⟨⟨Z331,Z1218,(R (R Z2191 u59 59) u171 171),Z3900⟩,⟨(R Z560 u107 107),Z1403,Z2594,Z3988⟩,⟨(R u95 Z767 95),(R u127 (R u95 Z1599 95) 127),(R Z2881 u184 184),Z4075⟩,⟨Z967,(R u98 Z1937 98),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z967⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z985 18),Z1961,(R u63 Z3235 63)⟩,⟨Z341,Z1226,Z2224,(R Z3907 u107 107)⟩,⟨Z565,Z1413,(R (R Z2616 u59 59) u179 179),Z3998⟩,⟨Z780,(R (R Z1630 u31 31) u160 160),Z2901,(R Z4093 u117 117)⟩⟩,⟨⟨(R u65 Z125 65),Z1057,Z2019,Z3412⟩,⟨Z402,Z1277,(R Z2297 u173 173),Z3934⟩,⟨Z617,Z1442,Z2678,Z4022⟩,⟨Z804,Z1746,Z2948,(R Z4121 u107 107)⟩⟩,⟨⟨(R u1 Z206 1),Z1136,Z2064,Z3633⟩,⟨(R u65 Z452 65),(R u82 Z1316 82),(R Z2354 u62 62),Z3957⟩,⟨Z659,Z1508,Z2716,(R Z4041 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1813 34),(R u126 Z3004 126),Z4145⟩⟩,⟨⟨(R Z298 u66 66),Z1192,(R u34 Z2132 34),Z3823⟩,⟨Z525,(R u95 Z1368 95),(R Z2458 u176 176),(R Z3976 u117 117)⟩,⟨Z718,(R u126 Z1546 126),(R u63 Z2817 63),Z4061⟩,⟨Z940,Z1868,(R (R Z3122 u123 123) u128 128),Z940⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1007 82),(R Z1983 u167 167),(R (R u63 (R (R Z3247 u31 31) u59 59) 63) u191 191)⟩,⟨Z346,Z1230,Z2230,Z3914⟩,⟨Z594,Z1427,Z2630,(R Z4007 u117 117)⟩,⟨Z785,(R u95 Z1637 95),(R (R Z2910 u119 119) u128 128),(R Z4105 u112 112)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1081 18),Z2028,Z3489⟩,⟨Z406,Z1285,(R Z2302 u173 173),Z3938⟩,⟨Z628,(R (R Z1470 u31 31) u157 157),Z2682,Z4026⟩,⟨Z814,Z1778,(R (R Z2961 u123 123) u125 125),Z4127⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1154 u31 31) u151 151),Z2089,Z3641⟩,⟨Z491,(R u82 Z1325 82),(R u63 Z2392 63),Z3962⟩,⟨Z665,(R u126 Z1530 126),(R Z2724 u181 181),Z4046⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),Z3087,Z4154⟩⟩,⟨⟨Z310,Z1200,(R u98 Z2145 98),Z3854⟩,⟨Z532,(R Z1391 u123 123),Z2499,Z3981⟩,⟨(R Z722 u110 110),(R u127 (R u95 Z1588 95) 127),(R u63 Z2824 63),Z4067⟩,⟨Z953,Z1893,(R u63 Z3137 63),Z953⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1012 82),Z1991,(R u63 Z3272 63)⟩,⟨Z382,Z1236,Z2265,Z3922⟩,⟨Z605,Z1432,(R Z2643 u119 119),Z4011⟩,⟨Z790,(R u34 (R u1 Z1666 1) 34),Z2922,Z4111⟩⟩,⟨⟨Z175,(R u82 Z1109 82),Z2041,Z3498⟩,⟨(R u65 Z437 65),(R u18 Z1290 18),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3945⟩,⟨Z646,(R u95 Z1476 95),Z2692,Z4031⟩,⟨(R Z827 u112 112),(R (R Z1794 u97 97) u107 107),(R Z2990 u62 62),Z4131⟩⟩,⟨⟨(R u65 Z239 65),(R u95 Z1163 95),(R (R Z2111 u97 97) u107 107),Z3703⟩,⟨(R Z509 u66 66),(R u82 Z1332 82),(R u63 Z2399 63),Z3966⟩,⟨(R Z694 u142 142),(R u126 Z1535 126),(R u126 Z2794 126),Z4051⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),(R (R Z3096 u59 59) u188 188),(R Z4159 u117 117)⟩⟩,⟨⟨Z328,Z1215,(R u98 Z2158 98),Z3896⟩,⟨Z544,Z1399,(R u34 (R u18 Z2551 18) 34),Z3985⟩,⟨(R u95 Z756 95),(R u127 (R u95 Z1595 95) 127),Z2869,Z4071⟩,⟨Z964,(R u34 Z1916 34),(R u126 Z3221 126),Z964⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1032,(R (R Z2008 u111 111) u119 119),Z3318⟩,⟨Z395,Z1265,(R (R Z2272 u107 107) u112 112),Z3928⟩,⟨Z613,Z1438,Z2647,Z4017⟩,⟨Z794,(R u98 Z1735 98),(R (R Z2935 u59 59) u185 185),(R Z4116 u107 107)⟩⟩,⟨⟨Z187,(R u82 Z1120 82),Z2053,Z3553⟩,⟨(R u65 Z446 65),(R u18 Z1302 18),Z2333,Z3951⟩,⟨Z652,Z1500,(R Z2697 u114 114),Z4036⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),Z2995,(R Z4137 u112 112)⟩⟩,⟨⟨Z277,Z1184,Z2117,Z3765⟩,⟨Z518,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2450,Z3971⟩,⟨Z703,Z1540,(R u63 Z2808 63),(R Z4056 u112 112)⟩,⟨Z922,Z1850,Z3117,Z4165⟩⟩,⟨⟨Z332,Z1222,(R (R Z2193 u59 59) u171 171),Z3901⟩,⟨(R Z561 u107 107),Z1404,Z2597,Z3994⟩,⟨(R Z772 u111 111),(R u95 Z1600 95),(R Z2883 u184 184),Z4076⟩,⟨Z970,(R u98 Z1938 98),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z970⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z997 82),Z1964,(R u63 Z3238 63)⟩,⟨Z342,Z1227,Z2226,Z3908⟩,⟨(R Z588 u140 140),Z1423,(R (R Z2620 u59 59) u179 179),(R Z3999 u112 112)⟩,⟨Z781,(R (R Z1631 u31 31) u160 160),(R (R Z2906 u119 119) u128 128),Z4097⟩⟩,⟨⟨(R u65 Z126 65),(R Z1072 u117 117),Z2020,Z3417⟩,⟨Z403,Z1280,(R Z2298 u173 173),(R Z3935 u117 117)⟩,⟨Z618,Z1447,Z2679,(R Z4023 u107 107)⟩,⟨Z805,Z1754,Z2958,(R Z4122 u107 107)⟩⟩,⟨⟨(R u65 Z221 65),Z1142,Z2067,Z3635⟩,⟨Z455,(R u82 Z1319 82),(R u63 Z2385 63),Z3958⟩,⟨Z660,Z1512,(R Z2721 u181 181),Z4042⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1815 34),(R u126 Z3010 126),Z4147⟩⟩,⟨⟨Z300,Z1196,(R u34 Z2134 34),Z3847⟩,⟨Z528,(R u95 Z1372 95),(R Z2459 u176 176),Z3977⟩,⟨(R Z719 u110 110),Z1547,(R u63 Z2820 63),Z4062⟩,⟨Z950,Z1880,(R Z3123 u128 128),Z950⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1008 82),(R Z1984 u167 167),(R u63 Z3269 63)⟩,⟨Z347,Z1232,Z2231,Z3915⟩,⟨Z595,Z1428,Z2636,(R Z4008 u117 117)⟩,⟨Z786,(R u95 Z1640 95),(R Z2911 u128 128),Z4108⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1087 18),Z2029,Z3493⟩,⟨(R u1 Z414 1),Z1286,Z2320,Z3940⟩,⟨Z633,(R (R Z1471 u31 31) u157 157),Z2683,Z4028⟩,⟨Z815,Z1779,(R Z2963 u125 125),(R Z4128 u117 117)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1155 u31 31) u151 151),Z2096,Z3642⟩,⟨Z497,(R u82 Z1328 82),(R u63 Z2394 63),Z3963⟩,⟨Z670,Z1532,(R Z2726 u181 181),Z4047⟩,⟨(R u82 Z902 82),(R u98 Z1829 98),(R (R Z3092 u59 59) u188 188),Z4155⟩⟩,⟨⟨Z314,Z1202,(R u98 Z2151 98),Z3866⟩,⟨Z539,Z1394,Z2511,Z3982⟩,⟨(R Z723 u110 110),(R u127 (R u95 Z1589 95) 127),(R u63 Z2826 63),(R Z4068 u107 107)⟩,⟨Z961,(R (R Z1901 u97 97) u117 117),(R u63 Z3138 63),Z961⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1021,Z1997,(R u63 Z3273 63)⟩,⟨Z383,Z1247,Z2269,Z3923⟩,⟨Z606,Z1433,(R Z2644 u123 123),Z4012⟩,⟨Z791,(R u34 (R u1 Z1668 1) 34),Z2932,Z4112⟩⟩,⟨⟨Z176,(R u82 Z1113 82),Z2043,Z3500⟩,⟨(R u65 Z440 65),(R u18 Z1293 18),(R (R Z2328 u111 111) u125 125),Z3946⟩,⟨Z648,Z1479,Z2693,Z4032⟩,⟨(R Z828 u112 112),(R Z1795 u97 97),(R Z2991 u62 62),(R Z4133 u112 112)⟩⟩,⟨⟨Z244,(R u95 Z1172 95),(R (R Z2112 u97 97) u107 107),Z3704⟩,⟨(R Z510 u66 66),(R u82 Z1334 82),(R u63 Z2401 63),Z3967⟩,⟨(R Z695 u142 142),(R u126 Z1536 126),Z2795,Z4053⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),Z3111,(R Z4160 u117 117)⟩⟩,⟨⟨Z329,Z1216,(R u98 Z2163 98),Z3897⟩,⟨Z546,Z1400,(R u34 (R u18 Z2557 18) 34),Z3986⟩,⟨(R u95 Z758 95),(R u127 (R u95 Z1597 95) 127),Z2875,Z4073⟩,⟨Z965,(R u34 Z1918 34),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z965⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1038,(R (R Z2009 u111 111) u119 119),Z3324⟩,⟨Z399,Z1268,(R (R Z2274 u107 107) u112 112),(R Z3929 u107 107)⟩,⟨Z614,Z1439,Z2652,Z4018⟩,⟨Z795,(R u98 Z1736 98),(R (R Z2938 u59 59) u185 185),(R Z4118 u107 107)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1121 82),Z2056,Z3559⟩,⟨(R u65 Z447 65),(R u18 Z1303 18),Z2338,(R Z3952 u112 112)⟩,⟨Z653,Z1501,(R Z2699 u114 114),Z4038⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),(R u126 Z2997 126),(R Z4138 u112 112)⟩⟩,⟨⟨Z287,Z1187,(R u34 Z2122 34),Z3794⟩,⟨Z519,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2453,(R Z3972 u112 112)⟩,⟨Z705,(R u126 Z1541 126),(R u63 Z2811 63),Z4057⟩,⟨Z924,Z1852,(R (R Z3118 u123 123) u128 128),Z924⟩⟩,⟨⟨Z333,Z1223,(R (R Z2195 u59 59) u171 171),Z3902⟩,⟨(R Z562 u107 107),Z1407,Z2604,(R Z3995 u107 107)⟩,⟨Z777,Z1606,(R Z2884 u184 184),Z4077⟩,⟨(R u18 Z971 18),(R u98 Z1943 98),(R (R u126 (R Z3229 u110 110) 126) u128 128),(R u18 Z971 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z998 82),(R Z1979 u167 167),(R u63 Z3239 63)⟩,⟨Z344,Z1228,Z2228,(R Z3909 u112 112)⟩,⟨(R Z590 u140 140),Z1424,Z2623,(R Z4000 u112 112)⟩,⟨Z783,(R u95 Z1633 95),(R (R Z2907 u119 119) u128 128),(R Z4103 u107 107)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1074 u117 117),Z2025,Z3418⟩,⟨Z404,Z1282,(R Z2299 u173 173),Z3936⟩,⟨Z621,Z1456,Z2680,Z4024⟩,⟨Z808,Z1763,(R (R Z2959 u123 123) u125 125),(R Z4124 u112 112)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1151 u31 31) u151 151),Z2076,Z3637⟩,⟨(R Z484 u2 2),(R u82 Z1322 82),(R u63 Z2388 63),Z3959⟩,⟨Z663,Z1514,(R Z2722 u181 181),Z4044⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1826 98),(R Z3015 u114 114),Z4149⟩⟩,⟨⟨Z308,Z1197,(R u34 Z2135 34),Z3848⟩,⟨Z530,(R u95 Z1378 95),(R Z2460 u176 176),Z3978⟩,⟨(R Z720 u110 110),(R u127 (R u95 Z1583 95) 127),(R u63 Z2821 63),Z4063⟩,⟨Z951,Z1882,(R u63 Z3135 63),Z951⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1009 82),Z1985,(R u63 Z3270 63)⟩,⟨(R Z377 u136 136),Z1233,Z2233,Z3916⟩,⟨Z598,Z1429,(R (R Z2641 u119 119) u123 123),Z4009⟩,⟨Z787,(R Z1658 u128 128),Z2912,(R Z4109 u117 117)⟩⟩,⟨⟨Z139,(R u18 Z1088 18),Z2031,Z3495⟩,⟨(R u1 Z426 1),Z1287,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3943⟩,⟨Z634,(R (R Z1473 u31 31) u157 157),Z2690,(R Z4029 u117 117)⟩,⟨Z817,Z1782,(R (R Z2964 u123 123) u125 125),Z4129⟩⟩,⟨⟨(R u65 Z233 65),(R u95 Z1160 95),Z2097,Z3649⟩,⟨Z498,(R u82 Z1329 82),(R u63 Z2396 63),Z3964⟩,⟨Z671,(R u126 Z1533 126),Z2753,Z4048⟩,⟨(R u82 Z903 82),(R u98 Z1836 98),(R (R Z3093 u59 59) u188 188),Z4156⟩⟩,⟨⟨Z317,Z1212,(R u98 Z2152 98),Z3868⟩,⟨Z541,Z1395,(R (R (R Z2537 u97 97) u114 114) u117 117),Z3983⟩,⟨Z724,(R u127 (R u95 Z1592 95) 127),Z2859,Z4069⟩,⟨Z962,(R (R Z1903 u97 97) u117 117),(R u63 Z3139 63),Z962⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1023,(R (R Z2005 u111 111) u119 119),(R u63 Z3274 63)⟩,⟨Z389,Z1248,(R (R Z2270 u107 107) u112 112),Z3924⟩,⟨Z607,Z1436,(R (R Z2645 u119 119) u123 123),Z4013⟩,⟨Z792,(R u34 (R u1 Z1669 1) 34),(R (R Z2933 u59 59) u185 185),(R Z4114 u107 107)⟩⟩,⟨⟨Z184,(R u82 Z1115 82),Z2044,Z3505⟩,⟨(R u65 Z441 65),(R u18 Z1297 18),Z2330,Z3949⟩,⟨Z650,(R u95 Z1485 95),(R Z2694 u114 114),Z4034⟩,⟨(R Z829 u112 112),(R (R Z1796 u97 97) u107 107),(R u126 Z2992 126),(R Z4135 u112 112)⟩⟩,⟨⟨Z247,(R Z1178 u119 119),(R (R Z2114 u97 97) u107 107),Z3745⟩,⟨Z512,Z1337,(R u63 Z2402 63),Z3969⟩,⟨Z698,Z1538,(R u126 Z2799 126),(R Z4054 u107 107)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1840 98),Z3112,Z4162⟩⟩,⟨⟨Z330,Z1217,(R Z2166 u110 110),Z3899⟩,⟨Z555,Z1401,(R u34 (R u18 Z2561 18) 34),Z3987⟩,⟨(R u95 Z762 95),(R u127 (R u95 Z1598 95) 127),(R Z2880 u184 184),(R Z4074 u117 117)⟩,⟨Z966,(R u98 Z1932 98),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z966⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1039,(R (R Z2010 u111 111) u119 119),Z3325⟩,⟨Z400,Z1271,Z2276,Z3930⟩,⟨Z615,Z1440,Z2670,Z4019⟩,⟨Z796,(R u98 Z1739 98),Z2946,(R (R Z4119 u107 107) u117 117)⟩⟩,⟨⟨(R Z191 u66 66),Z1129,(R Z2059 u112 112),Z3602⟩,⟨(R u65 Z449 65),(R u18 Z1305 18),Z2342,Z3955⟩,⟨Z654,Z1502,Z2709,(R Z4039 u107 107)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1810 34),(R u126 Z2998 126),(R Z4139 u112 112)⟩⟩,⟨⟨Z288,Z1190,(R u34 Z2125 34),Z3799⟩,⟨Z522,(R (R (R Z1366 u31 31) u59 59) u155 155),(R Z2456 u176 176),Z3973⟩,⟨Z709,(R u126 Z1542 126),(R u63 Z2814 63),Z4059⟩,⟨Z935,Z1854,(R (R Z3119 u123 123) u128 128),Z935⟩⟩,⟨⟨Z335,Z1224,(R (R Z2196 u59 59) u171 171),Z3903⟩,⟨(R Z563 u107 107),Z1411,Z2606,(R Z3996 u107 107)⟩,⟨Z778,(R (R Z1628 u31 31) u160 160),Z2897,(R Z4081 u107 107)⟩,⟨(R u18 Z981 18),(R u98 Z1950 98),(R u63 Z3232 63),(R u18 Z981 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
