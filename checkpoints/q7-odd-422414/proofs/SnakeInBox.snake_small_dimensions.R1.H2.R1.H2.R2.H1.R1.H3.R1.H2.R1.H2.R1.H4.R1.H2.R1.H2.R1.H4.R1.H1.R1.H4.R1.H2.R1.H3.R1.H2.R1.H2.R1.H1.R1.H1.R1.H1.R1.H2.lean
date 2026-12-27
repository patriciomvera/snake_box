import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2537134 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 123157785346106) (lf 155655) (lf 155655)) (lf 12416589993) (lf 13893189774) (lf 134156727894226)) (node (lf 96216999387275) (lf 97318524526737) (lf 119311441649815) (lf 3514795)) (node (lf 118208171532435) (lf 3825655849) (lf 6376087639) (lf 3293523)) (node (lf 10805829787) (lf 118211393151111) (lf 1630362445917274154) (lf 3449251))) (node (node (node (lf 13355786375) (lf 2064508) (lf 13355786375) (lf 13355786375)) (lf 129204361732267) (lf 1728595) (lf 139104664576213)) (node (lf 7600842263877932630150) (lf 63225878437907) (lf 6510288969) (lf 3227941)) (node (lf 32437673631771) (lf 12685107371) (lf 194620672491619) (lf 3408225)) (node (lf 2214830097) (lf 15638143177) (lf 68726792478765) (lf 100065222246416))) (node (node (node (lf 5033385995) (lf 138553095848026) (lf 5033385995) (lf 5033385995)) (lf 7315365933) (lf 133605361377491) (lf 136905574121688)) (node (lf 792721505079361672) (lf 4094074931) (lf 12765570287405265141786) (lf 3277107)) (node (lf 120407194837147) (lf 139100906021021) (lf 128108608413863) (lf 3539303)) (node (lf 1368103) (lf 129207314784459) (lf 1135037413930401964) (lf 128653330300956))) (node (node (lf 918828892453707914) (lf 1360112928808026126) (lf 1777877) (lf 8658067577)) (node (lf 99516339626131) (lf 1396146674501828630) (lf 15101239453) (lf 3178821)) (node (lf 10478020867438799962124) (lf 1630279) (lf 132506789404873) (lf 3457393)) (node (lf 819750800968704134) (lf 15906480331) (lf 132506990739632) (lf 123156980039726)))) (node (node (node (node (lf 1204363) (lf 133053390143546) (lf 1204363) (lf 1204363)) (lf 15637881001) (lf 62127843434573) (lf 2007157)) (node (lf 113809185431687) (lf 132503030833297) (lf 118761685926038) (lf 3375385)) (node (lf 118209782145159) (lf 136901614297257) (lf 6376054815) (lf 3424599)) (node (lf 87421577519247) (lf 1035941177416278150) (lf 130307900137643) (lf 3375485))) (node (node (node (lf 11208417415) (lf 128656685744206) (lf 11208417415) (lf 11208417415)) (lf 129205167055019) (lf 63228026216531) (lf 1117027414004367540)) (node (lf 1187857) (lf 133602945179827) (lf 123709622509769) (lf 3211559)) (node (lf 50031738724379) (lf 846779546229620890) (lf 15705358563) (lf 3514795)) (node (lf 123705863954589) (lf 1663051) (lf 13429788191944845393964) (lf 119856431841296))) (node (node (node (lf 11476787339) (lf 136354475212896) (lf 11476787339) (lf 11476787339)) (lf 12685025453) (lf 1089990970954121427) (lf 136904768684216)) (node (lf 5570224147) (lf 7852236853) (lf 120410684874907) (lf 3424567)) (node (lf 120407060603019) (lf 1532087) (lf 127558852591782) (lf 3359083)) (node (lf 30239724199943) (lf 120410416439435) (lf 62129722695761) (lf 102265185058846))) (node (node (lf 25840603766799) (lf 11879702695) (lf 16443416725) (lf 8658034785)) (node (lf 2080563219) (lf 101717107957927) (lf 16980287645) (lf 3342663)) (node (lf 12684894365) (lf 56630687948871) (lf 128108608430249) (lf 3359091)) (node (lf 1035927981531652230) (lf 15906480269) (lf 1990771) (lf 117659958689846)))) (node (node (node (node (lf 2617368583) (lf 1753174) (lf 2617368583) (lf 2617368583)) (lf 58827026571307) (lf 62128917192783) (lf 68727329415221)) (node (lf 96217938911371) (lf 1466419) (lf 53332287348821) (lf 3359007)) (node (lf 963870385950048390) (lf 33539064487963) (lf 12987084341976450662480) (lf 3359067)) (node (lf 720663361889681550) (lf 5973286983) (lf 1062978719843958954) (lf 3383707))) (node (node (node (lf 92368641532038) (lf 119861129461846) (lf 92368641532038) (lf 92368641532038)) (lf 1053937981860438154) (lf 12470404365078758055954) (lf 66528306077753)) (node (lf 44533509398543) (lf 133603213631667) (lf 136904298930377) (lf 3359023)) (node (lf 50029859659787) (lf 33539064438813) (lf 57731273482279) (lf 3260771)) (node (lf 123156108132508) (lf 50033081278475) (lf 132507057873069) (lf 131951059927056))) (node (node (node (lf 13624500363) (lf 138553901154406) (lf 13624500363) (lf 13624500363)) (lf 15906218125) (lf 1744981) (lf 14020102025498824900668)) (node (lf 12013707411) (lf 16443154611) (lf 16980386011) (lf 3359035)) (node (lf 6862900449933387776138) (lf 1499295) (lf 62129454243913) (lf 3506539)) (node (lf 10847144907794660253702) (lf 981897982156300426) (lf 62129454063665) (lf 119857371365406))) (node (node (lf 43432789794827) (lf 11745452175) (lf 48934106488855) (lf 3195139)) (node (lf 5838921751) (lf 12282388647) (lf 1135030266031145116) (lf 3359055)) (node (lf 18144022454295) (lf 12027664488512367419398) (lf 136904835670185) (lf 3506547)) (node (lf 7046766631) (lf 43435743043599) (lf 1666395641519816786) (lf 128655075131446)))) (node (node (node (node (lf 4765048839) (lf 1917034) (lf 4765048839) (lf 4765048839)) (lf 58827026554891) (lf 53331750395921) (lf 13724936103172250435636)) (node (lf 113810124955783) (lf 63225475784723) (lf 8120901719) (lf 3490079)) (node (lf 5973155863) (lf 1414163272303001626) (lf 15101272225) (lf 3490139)) (node (lf 53328528793629) (lf 7047159881) (lf 1941613) (lf 3506559))) (node (node (node (lf 1812062219) (lf 123159932829786) (lf 1812062219) (lf 1812062219)) (lf 4094009387) (lf 133605092925651) (lf 13872528070709319761976)) (node (lf 720655664502898824) (lf 1089971177462849682) (lf 1794139) (lf 3506479)) (node (lf 85231410240267290920763402) (lf 103916399665309) (lf 1612345848116297766) (lf 3408231)) (node (lf 1417385) (lf 12175328519691929477130) (lf 139104396091597) (lf 113260167282716))) (node (node (node (lf 95117487743115) (lf 138555109113976) (lf 95117487743115) (lf 95117487743115)) (lf 25841409253391) (lf 7852433429) (lf 16980484285)) (node (lf 12013756563) (lf 1499191) (lf 16980336845) (lf 3178813)) (node (lf 8043618171440365453450) (lf 1679561) (lf 13282160193960348811304) (lf 3309933)) (node (lf 127004935774343) (lf 7315497035) (lf 13577380161132188794928) (lf 131951999451166))) (node (node (lf 43433863536647) (lf 62125695688749) (lf 12617996333166656798742) (lf 3326211)) (node (lf 30238650327047) (lf 828762948696850582) (lf 6510338139) (lf 3490127)) (node (lf 10551960966121102983190) (lf 113812943986823) (lf 1925227) (lf 3309941)) (node (lf 11879653543) (lf 12322848423038629232654) (lf 134706483716307) (lf 1523770))))) (node (node (node (node (node (lf 141838208024582) (lf 126456320278586) (lf 141838208024582) (lf 141838208024582)) (lf 11879653513) (lf 13893157006) (lf 134156727894194)) (node (lf 113809185431691) (lf 132503030849709) (lf 118211661586583) (lf 3547567)) (node (lf 118209782145171) (lf 66524279136297) (lf 6376087631) (lf 3342675)) (node (lf 88521357582479) (lf 127007486173319) (lf 1630361895557480490) (lf 3539321))) (node (node (node (lf 10134610055) (lf 119860592590926) (lf 10134610055) (lf 10134610055)) (lf 102815948431499) (lf 50033618231379) (lf 139104664576181)) (node (lf 7600842271574581174410) (lf 11289668611578937106450) (lf 8120967257) (lf 3260709)) (node (lf 50029859676187) (lf 103916399648939) (lf 194621209362531) (lf 3440993)) (node (lf 6509830173) (lf 14564270217) (lf 68727060930637) (lf 102264245534736))) (node (node (node (lf 5033517067) (lf 126458870415456) (lf 5033517067) (lf 5033517067)) (lf 11879686315) (lf 120410953375891) (lf 136905574121656)) (node (lf 1204243) (lf 7852171315) (lf 14698569931) (lf 3309875)) (node (lf 102814874558611) (lf 139100905971869) (lf 127558852821190) (lf 3178857)) (node (lf 30239724216359) (lf 120410282221707) (lf 1135039063399170220) (lf 131951865233436))) (node (node (lf 1171471) (lf 97318524510375) (lf 16443449557) (lf 8658067569)) (node (lf 117108525670547) (lf 1396146674501730326) (lf 16980385997) (lf 3227973)) (node (lf 10805813403) (lf 47834058006599) (lf 132506789404841) (lf 3482023)) (node (lf 1035927981531660455) (lf 13758980237) (lf 16175169712) (lf 102266795671606)))) (node (node (node (node (lf 9799024774) (lf 136351925076026) (lf 9799024774) (lf 9799024774)) (lf 15637749897) (lf 44535523155985) (lf 68727597867123)) (node (lf 96217938927759) (lf 132503030800529) (lf 118761685827734) (lf 3244315)) (node (lf 819742003734659206) (lf 101717040857256) (lf 6375989279) (lf 3473751)) (node (lf 10671579287) (lf 1035945575462789254) (lf 129207851638955) (lf 3391869))) (node (node (node (lf 13355901063) (lf 131955220676686) (lf 13355901063) (lf 13355901063)) (lf 129204361715851) (lf 50033618214931) (lf 1135041812513849524)) (node (lf 26939175854089) (lf 102816485367955) (lf 136904298930391) (lf 3309863)) (node (lf 32437673615379) (lf 1548349) (lf 16242229475) (lf 3539297)) (node (lf 123705863954577) (lf 50033081294923) (lf 13429788193594314162220) (lf 123154966773776))) (node (node (node (lf 13624270987) (lf 138553498501216) (lf 13624270987) (lf 13624270987)) (lf 11879686285) (lf 981902380739747986) (lf 2072701)) (node (lf 3422773267) (lf 12416622771) (lf 120410617757850) (lf 3473719)) (node (lf 120407194820755) (lf 1532079) (lf 127008761233574) (lf 3391851)) (node (lf 56628540203047) (lf 129206509461643) (lf 62129722695729) (lf 1294366))) (node (node (lf 43432789811215) (lf 97318524477583) (lf 1761367) (lf 8657969249)) (node (lf 2080563207) (lf 101717107957911) (lf 16980222109) (lf 3162443)) (node (lf 12684861581) (lf 47834057990151) (lf 136905372803273) (lf 3391859)) (node (lf 1384489) (lf 1695823) (lf 64329148555315) (lf 119858981978166)))) (node (node (node (node (lf 4764852231) (lf 1785946) (lf 4764852231) (lf 4764852231)) (lf 58827831877675) (lf 53331750412305) (lf 68727597867093)) (node (lf 113810124955787) (lf 32439284441139) (lf 53332287348809) (lf 3408159)) (node (lf 963870386419851398) (lf 33539064422427) (lf 12987084341976450662432) (lf 3391835)) (node (lf 1318945) (lf 7047028807) (lf 129758144315562) (lf 3408255))) (node (node (node (lf 109962438189190) (lf 123159664394326) (lf 109962438189190) (lf 109962438189190)) (lf 1053944578930204810) (lf 12470512451469814947858) (lf 13872528070710125199448)) (node (lf 44533509529617) (lf 133602945163411) (lf 1008925627905638600) (lf 3408175)) (node (lf 50031738740763) (lf 68723570860077) (lf 57731273252903) (lf 3309923)) (node (lf 123156108132496) (lf 58829174300683) (lf 139104127639757) (lf 86871887822876))) (node (node (node (lf 7453250302387237781643) (lf 131957099724906) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1433647) (lf 5973385299) (lf 1711438235534524476)) (node (lf 10403111059) (lf 12685090997) (lf 15101288605) (lf 3391803)) (node (lf 8043492070650799079562) (lf 1433759) (lf 62129454243881) (lf 3539307)) (node (lf 10847144912192706764806) (lf 1053962173263995018) (lf 13577380161132188991568) (lf 123155906297886))) (node (node (lf 43433863536651) (lf 11745419407) (lf 47834326425623) (lf 3227907)) (node (lf 30238650327059) (lf 12282388631) (lf 1135030266031079580) (lf 3408207)) (node (lf 18144022421519) (lf 12027736546106405347334) (lf 1080992019110232232) (lf 3178869)) (node (lf 3825606697) (lf 12322848423588720623686) (lf 1666395641519816754) (lf 131953610063926)))) (node (node (node (node (lf 9597689991) (lf 1966192) (lf 9597689991) (lf 9597689991)) (lf 58827831861259) (lf 62128917192777) (lf 139104933028083)) (node (lf 113811198697607) (lf 32439284424723) (lf 66526963769429) (lf 3522847)) (node (lf 5973155873) (lf 1414163272302936090) (lf 15101264032) (lf 3539291)) (node (lf 2214846481) (lf 14564270279) (lf 68727060930667) (lf 3539327))) (node (node (node (lf 2885804043) (lf 128657491050586) (lf 2885804043) (lf 2885804043)) (lf 7315234859) (lf 118211795902611) (lf 136905641238745)) (node (lf 792713258540826760) (lf 1089973376486105234) (lf 1558297154224275530) (lf 3522863)) (node (lf 87421711769747) (lf 139100906021045) (lf 1612345848116068390) (lf 3424615)) (node (lf 1482921) (lf 120410416455883) (lf 139104396091565) (lf 119857237147676))) (node (node (lf 112709673787531) (lf 1360113478899417126) (lf 14564368595) (lf 139104597409980)) (node (lf 14161240211) (lf 31339772796967) (lf 14698520733) (lf 3309885)) (node (lf 1286173) (lf 1745097) (lf 13282196222757367775272) (lf 3342701)) (node (lf 127005875364007) (lf 7315529805) (lf 13577380161131920359472) (lf 136350046027806))) (node (node (lf 43433863667727) (lf 62125695688745) (lf 12617996332616565440534) (lf 3350935)) (node (lf 47830836371463) (lf 1515577) (lf 6510338135) (lf 3539279)) (node (lf 10551960966121102983182) (lf 127008023060679) (lf 59930564976683) (lf 3252619)) (node (lf 12416524455) (lf 113813078204559) (lf 134706483716275) (lf 113262180548666))))) (node (node (node (node (node (lf 1138823) (lf 128655343566906) (lf 1138823) (lf 1138823)) (lf 15637815465) (lf 113813011087502) (lf 134156727763122)) (node (lf 87420906365063) (lf 132503030849705) (lf 118761685926086) (lf 3383707)) (node (lf 118208171532423) (lf 8120639543) (lf 6376087583) (lf 3359063)) (node (lf 10805829783) (lf 127008023044231) (lf 130307900334283) (lf 3187075))) (node (node (node (lf 11208351879) (lf 123159127523406) (lf 11208351879) (lf 11208351879)) (lf 129205167038635) (lf 63228026200147) (lf 139104933028053)) (node (lf 7600842271574581174406) (lf 11289920813158069854226) (lf 123709622509781) (lf 3309861)) (node (lf 32437539397651) (lf 12550824107) (lf 194621209395299) (lf 3473761)) (node (lf 6509830161) (lf 15638012041) (lf 68727060930605) (lf 1179664))) (node (node (node (lf 13624254603) (lf 128657893703776) (lf 13624254603) (lf 13624254603)) (lf 12684992683) (lf 133605092909203) (lf 136905573990584)) (node (lf 1543675923) (lf 4094107701) (lf 14698569883) (lf 3359031)) (node (lf 120407060603027) (lf 139100905906333) (lf 127558852821158) (lf 3309929)) (node (lf 56628003282983) (lf 129206375243915) (lf 1974385) (lf 136349911810076))) (node (node (lf 25839664226311) (lf 11879702699) (lf 2007253) (lf 8658067553)) (node (lf 116560313360530) (lf 1396146124410372118) (lf 15101173917) (lf 3293509)) (node (lf 10537361549) (lf 56630151028807) (lf 136904835915977) (lf 3506545)) (node (lf 1035923583082487942) (lf 1941709) (lf 16175136944) (lf 1490998)))) (node (node (node (node (lf 1105927) (lf 138550948364346) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 53331750412361) (lf 66528306159669)) (node (lf 113810124972175) (lf 797232803100295312) (lf 118211594469526) (lf 3490077)) (node (lf 963857191810515078) (lf 1531963) (lf 1843297) (lf 3490135)) (node (lf 10671579279) (lf 1646665) (lf 129758144512202) (lf 3416479))) (node (node (node (lf 13356032135) (lf 136353267253326) (lf 13356032135) (lf 13356032135)) (lf 129205167022219) (lf 63227757748243) (lf 1135043461982617780)) (node (lf 26940249612303) (lf 133603213615283) (lf 136903762043081) (lf 3162411)) (node (lf 50029859659795) (lf 33539064504349) (lf 16242262243) (lf 3162467)) (node (lf 123705863938193) (lf 58829174317131) (lf 139104396091627) (lf 126453501706256))) (node (node (node (lf 11476885643) (lf 128658296356966) (lf 11476885643) (lf 11476885643)) (lf 15906250925) (lf 1089988771796639890) (lf 68727329366077)) (node (lf 5570256915) (lf 12685058227) (lf 15101288661) (lf 3506487)) (node (lf 120407194820747) (lf 1532063) (lf 1908841) (lf 3441003)) (node (lf 56628003266567) (lf 129207314768011) (lf 62129722499121) (lf 113260301500446))) (node (node (lf 43433863553039) (lf 11879702671) (lf 48934106587207) (lf 3162371)) (node (lf 3691241495) (lf 12416639143) (lf 1135030266031145164) (lf 3244363)) (node (lf 6936696433977169445004) (lf 56630151012359) (lf 136905372803241) (lf 3424627)) (node (lf 3288670247) (lf 44535523139599) (lf 64329148424243) (lf 123157516910646)))) (node (node (node (node (lf 2617434119) (lf 1835104) (lf 2617434119) (lf 2617434119)) (lf 32438747488267) (lf 62127843434513) (lf 68727597867061)) (node (lf 113811198697611) (lf 63225610018867) (lf 66526963769431) (lf 3440927)) (node (lf 5972877333) (lf 32439015923739) (lf 12987084341976450596896) (lf 3440987)) (node (lf 2214846493) (lf 5973352521) (lf 1062978719843958954) (lf 3441023))) (node (node (node (lf 1138699) (lf 131955757547606) (lf 1138699) (lf 1138699)) (lf 1417261) (lf 12470512453668838203410) (lf 13872528070710125199416)) (node (lf 88520417992841) (lf 133603213598867) (lf 1117012018962530504) (lf 3440943)) (node (lf 50031738707987) (lf 68723570860061) (lf 56631493189671) (lf 3342691)) (node (lf 368681) (lf 58829979607051) (lf 139104127639725) (lf 102265050841116))) (node (node (node (lf 42333143965709) (lf 138554169589866) (lf 42333143965709) (lf 42333143965709)) (lf 26941189349391) (lf 7852433491) (lf 1711438235534458940)) (node (lf 12013723795) (lf 12416622741) (lf 16980336853) (lf 3506491)) (node (lf 8043618172539944263826) (lf 102266796621982) (lf 66527500754985) (lf 3178861)) (node (lf 127005338443943) (lf 1679437) (lf 13577380161132188991536) (lf 126454441230366))) (node (node (lf 25840603750407) (lf 792729753094504590) (lf 12617996333166656897094) (lf 3260675)) (node (lf 47830836371475) (lf 100617327796375) (lf 1135026967093543068) (lf 3440975)) (node (lf 17044242358287) (lf 118211393167559) (lf 1117020816129196200) (lf 3228021)) (node (lf 7046832169) (lf 12322848423588720623630) (lf 1666395641519685682) (lf 136351656640566)))) (node (node (node (node (lf 10134560903) (lf 1982578) (lf 10134560903) (lf 10134560903)) (lf 10994520702001000833034) (lf 53331750363153) (lf 136905641320661)) (node (lf 113811198828687) (lf 63225878470707) (lf 6510288981) (lf 3178789)) (node (lf 10330573028833030750216) (lf 1414162721943142426) (lf 1859683) (lf 3318163)) (node (lf 6509830175) (lf 15638012103) (lf 62129722712141) (lf 85771570872336))) (node (node (node (lf 5033287691) (lf 131956025983066) (lf 5033287691) (lf 5033287691)) (lf 4094042157) (lf 133605361361107) (lf 136905641238713)) (node (lf 792721505079378060) (lf 1482805) (lf 1558297154224275482) (lf 3244337)) (node (lf 87421711769739) (lf 103916399599773) (lf 1612345298024710182) (lf 3457383)) (node (lf 1482925) (lf 129206509478091) (lf 132507057627309) (lf 123155772080156))) (node (node (lf 95118293082253) (lf 1360113478899417102) (lf 1745107) (lf 1056863)) (node (lf 14161436819) (lf 30239992635415) (lf 16980336797) (lf 3350935)) (node (lf 33537319477275) (lf 1745101) (lf 13282196226605859799080) (lf 3285391)) (node (lf 127005338427527) (lf 5436448781) (lf 132507057856689) (lf 138549069316126))) (node (node (lf 81605370651179753903570950) (lf 62125695688721) (lf 119311441748167) (lf 3449251)) (node (lf 47832447049751) (lf 3825655861) (lf 6510338127) (lf 3162451)) (node (lf 10551960966121102950414) (lf 118210990497927) (lf 1630362445917470794) (lf 3375481)) (node (lf 11342766217) (lf 13893189830) (lf 134706483585203) (lf 117660227125306))))) (node (node (node (node (node (lf 1204359) (lf 131953878499386) (lf 1204359) (lf 1204359)) (lf 12416524425) (lf 53331750412365) (lf 133605831098546)) (node (lf 96216999387271) (lf 132503030849681) (lf 972895731106496662) (lf 3211535)) (node (lf 118209782210711) (lf 136901614297269) (lf 6376054863) (lf 3408215)) (node (lf 10805829775) (lf 963883583378350214) (lf 130307900334251) (lf 3219847))) (node (node (node (lf 13355835527) (lf 126457662455886) (lf 13355835527) (lf 13355835527)) (lf 129204227498123) (lf 63227623530515) (lf 139104933028021)) (node (lf 7600842271574514024582) (lf 11289920815357093109778) (lf 136903762043093) (lf 3326245)) (node (lf 32437539397643) (lf 12550824091) (lf 133606435250403) (lf 3490145)) (node (lf 88521357631633) (lf 1044953874296258696) (lf 13429734148749316948012) (lf 113259361976336))) (node (node (node (lf 10403045515) (lf 131956428636256) (lf 10403045515) (lf 10403045515)) (lf 15906218155) (lf 133605361344659) (lf 1121530463204868280)) (node (lf 3422740499) (lf 7852204085) (lf 14698504347) (lf 3408183)) (node (lf 102814874558603) (lf 851282596235411612) (lf 1044962122311188646) (lf 3342697)) (node (lf 56628540153895) (lf 129207314800843) (lf 70926084186217) (lf 100066161770526))) (node (node (lf 43431850270727) (lf 97318524510351) (lf 1745045) (lf 8658034801)) (node (lf 1237015) (lf 12416639155) (lf 16980385949) (lf 3342661)) (node (lf 10805813389) (lf 56630687899719) (lf 136904835915945) (lf 3539313)) (node (lf 1035927981128999046) (lf 1679501) (lf 132506990739632) (lf 113261912113206)))) (node (node (node (node (lf 1543626759) (lf 1687630) (lf 1543626759) (lf 1543626759)) (lf 32438747504683) (lf 44535523123217) (lf 68727329415253)) (node (lf 113811198713999) (lf 1080961229026328744) (lf 1777753) (lf 3522845)) (node (lf 963870386419851410) (lf 33539064487979) (lf 53332287299617) (lf 3539287)) (node (lf 10671546511) (lf 5436416071) (lf 129758144512170) (lf 3359103))) (node (node (node (lf 7305658333200028598407) (lf 138552290541646) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 837765199746654346) (lf 63228026183699) (lf 2039929)) (node (lf 44532435656719) (lf 133602810945683) (lf 136904298930389) (lf 3309867)) (node (lf 32437673615371) (lf 68723570860085) (lf 1892455) (lf 3228003)) (node (lf 88521290514576) (lf 58829979639883) (lf 132507057873101) (lf 128652524994576))) (node (node (node (lf 13624369291) (lf 131956831289446) (lf 13624369291) (lf 13624369291)) (lf 15906349229) (lf 1089990970819895442) (lf 1711438235534524524)) (node (lf 5570453523) (lf 12148170901) (lf 15101288653) (lf 3522871)) (node (lf 120409073868947) (lf 1499311) (lf 66528037642343) (lf 3457387)) (node (lf 56628540137479) (lf 1053962173398221003) (lf 70926084153425) (lf 117658348077086))) (node (node (lf 25840603750411) (lf 11745452199) (lf 48934106587159) (lf 3187075)) (node (lf 5838725143) (lf 12416639127) (lf 1008926177527169180) (lf 3342667)) (node (lf 1302559) (lf 56630687883271) (lf 132506789159081) (lf 3473779)) (node (lf 3825541159) (lf 44535523106831) (lf 63228563054643) (lf 126456051843126)))) (node (node (node (node (lf 4764917767) (lf 1884262) (lf 4764917767) (lf 4764917767)) (lf 58827831894059) (lf 62128917192781) (lf 13724918087124272185396)) (node (lf 96217938911367) (lf 63225878454323) (lf 6510288983) (lf 3473695)) (node (lf 3825475607) (lf 1414163272303001642) (lf 106390194929471083827036192) (lf 3473755)) (node (lf 18144022470673) (lf 7047094345) (lf 129207784521898) (lf 3473791))) (node (node (node (lf 1006739467) (lf 136353804124246) (lf 1006739467) (lf 1006739467)) (lf 3288703019) (lf 120410953392339) (lf 13872528070710125068344)) (node (lf 97317584773263) (lf 837769598330101906) (lf 1117015867454554312) (lf 3457327)) (node (lf 50031738707979) (lf 11658900734476825231388) (lf 1612345848116297798) (lf 3359079)) (node (lf 160532187676712) (lf 12175328513094859710474) (lf 130307900154029) (lf 1277980))) (node (node (node (lf 86321394720907) (lf 136355548954736) (lf 86321394720907) (lf 86321394720907)) (lf 26941189316623) (lf 7852466261) (lf 16980549869)) (node (lf 14161207443) (lf 16443187381) (lf 14698586269) (lf 3522875)) (node (lf 8043618172539944263818) (lf 178126521466952) (lf 66528037642281) (lf 3244397)) (node (lf 127005875314855) (lf 5436448843) (lf 13577312604388730732592) (lf 128653464518686))) (node (node (lf 43432789794823) (lf 1450033) (lf 12617996333166656897046) (lf 3293443)) (node (lf 47832446984211) (lf 12282290327) (lf 1135030265628426396) (lf 3457359)) (node (lf 86441664234464075638292494) (lf 127007486189767) (lf 1117024664621220008) (lf 3277173)) (node (lf 7046897705) (lf 12322848423588720590862) (lf 1666395090623021106) (lf 138550679928886)))) (node (node (node (node (lf 11208302727) (lf 2031736) (lf 11208302727) (lf 11208302727)) (lf 10994736881380184383498) (lf 62128917192721) (lf 136905641320629)) (node (lf 6420178585566483398790) (lf 63225610002451) (lf 66526963769417) (lf 3195173)) (node (lf 1269787) (lf 12685107379) (lf 63229100089443) (lf 3375457)) (node (lf 53328528793617) (lf 13490512009) (lf 62129722712109) (lf 86871082516496))) (node (node (node (lf 2885902347) (lf 136354072559706) (lf 2885902347) (lf 2885902347)) (lf 7315267629) (lf 133604958691475) (lf 136905641107641)) (node (lf 792721505079378056) (lf 3825639475) (lf 1558297154224209946) (lf 3162419)) (node (lf 102815008792731) (lf 139100906021037) (lf 128108608643271) (lf 3506535)) (node (lf 12081004712) (lf 113813212455051) (lf 1080994218401956012) (lf 126454307012636))) (node (node (lf 112710479126669) (lf 1360113478899384334) (lf 16443416787) (lf 25636634718)) (node (lf 7748434236364146507923) (lf 1396146674501828646) (lf 16980386005) (lf 3547567)) (node (lf 10478020867438799962132) (lf 14228750536) (lf 136905372803303) (lf 3375473)) (node (lf 127005875298439) (lf 1679563) (lf 16175169768) (lf 1425454))) (node (node (lf 87420906365067) (lf 11216124826914660876304) (lf 119311441748119) (lf 3482023)) (node (lf 47832446984199) (lf 66524279136309) (lf 6510338079) (lf 3277139)) (node (lf 10551960965571011592206) (lf 127008023109831) (lf 1630362445917470762) (lf 3424633)) (node (lf 15637749927) (lf 113813011087502) (lf 133605898215603) (lf 119859250413626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f8242dc4410909 0x1f7a3f0c7ab04fa 0xfca42ec7a504fa 0x121242fc41109fa) (w 0x1a412e486186c2 0x21963c8873690c7 0x1ad2348c7910d21 0x128c42348678f02)) (q (w 0x4cc0bc486990ae 0x21b6024809e90d7 0x1dfa437c08f0801 0x149c2a1477f8f02) (w 0x21ce3c0872290e3 0x1c7a43ac54f0c65 0x21e60be88778d22 0x21ee342878f0cbd))) (q (q (w 0x1e3a43ec7910ef9 0x21fe38f878f8f22 0x220e28b88818cbe 0x21d429b88650ef9) (w 0x1e4436848858a9e 0x1f6420f879e8da3 0x222633f873c910f 0x1e3c3be488b8a7a)) (q (w 0x21d4446c65f0f1f 0x21f643e86c490eb 0x100a447c1ff0aed 0xefc00548918046) (w 0x224e1ba838106be 0x1a6a44ac7910ebd 0x1dec3ab48978d06 0x22661ab85a90dc6)))) (q (q (q (w 0x163244dc1cb04b5 0x1e6432f489d8bf2 0x197c341879a913f 0x1d8c34b469b8d36) (w 0xd8420148a18d6e 0x2296099817a9147 0x2a453c21704b9 0x1e1435f48a9856a)) (q (w 0x1afe0db82a50d3a 0x1942455c2d70c59 0x22b63308615065e 0x155e13d85570ba9) (w 0x5ea44ac8950e6d 0xb2c15b48af9142 0x914123865a9163 0x205426888209167))) (q (q (w 0x16b42ef48b59026 0x22e630d8604916f 0x1c8245dc5ad0b19 0x1c9a45ec78b0f1a) (w 0x1d8c37b48bf8e52 0x1be2460c7970def 0x1ae635c86f98e52 0x1452461c67d0d91)) (q (w 0x1e4438848c590ee 0x1b52463c71f0e23 0x1e3436948c98d02 0x1c62465c6930da7) (w 0x19ec37348c99192 0xff2466c6a706ae 0x1e5432f48cf86fe 0x138c26f835e8f2b))))) (q (q (q (q (w 0x234e1e4880e91a3 0x97c46ac67f0d6d 0x205427d881091af 0x55c004815491b3) (w 0x1f2c284881082ab 0x52c0a6800a82af 0x23763c886c491b7 0x1a6417186810d99)) (q (w 0x23863c0870891bf 0x239623c88e38d2a 0x1a52382c7910e09 0x1a0c3b348e79186) (w 0x1d8c3cb47678bb6 0x97c35bc65f0d6e 0x23ae34186ba91d3 0xd7a476c70f04be))) (q (q (w 0x12543fa48ef89b2 0x1c7a478c7ed0fd2 0x1e343c547058e0a 0x1a06340869891e7) (w 0xd5a0bbc8e502ed 0x19ec35346998dc2 0x186c322467b836e 0x23d624184048d4f)) (q (w 0x23de40780930015 0x180a47cc2290b25 0x149c2c748fb8c36 0x1bc63c886f091fb) (w 0x1e3438948ff8e3e 0x12f4481c7071203 0x241e330881e920b 0x1924484c56b11a1)))) (q (q (q (w 0x243630d86409217 0x1a5a487c667103d 0x198442449118dee 0x19a440f49138cca) (w 0x219c3644915902a 0xff4025809e90cf 0xf7c1af49178806 0x5f248dc3fd1233)) (q (w 0x1e0437a491d91ca 0x24862a7853a923f 0x5f2491c51f0fad 0x1642492c25f1142) (w 0x16461de82210b6e 0x1792493c43b0911 0x1e62494c1f903fe 0x1a6c0be47998e52))) (q (q (w 0x24b61d085e49257 0x164a497c67f0ec1 0x1d22498c245049e 0xe0c20147498f22) (w 0xcd410b831a8f23 0x24d621084ca9267 0xa3249bc7810ed9 0x7ec0f149398402)) (q (w 0x24ee1c0802e83c7 0x18e249ec7490f11 0x404005493f8efa 0x23743c44941820a) (w 0x98443382de91bb 0x19b24a1c29d042e 0xc34e89458f0a 0x84410c8947836e)))))) (q (q (q (q (q (w 0x252e25186369293 0x1daa4a6c60b0fb5 0x85c130494f8f1a 0x1dac3c6873892a3) (w 0x25364a687dc8ed7 0x19b6337866d0005 0x17d2337c02b0805 0x2ac13049538c16)) (q (w 0x19f434486b5023a 0xb8c36286c90d0a 0x2ae07883050932 0x476171887d0c71) (w 0xb8a33ec78d0d65 0xd8424346898396 0x1a0e34186d68d8b 0x252a364c51d0b19))) (q (q (w 0x72c29e46d7860a 0x19fe33f86ca9297 0x2556026804f0b2d 0x165a4abc3c70809) (w 0x24fa4acc0490096 0x153c31c493f8a9e 0x25762d6858e92b7 0x1d3a477c4d511dd)) (q (w 0x19fc39e495f8ec6 0x1cf614e83188cff 0x1b1c4b0c78d0e95 0x1db43c0874c92c7) (w 0x25962f8857d0edb 0x177a4b3c683062d 0x7042a349698ac2 0x19f633e874a8a8f)))) (q (q (q (w 0x1bf23a5c58304ba 0x1baa37ec6e10f0a 0xf1c26546eb8f0a 0x55c04e87de92d7) (w 0x256e32e895a92db 0x7a24b7c59b0ca9 0xddc200809d06a2 0xb426684cf06be)) (q (w 0xf1c4b8c15711b2 0x14044098507101e 0x203c1e383fd1022 0x204428088130a0e) (w 0x25d61fe880e92e7 0x19024bbc8110a0e 0x177c40d49798a9a 0x25f60c3851a92f7))) (q (q (w 0x203c28089711025 0x25c64bb88110a0e 0x100a4bfc305103d 0x2044283880f005a) (w 0x260e1bb84029303 0xd4c0f484cd06be 0x23644c083bb06a2 0x141c407897102ae)) (q (w 0x260640885011026 0x206c28e885d0e95 0x7fc49482170a86 0xd340f481e10ff2) (w 0x2344b683fb06a2 0x2604031809d0132 0x2044283880f02ae 0x25c41d489731032))))) (q (q (q (q (w 0xdd4252835e8e97 0x110c4b8c48d0912 0x204c1e483bb0016 0x204a4b9c7cb0a0a) (w 0x1f2c00585050792 0x25ca4c0c1070206 0x25ce3a5898106a2 0x12244c0c39b0711)) (q (w 0x1f2a4c3c48d130b 0x262e285898986a2 0x26224b9c973101e 0xdd4245498d89fe) (w 0x11741af498f8952 0x264e4c789711323 0x25ce4c689731029 0x262c4c6c403101d))) (q (q (w 0x25cc4cac025005a 0x265e22084ca92e7 0x12224ccc59b0bb1 0x1e0439d499b8a32) (w 0x26761bf84048f03 0xdd44cfc4cf06bd 0x10024d0c3fd086e 0x268440749a3808e)) (q (w 0x26961ba835e9343 0x132c02384cf07fe 0x26a62678970934f 0x13344d3800b0206) (w 0x141440a88131342 0x203c1a887cb09fe 0x1d2c4b989951316 0x262e19a87b692e7)))) (q (q (q (w 0xdfc4cac35303d1 0xa4016848c934f 0x26b6230835e9357 0x1f2c4d588db0995) (w 0x13e427f89af9026 0x10024d8c74b102a 0x13344cf49b3813a 0x14144dbc813136b)) (q (w 0x26cc1fe87cb06ea 0x233c4d8897303d2 0xb41ff49b18e96 0x26c64d889b9804a) (w 0x203c2858503135d 0x203a4d7c74b1362 0xdd41fe49b1931e 0x23da4dec80f1377))) (q (q (w 0x101247bc80f0132 0xb424549a7934e 0x1f2c47b89a70052 0x204c2818505101e) (w 0x1d2c21b843b094a 0x1f2a4d3c9af12e6 0x7a440989b30a0a 0x203c46789b91342)) (q (w 0x26864d789730e96 0xdec0ff81fd074d 0x12a41a981e903c2 0x269c4b984cf06be) (w 0x140c409850b0f96 0x267a0fec74b1342 0x140c40989a70952 0xb4245874b1342))))))) (q (q (q (q (q (q (w 0x7f63a581fd0052 0x110c4d0c8f70801 0x13fc409880f0f96 0x7f440a84f909fa) (w 0xd7a0fec74b135e 0x204c1dd89a7899a 0x1f2c27f8505102a 0xdfc1ba81e906a6)) (q (w 0xb40fe89730e96 0x2c1e1835e935f 0xdec4cd8443086e 0x236c0c8835303d2) (w 0x190440f49b9805a 0x269a4dfc6090c16 0x25041e1899506f6 0x1f2c40a88131372))) (q (q (w 0x203c28584fd0a06 0x7f44b9874b135e 0xe6c2444995805a 0x110c1fd8984934f) (w 0x2616016804b0016 0xdec24484a51231 0x204c4a08443130a 0x13f428187cb102a)) (q (w 0x12c407800b0a16 0x1d2c016899507f6 0xeec1af498583fa 0x142c40a880f094a) (w 0x121408087cb09fe 0x7f43a58443091a 0x14b42a14995930a 0x111421d835f077a)))) (q (q (q (w 0x25040f0848d03fe 0x141440787cb013a 0x25cc4ca88130a06 0x7f4025800b130a) (w 0x25044c749af8e96 0x14141e888150f96 0x7f43a584b909f2 0x13fc40a49b986b2)) (q (w 0x121408084a90f96 0x26e44098443091a 0x2c4c2874b135e 0x7a24d7c1fd0096) (w 0x7a64b989af04e6 0x265440985031319 0x265600581e9130a 0x7a44c2850b1319))) (q (q (w 0x20542548486935f 0x203c1e884fd0886 0x26bc3e589410806 0x1d2c005899506b2) (w 0x26560f4898503fa 0x12a44c284c30909 0x204c3a584fd102a 0x26144c681fd0a06)) (q (w 0x234c40949af83d2 0x100a469c4f909fa 0x7a60f489b9930a 0xd7c21b84a50909) (w 0x1d2c28188130786 0x234c40a89af130a 0x203a1e1c1fd132a 0x26e20f4c3c303d2))))) (q (q (q (q (w 0x250a1e1c1e9004a 0x1fe43ef881900da 0xd4c18283c10f4a 0xd7c40f81ab069a) (w 0x12a42558191103a 0x122c21b84c90882 0x1f943a581c11356 0x944c281fd12e6)) (q (w 0x142c3e581e90052 0x140c40984fd102a 0x25ea0f4c3c3101e 0x1df431c895b0a9a) (w 0x8142ba41fd8d0a 0x204a1e1c5df0bc6 0xef41e0880f0a06 0x1294254835e8e97))) (q (q (w 0x205440884891287 0xf4427e85070992 0x2052264c04f101e 0x140427c88111326) (w 0x1d2c26483c71026 0xf7c26383d28993 0x1326264874b809e 0xf4a4adc3810919)) (q (w 0x130c4cd497387be 0x205440988110322 0x13f428185070f96 0x24ea4bdc4c90a16) (w 0xd7c005848b0746 0xf2421b84431126 0xe6c4d648938776 0x224c49dc48d0912)))) (q (q (q (w 0x25ec40783bb03d2 0xb8c433825a9127 0x2ae07883050156 0x182417188dd0ca5) (w 0x207c324864105f6 0xe7440b81cb0156 0xd7c19a840306ee 0x197426688b50a32)) (q (w 0x3c40c984fb0972 0x2376258835e90cf 0x219a4c2c39b06bd 0x1f943db87a5042e) (w 0x6a40d587f90fbe 0x6441a6835306a2 0x224c40888d902ae 0x13241e383bb1032))) (q (q (w 0x264a264c97b101e 0x13e4408881507be 0x203c26488130a02 0xd7448d44c992f6) (w 0x13241fd886786b2 0x204c28088111326 0x121e4a184869127 0x130c243897d02ad)) (q (w 0x13241fd88930776 0x85c0e580aa9237 0x15243fc87e5102e 0x207c1a683510342) (w 0x1e9448d83a10962 0x20440ab896d011a 0x13343db835f090e 0xfec0f484c309a6)))))) (q (q (q (q (q (w 0xf1c40c83bb0992 0x110c47b40ab9126 0x13e427f88130f96 0x236440a848d03d3) (w 0x13241f583fb0156 0x204c261848c8157 0x203c28388110a06 0xf7c4a144878156)) (q (w 0x9c00584430912 0x2054264804b090e 0x2044281881309fa 0x2ae055880f0a0e) (w 0x1fe2243c9430915 0x2ac1fe44c9842e 0x133c2434893901e 0x13f428188151026))) (q (q (w 0x121e05589771126 0x190432482d70c55 0x55c28589b09127 0x36c4d4491b8f96) (w 0x11c46d800b02ae 0x121c0558401004e 0xdf44da496d9026 0x141c3e5881111b6)) (q (w 0x121c4b6880f0a16 0xd443f2496d9026 0x1da42fa829d12ef 0xcd432987890d0a) (w 0xd343fc46858cba 0x10844df86850ed3 0x2ac4cb8489103a 0xe741cd84d30f6e)))) (q (q (q (w 0x133c1af891b090e 0x25f42004685899a 0x1a144088507101e 0x133c1af839b1236) (w 0x121c05588b5099a 0x1a164b688130a1a 0x85c28e858f1031 0x1cdc130853d041a)) (q (w 0x207c18281fd0d62 0x123c4a184ab07ca 0x18c0c381cb0a36 0xd4420087f90fca) (w 0x121c1b0865d069a 0x14143e589b30fbe 0x140c40788cf102e 0x2ac34285011022))) (q (q (w 0x10040f484ca83fb 0x13fc3e5838111b6 0x203c27c88130156 0x2364243881509fa) (w 0x24c47a40ab83fa 0x13fc3e5894111a6 0x2ac40a84fd101e 0x2504469814d0996)) (q (w 0x2ac40a84ff0f96 0x7f604181ae83d3 0xdd424284c31379 0x250c266835f07d6) (w 0x2062243c1e9099e 0x1a1640b865d8a3e 0x250c358c1850a35 0x142c3e581e9099e))))) (q (q (q (q (w 0x7a60558487101e 0xc2a243c6b10155 0x121c3e547378372 0x234e33f82e2890f) (w 0x141424348f58a76 0x7a440984f9102a 0x246e3048640890f 0xb2c185496d8a9a)) (q (w 0x250c1df83fe92f7 0x205440784870902 0x140c47b894109f2 0x204c28287cb0202) (w 0x15ca0f4c0ab03d2 0x121e32086450412 0x2aa4bec3530fbd 0x26560f48157030a))) (q (q (w 0x100a4cdc95f0b01 0x265428d839b031e 0x13341af81570156 0x2364283880f0776) (w 0x7a440885011026 0x2ac06b89a0831f 0x2044283880f02ae 0xffa46cc18f03d2)) (q (w 0x62646d81890056 0x2ac0c488d90995 0x204c283880f02ae 0x63c0f488110a02) (w 0x55e3b386ba8157 0xd5c00189450dc1 0xa4c14d89468313 0xd7425a851a831f)))) (q (q (q (w 0x23340db41e986b2 0x1b8633288208d77 0x13ca3b3c39b070d 0x145a278c4f106ba) (w 0x1ca43b244f3883e 0x233622084888ecb 0x10f446cc4650c01 0x26561e383fc928b)) (q (w 0x26862b884ad0c81 0x26a632082090c89 0x2ea4d3c9a70919 0x42400549ab87ce) (w 0xf7c26549af8206 0x142407781789363 0x26f615886069373 0x18da4e0c78d0d25))) (q (q (w 0x182c3c7c65f0f1e 0x271644085129387 0x12ec4e3c9010f25 0x13e433289c98cbe) (w 0xeac1d881889397 0x232e465831a8757 0x5f24e6c4ab0911 0x17024e7c2e111ce)) (q (w 0xc542fb49d187ca 0x166c2be49d38b06 0x841cf803293ab 0x17924ebc207073f) (w 0x270438949d98abe 0x4cc25f886b0e27 0x1e5e3cb865e9383 0x15342f249db8ec6)))))))) (q (q (q (q (q (q (q (w 0x237625788dc93bb 0x277e1d78123097d 0x17942ef824d13a1 0x1c64394889e93a3) (w 0x1d3c3b1871693c3 0xebc3a7c5830976 0x278e09081788ec7 0x26e4077849711c9)) (q (w 0x2f400d803293cb 0xdfc24649e78182 0x13e02789a293d3 0x1c642f887290ee1) (w 0x19e436e86ee9347 0x1632377c003076e 0x27b61de89eb8b66 0x1c9a4f7c08d0805))) (q (q (w 0x239c17047278eca 0x1c2443985128ecb 0x21ce20885d28e13 0x3f4472c8e502f1) (w 0x75c2b1854493e3 0x27ce20685168ac7 0x1c324fac5250a6d 0x1e6623c865f0f32)) (q (w 0x197a4fbc69b10d5 0x1e343c949f98f26 0x193c3c5c65f0f16 0x1b9e37383568f1b) (w 0x5e23c9c7890ca1 0x22c432249fb8d36 0x1d864ed876093fb 0x1ca438649db8ba6)))) (q (q (q (w 0x1e6607e87988e1b 0xadc4ffc009045d 0x280e341879a9403 0x2a502c65f063a) (w 0x1b7c3674a078796 0x197c170879b0d9f 0x282e07883051413 0x2836242802b0911)) (q (w 0x283e200802707f9 0xc62508c8810a21 0x1b3c1724a13866a 0x28341c48484942b) (w 0xd842478484942f 0xff4507838a9433 0x287618486489437 0x281250fc4ab090d))) (q (q (w 0x3f40bc4a218266 0x28962a785369447 0x1c8e39188e108ed 0x1922513c3a90b2d) (w 0x28a62b3854503f6 0x1512515c2e70c05 0x180a516c56703ae 0xd5a517c61f0552)) (q (w 0x104450846e38dc6 0x151401683869423 0xe0c2a54a318a86 0x150c447854a9467) (w 0x28d62af8640911f 0x286a18ec1330639 0x28e61af8a37877a 0xd5a51dc133097d))))) (q (q (q (q (w 0x141432f46e58dca 0x28fe28e8600947b 0x180430382d10c59 0x223644686389483) (w 0x157244cc23f1131 0x7c629b853d03e2 0x8ba521c4ab142d 0x15b40df4a458486)) (q (w 0x10ac21183aa948f 0x292612185e28847 0x1c621abc6fd06ad 0x280c32f46fd8e52) (w 0x280e07e82e08e33 0x285a38cc7190631 0x1441e844a5894a 0x1cea525c58f0b1a))) (q (q (w 0xea42c6473b923e 0x28f443f8514923f 0x197c4e384bc90ff 0x28f6230851a938f) (w 0x217a526c36907e5 0xdfc2424a4f86d2 0x294e2af85de94a3 0x5ea460c8c10cbd)) (q (w 0x19a436b4a5580d6 0x21ae282886a8daf 0x155a52bc4f9097d 0x199c44245578cce) (w 0x13ce33584f2910b 0x279252cc4f91389 0x13fc43f49e589fe 0x19de33b800290ff)))) (q (q (q (w 0xa33cc6790005 0x19cc00146718ce2 0xe33a80028ce7 0x6da33ac69d036d) (w 0x1a840db469d8d3e 0x1a8635181b68d3f 0x197a0dbc6a5036d 0x1ca4346465f8f36)) (q (w 0x1a3e36f868e8d1b 0x1ab2351c7850e59 0x1e1c33846a58f0a 0x1a763c3869c8ce3) (w 0x1dd2356c77b0e5d 0x1dec33946df8ef6 0x1a7e3bd869e8ce7 0x1cc2371c77b0dc5))) (q (q (w 0x1d7400147298eba 0x1a863ae86a08007 0x19da380c71d0e01 0x1c7437246778e3a) (w 0x19e636e86788dcb 0x270236ec5091445 0x199452c471d8a0a 0x1cbe0ce89e48e5b)) (q (w 0x21fa398c5090f31 0xebc526475d8cca 0x1dee48086f28eeb 0x9340dc85750bc9) (w 0x4a450945758b82 0x1e1e17588b08f0b 0x180a3ccc3df0801 0x178a3cdc44b01ba)))))) (q (q (q (q (q (w 0x16e41e1487f87ca 0x1d863b085d89383 0x1b0a4f2c3130b01 0xeec50d4a138cee) (w 0x293636782e09447 0x236252cc1230db9 0x117c30348d988ba 0x24440bd4a5b8c06)) (q (w 0xf4a52fc3f914bb 0x100c1fe8a618096 0x179412685c094c7 0x3d433c45c18bbe) (w 0x299e0be8a6581f6 0x28fa534c61d1469 0x24bc2ec4a3f8842 0x29b628e860694d7))) (q (q (w 0x8c2537c6790e69 0x19e43814a718092 0x29d6210860494e7 0x29741fa4a778522) (w 0x29b252ec06b082a 0x26e2536c2910842 0x157c4e84a798246 0x1d862cd876094f7)) (q (w 0x1bd253ec3850015 0xeaa53fc5f1126e 0x1e2c32943ab885e 0x2a0e2cc864e9503) (w 0x3bc25e890308ed 0x1cfa542c4290932 0xda429b84bb0dfa 0x1bdc1fc4a87875e)))) (q (q (q (w 0x141c584029513 0x286c1e98a8b8096 0x1e142f684bc951b 0x91c2e145ed8ca6) (w 0x1634548c597151f 0x2a56073848a9527 0x1d1254bc0f108ed 0x19e43a34a998dca)) (q (w 0x2a762d68a4a9537 0x169c3acc6e50eb1 0x29bc29045a78482 0x15f44af870a953f) (w 0xebc1b4851f08ea 0x12c0054aa18852 0xda403581769547 0x2a961b0895682ef))) (q (q (w 0x16962d285a30d75 0x6fa553c59b0ba5 0x1ba41b94aa985a6 0x157c51843738cf2) (w 0x2ab621084889557 0x14da2f6c1290bd9 0x24dc38a4aaf86d2 0x268e4d184ba9563)) (q (w 0x177a559c0270919 0x10842424ab58a9a 0x10ca55bc4bb06c2 0x10ce203835786ae) (w 0x15624e4c3af1391 0x19e4374455983ee 0x13a4275835e9573 0x2af628e85f69577))))) (q (q (q (q (w 0x1d6a55fc4210975 0xa240df475b8cf6 0x166c3274ac18516 0x121406b844e9587) (w 0x15842a14ac58916 0x14742f94ac786f6 0xd6c1bd8ac49593 0x2b360c284889597)) (q (w 0x2b1a567c37b0a85 0xe742ef4ad18a4e 0x2b562938a4095a7 0x180256bc5270b19) (w 0x152256cc6210872 0x188c3014adb86f6 0x18da56fc2a915bb 0x2a2acc6330ab2))) (q (q (w 0x1ccc2904637828a 0x16bc1e0858c95c3 0x2b96074867895c7 0x2a573c39b096d) (w 0xd842454ae98886 0x2bb633d874695d7 0x144a577c37b0909 0x152245ec653117a)) (q (w 0xdec2b089a705ee 0x2b0e3058ac295e3 0x1512579c149132d 0x144a57ac54b073a) (w 0x2ad429b47238e46 0x2b5c1ef8a4a95ef 0xe142454af98a4e 0x2bf6569848495f7)))) (q (q (q (w 0xb8257fc3a1116d 0x2bfc57e4b018522 0x195c2ef4afd8b5a 0x188c15686029607) (w 0x292c2fc865a8c47 0x2afe1d48abe960b 0x174a583c36908e9 0x10262048b098b46)) (q (w 0x2c2e1ac85610b81 0x17d2586c0e71559 0x2bfc28d4b0f8842 0x292c2b0852a9623) (w 0xd7a589c5ad116e 0x2a3a58ac4db09ae 0x2a3e2c6859707ca 0x122a58bc10515f5))) (q (q (w 0x220428a4b19820a 0x2c6e54c855a9103 0x15142a1802d03c1 0xbec2478644963b) (w 0x19241768b1c963f 0x177a176c5451452 0x3d423d4b218b5e 0x16bc2c64b23885a)) (q (w 0x2c9e2b5835e964b 0x2ca625684a706bd 0x2b3a595c5650a85 0x42457d4acf8aca) (w 0x2cbe2488510965b 0x28c62a1839b1461 0x28d4598c4651125 0x15ac4494b338abe))))))) (q (q (q (q (q (q (w 0x264450b4b3586b6 0x2ce610081be966f 0x19144d489311551 0x2cf62af82ec9677) (w 0x2cfe31383070c85 0x27aa355c6770d55 0x24dc2f849eb8782 0x153429d4b418f2a)) (q (w 0x19125a2c6411687 0xc240df4b47860e 0x178410086489693 0xa325a5c5ad0ada) (w 0x10941d54b4d8486 0x2c1e2148b068757 0x2c725a3c61f168d 0x111c3034b4f9452))) (q (q (w 0xbb629382ec96a3 0x5e25a9c2890bcd 0x10445534b5581da 0x187c1568604954f) (w 0x2d6626c8b2896af 0x186c32d834109dd 0x2d762dd865a96b7 0x16523cdc79b0c01)) (q (w 0x149c5674b5f8a3a 0x17b619a85ec96c3 0x150a5b1c2050ae5 0xe6c50d4b6586fe) (w 0xef41af4b6787fa 0x2dae123822e96d3 0x22461c088910915 0xd7c5b6c625090d)))) (q (q (q (w 0x2db61ad8b6c96df 0xede34c86eb076d 0x100a375c497152d 0xdfc46788911546) (w 0x2dc61e38a8e952f 0x2dce30882950be5 0xdfc54b80d70915 0xdd45624a9794a2)) (q (w 0x1242004b7586b6 0xf2c5bcc59716ef 0x2df61bb83fc96f7 0x2a592c3bd1649) (w 0x182c3294b7f9122 0x2e0e1ad84ee9703 0x71e2aa81c70a71 0x10025c2c0fd02f9))) (q (q (w 0xd8429b4b878752 0x2e2e01281e09713 0x1de637287790c2d 0x15225c6c3df1359) (w 0x1bf425f4b8f8a9a 0x18c2004b91913e 0xb2422b87789727 0x2e5e1ce83fc972b)) (q (w 0x12225ccc3cb0801 0x18025cdc4450206 0x2e543274b9d8c3a 0xef42004b958caa) (w 0x2e861f085de973f 0xff25d1c55f119e 0x15ac2e04ba5877a 0x12225d4c35f174f))))) (q (q (q (q (w 0x157c1764bab888a 0x28de1ac8a3685db 0x17925d6caff1359 0x92432d4baf8402) (w 0x29842014bb18bc6 0x15d2530c37f119e 0x2e842e0457587c2 0x15d62ba83c29743)) (q (w 0x26425d9c3a90809 0x1b041514bb587be 0x1b062b286408547 0x17025dbc7270a2d) (w 0xd841dd85370a9a 0x10125dcc4030802 0x86c2c14bbb8706 0x2efe0ef8a32977b))) (q (q (w 0x29425e0c45b089d 0x2f0e1bf848b01ae 0x223a5e2c1f90a91 0x6fa5e3c5430742) (w 0xddc5954bc98b76 0x2f2e17c83549657 0x190a5e6c1f903c1 0x16fa5e7c5670612)) (q (w 0x1c9c2ed4bd186ba 0x2f4e1bc84028e4f 0x6425eac42908ed 0x10a423a4bd78276) (w 0xdd4222848497b3 0x24fe43d893e97b7 0x240e25d890308f5 0x2cd2464c8c90635)))) (q (q (q (w 0xdd42424bdd8bd2 0xe6c5314bdf8882 0xe6c57f8a6297c3 0x195c3204be386b2) (w 0x15ac5f3c5df17cb 0x2fae313864497d3 0xd7a5f6c0ed0e39 0x12c44684bef88ca)) (q (w 0xc6a5f9c51b17e3 0x1b3c1714bf58d06 0xd7c1f285de97ef 0x19fe33f853697f3) (w 0x16925fdc24d0cb5 0x12f22d2c6150c26 0x149c44746158252 0xa406b800a911f))) (q (q (w 0x2ffe1c0848a97fb 0x165a600c4a30e59 0xcd432a4c038a4e 0x301e1c08402980b) (w 0x3026095812f0cf1 0x302e09681310ced 0x303627284e106bd 0x21ba607c3db0b55)) (q (w 0x82c3244c11877a 0x2f32609c39f13ae 0x1802135c02504d6 0x149c5e6c46308b6) (w 0x305e22d844a982b 0x24165ec84291209 0x267a60cc03d0ddd 0x3bc48e499f88c2)))))) (q (q (q (q (q (w 0x306e59088dc923b 0xf4260ec1d50a89 0x307e2cb858f07c2 0x2e405e8203073d) (w 0x82c1d289e6873f 0x7fc0f34c218182 0x2b5c2938a9083cf 0x308e1d0835e9523)) (q (w 0x30962938c151462 0x309e156861f0c05 0x178a51fca3f13a9 0x4a44994c298492) (w 0x48c282817a9267 0x30b61bb835e9857 0x11942434c2f89b2 0x2bde4448af69863))) (q (q (w 0xff2619c7810a71 0x2cc43204c358792 0x30de14e85f29663 0x191a3b5c76b0be1) (w 0x2ff42454c398c12 0x55c12f4bfd890a 0x30ee5e0848a82af 0xada61ec0d50015)) (q (w 0x30fe303860105a2 0x181a620c5a10ca1 0xb443034c438882 0x181a622c4410c02) (w 0x31162208c45056e 0x782623c9b11359 0x31262a1854b03fe 0xe044ad845b0915)))) (q (q (q (w 0x312e28e85828703 0x311e24489a7188d 0xdec6244c4d8886 0x165c5b5858c989f) (w 0x314633e858096d7 0x152a629c3a10a91 0xd8429e4c5586fe 0x31661bd835e98af)) (q (w 0x17da62dc37f1891 0x7144a34c5d8842 0xf9427741c5839a 0xa742fa4c5f8cb6) (w 0x318e2cc859298c3 0x1a9433a4c658752 0x17d64a785f48d4b 0xb7a633c8eb04b5))) (q (q (w 0xdfc2014c69853a 0x31b623e840298d7 0x31be1d0839d0915 0xc2a626c14b1899) (w 0x19144d48c7185a6 0x1224013898098e7 0x123c5754981891a 0x94013854a95d7)) (q (w 0x31de1bd848a98eb 0x1132631c20d18c5 0x72c421444d88ba 0x31ee1ce840298f3) (w 0x157c2a245c18b82 0xa4c197831698fb 0x32061bb8c5298ff 0xe2a641c37711a1))))) (q (q (q (q (w 0xe6c1c54c85873a 0x32262b585de990f 0xc942c785b5037d 0x19144d488b10596) (w 0x130c594879a9917 0x180430183250b2e 0x308c3214c8d8c36 0x322c6468c8f9162)) (q (w 0x186c301860101ba 0x165419182b69917 0x16cc32d83df059a 0x16d419f865a8647) (w 0x26a445882cb037e 0x2f3464545958c8a 0x180406e83230b2a 0x170a191c61b0c06))) (q (q (w 0xc2c0dc82010bca 0x163c1af83a10c86 0xc8c6478325184e 0x2f34301860101ba) (w 0x163c1f085968b2b 0x178c2a585729917 0x8bc23e826504de 0x16341e083c50f36)) (q (w 0x6ec0de864307ca 0x322c19282b71162 0x180406e859506b2 0x1e7a2cacbcd0c06) (w 0x1e9a646c06d00f6 0x323664687cd00d2 0x24aa647c4150bb5 0x31e43f64c9180f6)))) (q (q (q (w 0x324e07e847698f3 0x20543e5819f0f49 0x1f3409087b8833f 0x16c42c74c958ff6) (w 0x26a44bd8644992f 0x273a2cac6030b2a 0x58c27a49cf81fa 0x10444074c998a36)) (q (w 0x19ac4394c9b8ba6 0x259e4b3865e90e7 0x3276407807b0f95 0x87464fc6770d5d) (w 0x131422e844e843b 0x328e35185249943 0x22ae3018a5b1155 0x329604880970015))) (q (q (w 0x152a653caf5070d 0xda44084ca98a4e 0x149c2a24cab902e 0x32be22e844a995b) (w 0x163a658c4650c51 0x32d61108cb38b6a 0x32de209841f1055 0x148a65cc6f107e9)) (q (w 0x261a65dc67b0e6a 0x26a41854cbd888a 0xd845448716997f 0x10ec1af4a898976) (w 0x330e30d865a9983 0x1fba384c70917a9 0x12c4cb4cc58a3e 0x16fe1f285be998f))))))))) (q (q (q (q (q (q (q (q (w 0x307a664c54d0a89 0x182453a42298452 0xd641ad84f494eb 0x16fe2df865a983f) (w 0x332e2448a0d0215 0x146a666c247037d 0x104428a4ccf8326 0x334e2a785d499a3)) (q (w 0x14aa66ac28b037d 0x157c2f04cd78bf6 0x30a62dd8c288bc3 0x196a66cc53f0909) (w 0x179a66dc6270676 0x15b45d74cdd8402 0x337e31289a8975f 0x12fa670c5ad0cb5))) (q (q (w 0x1cec29b4ce3875e 0x1dae3b585368e77 0x113c56280070711 0x198c2cd89da8713) (w 0x33965948c1693b7 0x28ae2938a2b0b29 0x1eca673c2170afd 0xe6c4384ce98346)) (q (w 0x159c2a24ceb8742 0x33be222800a99db 0x33c630182a90b29 0xd7a5a7c34b169d) (w 0x8ba679c5af0ac2 0xd7a67ac1db0692 0xbdc2454cf78aca 0x33ee1e3840099f3)))) (q (q (q (w 0x244c425866910b1 0x1b8637088149227 0x222e28f888b0f2d 0x2e42481c4291205) (w 0x10a430a4b918252 0x126424b884899fb 0x20dc25188329093 0xe7450b48339092)) (q (w 0xd642e04837890a 0x33fe2b685e48b83 0x19225aac19516a9 0x2c6a680c485073a) (w 0x250c28d436386c6 0x340e03d87e69637 0x267a3f4c0ef0fd1 0x36c650499f8952))) (q (q (w 0x28ee2828a3a9943 0x2e024ccc6631331 0x198c4b74b818cc2 0x324e2848c9292df) (w 0x277a5eac50117a9 0x140c3ba49df8a06 0x29562858a548eeb 0x2292597c4fb165d)) (q (w 0x140c58348a58a0a 0x2c8e2848b22960f 0x2e1253cc19514f1 0x19ac6684b858a12) (w 0x34062568d0099a3 0x2a9a542c5011509 0xda41b14aa78cd6 0x21d6333887486c7))))) (q (q (q (q (w 0x1d8a4e1c6611385 0xd6451147638a06 0x28463358a109447 0x326a52ec50b14b9) (w 0x142448e4c9b8cd6 0x33d667a82f8923b 0x5da533c50914cd 0x141c54341778a0e)) (q (w 0x28c00280a4950f 0x43c00381128147 0x43e3328b2e814b 0x1baa089c6630811) (w 0x14045ec440989f6 0x1bae2568b7489f7 0x2b0a597c4fd19a1 0x13f45084ac38cce))) (q (q (w 0x272628189c89423 0x2412589c3591625 0x140448149058a02 0x2a862838aa09207) (w 0x18b652d862d0c05 0x542559c0231565 0x17920a8c005000e 0x147c29c4bd9850e)) (q (w 0xb42a081e699a3 0x15061b4853a83cf 0x1eda682c7350a49 0x153c42c4d078346) (w 0x1441174d0990a2 0x2912685c58f0b1a 0x291647e8ad700a2 0x170a686caed0ab5)))) (q (q (q (w 0x22d2687c58f1916 0x329c2a54cfd99fa 0x34461d784c0994f 0x54a689c3af0b05) (w 0xe940194d1581a6 0xfa61f48060874b 0x2d7268bc08f0175 0x13944a14d199962)) (q (w 0x323e2a78c8e9a37 0x18aa68ec02b0219 0x182c3fa4d1f88be 0x2e5e5cb85729a43) (w 0x2eea691c54f0c69 0x11045064bbb8136 0x32c6658865a9a4b 0x18a2693c49917a9))) (q (q (w 0x18a62df8cb117a2 0x2f4631284610c89 0x2e02694c429150d 0x194a3c5c6610f16) (w 0x1e2453ac4bd14ea 0x34ae44f887b0dfa 0xc1424c80f10239 0x34b614e82e0823b)) (q (w 0x19125a4c3071691 0x1a6c4524d2f8616 0x4843dd469b80d6 0x34ce0bd88a51a63) (w 0x339a694c51f1a51 0x229a69ac25b0cfa 0x97a628c21718a2 0x147c0e5857d0cfa)))))) (q (q (q (q (q (w 0x314440487e31006 0x339c3b685f28cfb 0x2c723b6c29d0a3e 0x4843e048098abe) (w 0x1b4c18b8319042e 0x190a69bcd330d26 0xebc41c4d398c36 0x4cc6984d3b904a)) (q (w 0x339c4b182de9a63 0xebc38e49638396 0xa7428f89629a7b 0xf6422a8a9892c7) (w 0x17cc1c981f50aba 0x14e429e85830bee 0x147c10b896304b6 0x1b2c4af888911aa))) (q (q (w 0xa7416f86c7129e 0x18f45ae46c78396 0x23d60e588f492c7 0x271254cc0e70911) (w 0x2ac40086690946 0x350633488829a7f 0x350e09481330f65 0x35163e480ef0ff9)) (q (w 0x277a3f4c0ed0fd1 0x22844524d479202 0x19a428848a184ba 0x72c4924d498946) (w 0x228603488a09a97 0x72c633cc670cbd 0x311e2208c469a9b 0x353e1ce83a110b5)))) (q (q (q (w 0x35400583c9106d 0x349442d86050a7e 0xd7c5c6846511b2 0x26c462389971a9e) (w 0x1ec43c4d258882 0x142c52f4879965e 0x3546331879694bf 0x2d526a9c0fd05c5)) (q (w 0x30f42444d558242 0x32ce1128cb29aaf 0xb926acc20d04b5 0xb1c0db4d5b8536) (w 0xc1c0854d5d83de 0x24526afc009000a 0x13b26b0c6e10c4e 0x31826b1c16d00be))) (q (q (w 0x217440d4c618852 0x1fc40e5884c9acb 0xa3a426c25f114e 0x166c673428f8402) (w 0x35a615886049acf 0xfda6b5c0d50911 0x232425f4d6d86d2 0x4cc034817a9adf)) (q (w 0x228610b88a09ae3 0x343a584c4171611 0xf342cb4d73846a 0x27ce24f89f29aeb) (w 0x28ca6bbc7330a45 0x1fa43e74a3383ba 0xc0c17f867a8f9f 0x35ee06683569af3))))) (q (q (q (q (w 0x100a6bec1cb0a71 0x2243c84d7f80c6 0x360e0318b869b03 0x2c726c2c95f0afd) (w 0xf242004d8783f2 0x19b26c5c0831b13 0x157c3214d8d825e 0x7560ea8cec9b1f)) (q (w 0x36146a84ced8a4e 0x2fd432f4d918b36 0x16bc1de859297eb 0x365613684009b27) (w 0x365e3038a5b0895 0x366632a857b097d 0x29d6479890114e9 0x366e331841f0a29))) (q (q (w 0x6226cec0f90cd9 0x1164062800f072a 0x145432983dd006e 0x57c0bd81790a26) (w 0x1a0445f878902c2 0xc6436a86d10d1a 0x199427f83350242 0x31638989de806f)) (q (w 0x2c3a1eec4550c31 0x15ac2f244598c12 0xcc619886748c33 0x2d0a346c6671a45) (w 0xe4c2ae46d586c2 0x1922587c5390a7a 0x6f41854d238aca 0x36861f2835e9b3f)))) (q (q (q (w 0x25aa6d1c5e3125a 0x70c16f4da58842 0x5d41724da78606 0x4ac6c64da984c2) (w 0x70c6d5c6751b1b 0x31fc6d483330392 0x1b3c4758a05062e 0x251a6d4c65f0d06)) (q (w 0x3cc6ce4dad8606 0x36be24f85109b3b 0x146a4b3c21712cd 0x36ce2728db191ba) (w 0x36d633a86a30a41 0x17da6dbc5b906bd 0xc8a1eec5f307ba 0x18342f94db98a4e))) (q (q (w 0x36ee39981b70a42 0x36f603a806f0ced 0x156a6dfc0dd056d 0x9042ec85d5072e) (w 0x16b42f1455b847a 0x368e2308da28bb3 0x37061e38b7916d5 0x164a6e1c3af1475)) (q (w 0x2c9a6e2c243049a 0x16f62f185e50b7a 0x2f2593c217062d 0x234200405d80ba) (w 0xb5c169865a9b8f 0x372e28f85f69b93 0x2d8a6e6c2770bc9 0x2d8e3538d390742))))))) (q (q (q (q (q (q (w 0x1a9c69c83a11575 0x15cc1d086449b9f 0x2b7a6e8cb3f0c4e 0x1d6c2d54dd38a4e) (w 0x37562b085e48eb7 0x16fa6ebc39b0a91 0x25842c14dd98c4e 0x2c3a6edc51f13f2)) (q (w 0x1ec4524ddd8e8e 0x37860d68db29bbf 0x16025a8c2b316a1 0x1cb44094d839b06) (w 0x284c1534de39042 0x1d9436e42a78196 0x16dc2c9476581fa 0x284e1b4894a8b6f))) (q (q (w 0x17f62fe85ff0b29 0xd7c2b8c5710c91 0x1f7c64e892a9bcb 0x10443d84de78f96) (w 0x12ca3d3ccb70f4e 0x191432184610742 0x15b414585e48f63 0x340e68187c6996f)) (q (w 0x5f26f4c225192d 0x37b60778deb80f6 0x12f26f7c61b0f35 0x16326f8c6fd08de) (w 0x72c4744df396d2 0x227c6f889fa91d3 0x29ac34b4df1938a 0x203c03687a494d7)))) (q (q (q (w 0x2cba6fbc25f1beb 0x1d52393c4110e4e 0x3146154df98cda 0x37ee44b8c2a818b) (w 0x1c626f8c1331be1 0x4a43dc4dfd8522 0x157c3244dff9046 0x20c407e87ea9c03)) (q (w 0x194c1ed85a68fd7 0xa2402e45a78c9e 0x24041eb84be80bb 0x54a418c9f91102) (w 0x6fa0a9c005000e 0xd146614e0385a2 0x50c0054e058b6a 0xa7438c4147828e))) (q (q (w 0x19cc34581389c0f 0x10346d74139819a 0x15060e585408ce7 0x1a2e414859b1055) (w 0x20ae14e84290bed 0x180430180dd1161 0x4d409b86769b5f 0xd7c2d98df29c13)) (q (w 0x37965b68de49be7 0xac43fc82171441 0x85c18e42b18522 0x28862dc8a52863b) (w 0x10a45ea81710979 0x383612181be9c17 0x72c6684e0f840a 0xebc0918a5c9c23))))) (q (q (q (q (w 0x1f5c6b887ae94bb 0x6644f14e13900a 0x20ee709883a9c2b 0x339a709c78912dd) (w 0x125c4e24e178a3e 0x33a60ce8ce89c33 0x20b264acc9513f5 0x6943ce482d8946)) (q (w 0x3440724e1b8346 0x20b4208886881a3 0x20b628685130a2a 0x3960b6846701c9) (w 0x3252233cbcd0f35 0x16b468548699922 0x2f54471886a992b 0x387e20888829c3b))) (q (q (w 0x1e8a02cc0590175 0x5e403487a90266 0x104c65c4e2182fa 0x8b42cb4cb98e3e) (w 0x16fe5fd85be9c47 0x2b9e2448ae70919 0x1d9a5fdc279036d 0x792015c02b0902)) (q (w 0x21ac3dd402d805a 0x166c3c6476793c6 0x75c10285448f77 0x22be457825c93c7) (w 0x1ff2712c3c1151d 0x34fc40547fd892e 0x34fe0a68c469017 0xfa2105c20b0749)))) (q (q (q (w 0x94c6b243a584a2 0x35962838d6c87d3 0x38526b6c4f90c29 0x198c58444ff89fe) (w 0x27ce27e89f29613 0x366a669c66719a5 0x19a43394d9b89f2 0x34660de8d188ce7)) (q (w 0x37b24e7c509139d 0x14244f845078a0e 0x27c60cb8a5c8a13 0xda43cc4fd10f1) (w 0x6d42ad40378332 0x156e3328a80836b 0x1c22285c50b1921 0x2ac67e470989f2))) (q (q (w 0x2a0633289c494bb 0x2ee2280c5011c15 0x19a44f94bb999f6 0x13f627e867293e7) (w 0x35c2339c50319c5 0x19ac3934c918a0a 0x1d8633187608e4f 0x156a2dec2890b79)) (q (w 0x2b8c71244f989f2 0x140e281869a8ab7 0x30ea158c5050561 0x2112282cab3004e) (w 0x28f425a469b8b36 0x66c3ce44b58a36 0x2f8425a479d832a 0x22b465d44b58a36)))))) (q (q (q (q (q (w 0x155e2cd8d670aae 0x12d2456c4151ac9 0x93c68741e983d2 0xa8e00182a2896b) (w 0x193a54ac3611529 0x99c2004be18c26 0x185265dc5931877 0x1b44388831914ee)) (q (w 0x133c4a18a1699c7 0x48418c4cfd8882 0x2bbc1af4d71866a 0x2ab62478aac95df) (w 0x1ed43d180691855 0x40e94ded8ffe 0x634e86bf0d52 0x98411e82c103da))) (q (q (w 0x85c453831d0636 0x1a5c36988d50d3b 0x1e7a354c1330d26 0x1afe3ce87b30342) (w 0x1e766a18d310fa1 0x377a3d9cded0f91 0x35926f6c07b0d52 0x6743e54e0b8822)) (q (w 0x38960d287a49c2b 0x2712713c4650c09 0x128c1a88e299c2a 0x38b61a68e149c57) (w 0x38be3fd89f71045 0x1c8e26584210e45 0x20425dbcbb70bb5 0x38c624784950912)))) (q (q (q (w 0x1812719c22b1ae9 0x34444074e358872 0x12f2688c8191026 0x227c37e89c5155a) (w 0x2a62556c9fb01ce 0x38ac40f4e37891e 0x2dde0288b769c73 0x20626e5c4291b95)) (q (w 0x38ee40b881d1116 0x38f63fc89f70f95 0x27041af4e3f81ce 0x25741228d189383) (w 0xf841e14245992a 0xf8653183fd06b2 0x203a720c34f0fbd 0x385c40e4e439956))) (q (q (w 0x385e40c88170ff2 0x391606c80db0c0d 0x391e3eb86730f99 0x23642764e498fa2) (w 0x39361dd88dc9c97 0x255c5b583830a55 0x256a4abc005078e 0xe060038381089e)) (q (w 0x2342282c0070a09 0x188471a4e4f86b2 0x38d602584028c43 0x394615984450c0d) (w 0x25c64c78cc112e1 0x1625bac4a916e9 0x16604181bf0512 0x152a5e1cbc30015))))) (q (q (q (q (w 0x330657d83850052 0x250a729c0e705c1 0x3c43e74e55877a 0x395e4bd86048f9f) (w 0x224446783cb1785 0x9a400f81e09cb3 0x17942a483a71252 0xd2c3ef4e5b8ac2)) (q (w 0xb5c103830a9cbb 0x298272fc6490c82 0x2eaa530c8cf07be 0x37fc18d4bab8202) (w 0x39860c28c6e9bff 0x17941d382030061 0x39960c38cfa9cc7 0x180a62ccc5910b5))) (q (q (w 0x399e32289a912f6 0x33fa734c55f1461 0x20242af854503f2 0x29a421c8a429cd7) (w 0x294450f4a698956 0x2946255845d08ca 0x39b650b8527187d 0xf3a737c97f0fc9)) (q (w 0x278433943cf87be 0x203c41086610252 0x1fe440987b71032 0x1f92738c0ab103e) (w 0x1f2c64e88171a96 0x8c2454d4b8156 0x198c42b4e73804e 0x2466548578cc2)))) (q (q (q (w 0x24ac03587a89ceb 0x1f5a73bc0ab13ee 0x39e63e887cd1392 0x38be0558e771c5d) (w 0x39de05581330979 0x39e273dc86b0e26 0x39c48384211c5e 0xe74637856b090a)) (q (w 0x64c0d689d1181a 0x39c2108e7a9c5f 0x1f7442084851cfb 0x38bc606839d18de) (w 0x210628d89d10326 0x300640f8c011029 0x207c40a84a31119 0x1452717c0ab1cde))) (q (q (w 0x39fe05581930dc2 0x211469d8bed0fa5 0x6743ec4bed8fda 0x1f7c14387a49d03) (w 0x1edc3e5893314aa 0x350c6b74e839a86 0x1f2a742c0ab075e 0x35ba0cac7b7032a)) (q (w 0xebc0558129066a 0x19cc189896e9d0f 0x257c37e87890b02 0x198c6a8889f10f6) (w 0x204a6a8c0ab0b36 0x229c35989010ce6 0x20646e187ca8d67 0x144c38f87111026)))))))) (q (q (q (q (q (q (q (w 0x2ac4e24dc38156 0x28ec46385109d13 0xebc40d87cb0822 0x3a2e40988190156) (w 0x1c441d789e50ce5 0x23fc28949e58e92 0x3a3e4f086149d1b 0x34aa748c1a90a35)) (q (w 0x13d2695c0ab1bfa 0x2be429383e511b2 0x25846258c3e9bfb 0x34aa625c9f90842) (w 0x85c7434d2b8252 0x203c40988190f6e 0x3a4441083530fbe 0x178c2b68b4c9d0f))) (q (q (w 0xf7c59083c30b26 0x146c27a81ab07ca 0x307c6fe8a1708ba 0x3a1c7488e9386a6) (w 0x3a1610b8e849d0f 0x64c1f28e830bc5 0x39c4534851b09ea 0x19cc38d88970d06)) (q (w 0x203c1868d431032 0x20844098e87183e 0x6fc183835494d3 0x17e412182650c8a) (w 0x16342c985e30ada 0xf941ef8b210786 0x37f450b845d09ea 0x3a1c1868c1f14d2)))) (q (q (q (w 0x22943898a3a94d3 0x210618688409ce3 0x1904100861f0615 0x241c41b8d010c32) (w 0x1ac73d892b0842 0x1f2c3d287e501da 0x146c0d6819315a2 0x204c055834f181a)) (q (w 0x181c2c3805295a3 0x28341798ad30016 0xea421089a7090a 0x1a4c4808a3b1cee) (w 0x204c5cd87cb1bbe 0x2b443ef83550146 0x59c0d68193061a 0x203c4108c0d0a36))) (q (q (w 0x3a1c42084e11932 0x13b20b3ca6909ca 0x12ea179c35906b6 0x85c593858314da) (w 0x1d2438886d1075e 0x32e428a46d18156 0x2106055841300da 0x272a534c61f1469)) (q (w 0xd44055830d1896 0x206440a83af042e 0x2eac1a987df1026 0x29b640781670dc2) (w 0x3532568cbab1cd9 0x178c40b820d04ee 0x13b41f28af90b26 0x1f94568845d176a))))) (q (q (q (q (w 0xc341a987df06a2 0x2ac0b386e105e6 0x312e0558d4895a3 0x29b64108ad114d9) (w 0x982568c7130ce5 0x1ade05581cb0d6e 0x2be429383e51c95 0x104c4628a549973)) (q (w 0xfb451d48c58156 0x1d7444b8901114a 0x1b84055865f13f2 0x1f2c0b38815101e) (w 0x29b440a8e1514da 0x2ab20b3c81302ce 0xf0a3aec1330156 0x371443f4a5587ca))) (q (q (w 0x29542764a6d87be 0x28762b68a1c955b 0x20620b3c1671041 0x2ac4fc89010ce6) (w 0x20641d78d509a93 0x35460b3880f1036 0x204a6a4cd49101d 0xcd46954e4b9aa2)) (q (w 0x39b673b8e789a57 0x1eda741c1671035 0x59c42b8e879a56 0x328e65181c69d23) (w 0x30341c685a50d32 0x184c57c87e5102e 0x195432985990b46 0x27e447985790bd2)))) (q (q (q (w 0x168e05587950f02 0x2ac56a8abf1521 0x1a64651867a957f 0x24fc31a84570dce) (w 0x205c2a781131cde 0x1f94606838d157e 0x17a42d1832f0666 0x2404725880f0af2)) (q (w 0x21ec3be875f13f2 0x59c42b87950f02 0x3a4427284e11d06 0x1f2a089c3510156) (w 0x147451245a38266 0x10842428a4106c2 0x1f2c55f8e77102e 0x3a4427084e50226))) (q (q (w 0x27e44808e4b1d06 0x59c42b87950f02 0x312a089c81f0156 0x206c40788150822) (w 0x215c055889f117e 0x204c0b38113103e 0x139467b86408227 0x303465c485789c2)) (q (w 0x44c6a88b611bfa 0x2d860d48db2957f 0x39c71e81931b65 0x1f2c73b84210912) (w 0x240469587b716c2 0x312e055830d13f2 0x23cc3298609090d 0x392651c0ab13f2)))))) (q (q (q (q (q (w 0x104473f84870c3e 0xcac407881b102a 0x13b408f83e71946 0x285c210845d097a) (w 0x22fc4fc89011756 0x312c17984f1113e 0x2ac0b38113157e 0x108473b87ca9947)) (q (w 0x312c1798ca3142e 0x44c55f89f91202 0xe6468641138156 0x26642888aa703ea) (w 0x2794208871f0ebe 0x206c40c88150b36 0x2ac1978333101e 0xe6606a8786865f))) (q (q (w 0x206a051c0a300a5 0x59c08989e58cc6 0x59e1f38c208227 0x2a9e320853f0c01) (w 0x21e60ce80ed10f1 0x204a55fcaa70909 0x6b428d41138226 0x44e08988209897)) (q (w 0x204c25589071d0d 0x328e0898d1b0226 0x12da686ce8b1029 0x328c089846105e6) (w 0x1a6e34d88469aa3 0x20643688e131035 0x3434409897d065e 0x35443178a7b101e)))) (q (q (q (w 0x44c247852f1972 0x272a197cca30dc2 0x194c30486010842 0x34361d786d10f12) (w 0x358c30382cf01a1 0x69408f84210f4a 0x2a046a489c90326 0x2ac40c86e1102a)) (q (w 0x205440c8d0d0656 0x203c37083530fbe 0xcbc23084f10a52 0x204c089848f1946) (w 0x205470a8dc281a3 0x1b84068848f101e 0x206a068c1131946 0x35343f241a59422))) (q (q (w 0x164c1a88277041a 0x69405588171b46 0x203c40a83530fbe 0xcbc068848f0dc2) (w 0x328c27683e507be 0x2052068c11308c2 0x123c37080d11c52 0x34605581131946)) (q (w 0x2ac4e28a111d01 0x6961d789d48227 0x2342068c0d11041 0x146c0c2848b06f6) (w 0x272430a87c0859f 0x41c61f432f8156 0xcba3e0cbab0912 0xcbe05589f91202))))) (q (q (q (q (w 0x1f04651c4211026 0x328c5774d0d8a52 0x138c186880f1a1a 0x328e06884e709be) (w 0xdec2a48cf91cb5 0x39c3b34d0d8ac2 0x19cc21087d70912 0x27e44808d43065e)) (q (w 0x1d9e055889f0d02 0x328c667880f1026 0x982651c0d109ce 0xebc1fc85830a6a) (w 0x23ac37b895f042e 0x1b438d87171032 0x205c3db87a50c2a 0x1f0229ac0ab0fbe))) (q (q (w 0x6ac29485350842 0x139c1a9851b059e 0x243c40d42cf861a 0x31bc73e8836921f) (w 0x377c56888189a93 0x2f640d74d4d8fbe 0x1f2c6a18d491a9a 0x146c1678d0d0326)) (q (w 0x328c4078813121e 0xb3e06884e711a2 0x38ba651c0ab10f5 0xf942ef854d122a) (w 0x39bc50487e49a9b 0xa440738d518156 0x13bc22e86210912 0x353648a83511a9a)))) (q (q (q (w 0x35346b1cd0d1575 0x20626a6c0d1059e 0x24544098dc39392 0x1f042108e13901e) (w 0xb3c1868d4d0a52 0x1f0c42f87bc9a9b 0x19cc242812906c2 0xcbc48086f90842)) (q (w 0x2ac1d789f9113e 0x245440788131032 0x208c6b687b8865f 0xb3c19747b9904a) (w 0x24546e1432f9a9a 0x13ac2748aef0842 0xcbc1678813101e 0xb3c709432f81a2))) (q (q (w 0xcbc29487c10842 0x277c3e9432f861a 0x33a448088450f7a 0x2454055876713f2) (w 0xcbc1678813101e 0x1f0667488148ecf 0x211469d8a3b0fa5 0x30fc06a86069047)) (q (w 0x379a674c489104b 0x122467480e7069e 0x358c2948e6d0842 0x245418689f91202) (w 0x3443b3832f059e 0x385441147678156 0x1d9c4f0832f059e 0x204c05582cf122a))))))) (q (q (q (q (q (q (w 0x22fc41688228ecf 0x2ac4fc889f1202 0x20b670a88149047 0xcbc16789151046) (w 0x3752167c8130ece 0xd44627432f850e 0xf9456c835306be 0x1d9e57c8527162e)) (q (w 0x208e5888e61116d 0x72c21088611241 0x1edc40d87e50c2a 0x24040558817103e) (w 0x2ac3ca878113f2 0xd7c3ef882306a2 0x1d9c27184df06a6 0x218640a80d1059e))) (q (q (w 0x2454487882311a1 0x208e16780d110c2 0x12f42108e3f0911 0x350c18689f91202) (w 0x3522430c8230156 0x1f2c45b88d10ac2 0x208c4308915121e 0x2052411c2cf01a2)) (q (w 0x208c068886189ce 0xf9456c84ee9047 0x204a4f0caf90a4e 0xd645c148239046) (w 0x2714251881e9707 0x313e055850d122a 0x35243e548239046 0x10443ec4d49916e)))) (q (q (q (w 0x22046a4875d0f9a 0x1174277475d8156 0x35264688a1714aa 0x2be46a48b111705) (w 0x146c4f04b118b5a 0x2ac74787bc9a93 0x353650b842111a2 0x35246a6851b1705)) (q (w 0x208c0c982cf01a2 0x2c426a6c0d110c2 0x358e48a890f09ce 0x64c6b18d4d1025) (w 0x353606882cf1046 0x126c43988990bb5 0x13f42088a110a9e 0x1ee43e287c30f7e))) (q (q (w 0x1c7c3af86fd0c2a 0x2ac286887b113e 0x117427783d51026 0x35245c18a170842) (w 0x358c2bc864b1622 0x34416788230326 0x389227ecd4d0a1a 0xd0c1a281bf0516)) (q (w 0xd7c57e85d9160a 0xd1627484eb0b5a 0x38ba3b3c7671c29 0x205c40f881b0a9e) (w 0x64c6b183510a1a 0x353427e83450ece 0x385406882cf1046 0x399a1a2c8231a9a))))) (q (q (q (q (w 0x31bc294860305d6 0x190435388d10aca 0x31c462f44fd8c36 0x1a9c1a888b10c42) (w 0x18865d5861b1352 0xd3c0b380a30015 0xf9c0d8830b165a 0xb4c1a382491166)) (q (w 0x111422e84ef18be 0x1a9c1e789a9157e 0x18840aa861b0c82 0xc34068834509fa) (w 0x1f3474287d68147 0x279c6468d370fa2 0xd1c0d887df0492 0xb2c1f3832b069e))) (q (q (w 0x13bc62f82911162 0x285c56c8603088a 0x26a435380a30a52 0x13f45c186210c36) (w 0x2ac18680d1068a 0x13f418686210f82 0x1e1a051c0d1068a 0x14a441b8603088a)) (q (w 0x28c55d856518de 0x186c32086a7061a 0x28aa051c0d1068a 0x39ec3e541678c36) (w 0x39c0c981851026 0x19044688c6f17e6 0x24c41a346218c36 0x2e0c62f8bb505a6)))) (q (q (q (w 0x1a9c30d830d0c42 0x206a310c45d0842 0x1e9c44087678cd6 0x20523c3c0ab102a) (w 0x15c3c387a79c4a 0xd0c16a813d02da 0x4140c2830b0016 0x1f4a16ac445020e)) (q (w 0x1d721a1c8391cf6 0x39c1a188130ece 0x15ac63782d5105a 0x108431084e71576) (w 0x1a9c0518167106e 0xd1430d86411352 0xa462440a381a2 0x149c1bd8af50916))) (q (q (w 0x2c1457e835e85ab 0x350c18c43438b5a 0x188625488d0868b 0x18842308b83096d) (w 0x29523aec0d10146 0x1d723c3cb8313c2 0x24ea3dcc0d110c2 0x160c210851d104a)) (q (w 0x85c40783af1392 0x27e44b0830d1032 0xd4c3ef83510156 0x13ac2478e29122a) (w 0x1ee405584e7122a 0x204c3ae80a301a2 0x3443ae84eb175a 0x2844407475d8146)))))) (q (q (q (q (q (w 0x28c247881b0f7f 0x2fb23aec7b90eba 0x1f7c1a783530f82 0x34ec0948d6f042e) (w 0x2ac25588450f7a 0xd1c1248da28f73 0x294c29488fb059a 0x34430d8c5f061a)) (q (w 0x12ac23084ef07ca 0x37fa3e1c0a30eba 0x1cac38f86830da2 0x104440d46d1842e) (w 0x1444411c80f0f8b 0x2062412c0ab0ece 0x29dc25e46d18da2 0x1cac3418d43068a))) (q (q (w 0xd4c055871f0e22 0x1f0c41286d10fbe 0x317c19587b9091e 0x1d74255861b08c2) (w 0x338a1a2c0d10146 0xd1440946d18252 0x1d7425680d11576 0x12ac40a43458146)) (q (w 0x4a446486148f73 0xb3430284210f6e 0x164c49881bf041a 0xcac30d88b70ada) (w 0x2ac36847c38156 0x1f0c412871f0f6e 0xcac30d848f0f72 0xf941ef88130da3)))) (q (q (q (w 0x186c2308c5f09de 0x1d7425580d1068a 0x1d742568abb0146 0x379a051c0d10146) (w 0x2ac3e587e501da 0xd16483882081a3 0x1edc3e58d4713f1 0x1d76055880f1032)) (q (w 0x28c3fc834d068a 0x25843048a3e8f73 0xebc4fc87bb1392 0x29544a18b368f87) (w 0x226605187f890c3 0x205a252c45d0949 0x207c40d87a5191e 0x2ac43d875f101e))) (q (q (w 0x34243dc1ab07d2 0xf7c47c8193068a 0xd1443d834907ca 0xf941ef88f90fbe) (w 0x226443084f109ea 0x13c43dc8dfd094a 0x39bc49f40d1983e 0xd1440f881b102e)) (q (w 0x34428d487b8156 0xd2443d40d189e2 0x226443080d1091e 0x307c27887b91bfa) (w 0x2ac3e140d19026 0xebc03683f88f73 0x2ac40788190f4a 0x21ee1a587f88f87))))) (q (q (q (q (w 0x20643e58c9d0189 0x1f7c3b4880f0f6e 0x204c0c980a310f6 0x13c406884ab0a36) (w 0x327409188ae9193 0x22be05587b70f96 0x9dc13287df1026 0x3a4c2c9887f041a)) (q (w 0x13d41f28a43176a 0x37f4252851b0326 0x3442558c1f1192 0x1adc3f2490789e2) (w 0x121a4f3cc9d102e 0x13d41f28907113a 0x37f452184a5176a 0x13c406884ab1192))) (q (q (w 0xebc42040d1983e 0x13c66b58cca894b 0x1f4a420c45d1c4d 0xd7a44ec0ab1102) (w 0x232627084e51616 0x19cc01c80670271 0x1bc438883f50976 0xebc20985150e3e)) (q (w 0x19e3eb879f0156 0x39e4724849b1af5 0xd2c44c41398fb6 0x5ec56887ae920f) (w 0x1e923d7c0ab118a 0x12964078819094a 0x23160558ad102f5 0x28c06888c91015)))) (q (q (q (w 0x240409c4a2b94f6 0x10344e289f90273 0x1036055889d080e 0x27241fc84210d89) (w 0x2a22362c0ab075e 0x2ac244848b0842 0x3444648c00913b 0x32424f8432947f)) (q (w 0x2714440850b08a6 0x1f7442588591392 0x11ac51f882f10aa 0x1f7c46486e10bd2) (w 0x241c0688a2b069a 0x101c09c44338156 0x271444089f9093e 0x10ca09cc0ab0fb6))) (q (q (w 0x2052219c81314f6 0x28c3fc8e2d1192 0x203a219c0d10866 0x216621083451b86) (w 0x14a446c85291482 0x2e9c60644338866 0xd3444c4a2b89ca 0xebc073889c947f)) (q (w 0x123c40c8c9d1bce 0x1b844078815138a 0x10cc51580ab0fbe 0x20b44838a3f01a2) (w 0x28fc06884331456 0x346c57744339026 0x216642c84e109ca 0x11ac285840d0fa5)))))))))) (q (q (q (q (q (w 0x1ee4423440d8bd2 0x206a515c84b108a 0xd1441088190f72 0x104436288529483) (w 0x2204073807b0dee 0x385420681390f2e 0x11ac1a6880f1456 0x21ec3ef83450bd2)) (q (w 0x34421987f910b2 0x12da09cc0ab0146 0x2164179813908c2 0x1044429413981a2) (w 0x17e45678c0c881b 0x1394255885715de 0x24f44b746c589c2 0x212c4228847034a))) (q (q (w 0x1ebe3d7806690af 0x21663038a0d1151 0x50c49ec2310651 0x17ec39b8ccb0012) (w 0x14fc1a68abf0c92 0x1fe45ab84850692 0x4e405180d1120e 0xfdc1d7840c8287)) (q (w 0x3274206c0ab07f2 0x2054289871f0de2 0x394246819306c2 0x1b84247880f0216) (w 0x1ae412e47378156 0xfa46468815081a 0xcc2a489ab06c2 0x8c412181b903c2)))) (q (q (q (w 0x1814194863b041a 0x1cdc00482b5014e 0x1f7c407834d028e 0xf9c5ab86c50692) (w 0x1ebc40a40a79652 0x58c05c819f191a 0x1cde370815b023e 0x1f743eb81a50fb1)) (q (w 0x1c7c44b87491bd6 0x64c40a85130e56 0x1f7c407873701ca 0x12340738105003a) (w 0x29c00383851566 0x50c2478b2907ce 0x1fe437082f316ae 0x4e436289070a3a))) (q (q (w 0x2ac051843301a2 0x1fc443c8852814f 0x1d8c42287d70287 0xd34106880f0e6f) (w 0xd240a383290fbe 0x19c3e947498a3a 0x67c646889702f6 0x58c25e80b90e36)) (q (w 0x19e055815b023e 0x8c44d48d9f0c89 0x7440780670652 0x1b8458b8afb1ce6) (w 0x212a033c7df000a 0x3854289415b8d36 0x20641d7857d02b6 0x1c5c388895f0e3e))))) (q (q (q (q (w 0x1b8408f813f097a 0x83439b415b8156 0x203c0ad8329069a 0xd243ef8067091e) (w 0x17e427683e70e92 0x29c210845d0bfe 0x1b14483851d0ff2 0x28c21980d10272)) (q (w 0x19cc0a18e4680cf 0x81c06084a4814f 0x1b8470a8649051e 0xd343ef851d10ae) (w 0x28c3fc880f0ace 0x11f40fd85488287 0x22f430486050c86 0xd3418f8e151042))) (q (q (w 0x2ac24785670656 0x1b840a1880f10ae 0x6fc0b4816b0656 0x1fe4033833d0672) (w 0x10cc06886c50a3a 0x19e48381390146 0x10320a1ccef10b1 0x88c02980631182)) (q (w 0xd840a38143037e 0x1b8440a8c491452 0x1fe44078c2707ce 0xd2466080ab0d8a) (w 0x3b46f541438ff2 0x51e05587f30fb2 0x18c40a8e8d0819 0x22a407280530326)))) (w 0x181c15a8327064a 0x203c624836108fa 0x123c61386e10692 0x15b8156))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(21,119310837670039),(22,1035937327380496551),(27,4612122900030191558685),(39,13892804747),(44,72845418394568225165762696),(46,8892109854235006476430),(51,5111768929709997507303145442230363),(81,1094494570648551483),(82,117659959279767),(83,470990677405046314472128427266407458529306),(85,95),(98,32342123337914710390710286),(104,9298253507720262566044),(114,56826155070416369027793036),(135,12987070831177098764368),(137,8855148794496963772495),(142,4722911475605000609830),(156,5111781311830584153717650843353179),(161,12656163645954363689419104096018673097194548138824462739660858),(163,708174244735740868142135894048),(168,837756402579759239),(169,981871590655615111),(170,981886983952629915),(171,316946806048744545341571121166),(173,6957799545881358688581754026331745833542458179281555061328393866100916315),(179,9335174031210683621561),(187,2089306092920087586909012038434833),(196,3099395317538511470598),(199,17833685210871661313736710),(202,10604478497),(207,123155906691105),(210,109412398870107956041179215),(218,911232676960712175905661231149),(219,222104838832168),(226,31131758528153741401669642),(227,13208413748962376736809),(234,1121523315976298665),(241,1035929631336022183),(243,128106460790951),(244,74962034905763282190721184),(248,891425031574052344718489616454),(254,7637677212927649767563),(261,15637487750),(270,17531121683048928624328710),(276,71032730812578761746538634),(290,626472622208528154501192302766),(309,100067437764751),(327,1080965627274182828),(337,17531416866987303042629638),(339,34456525915544701768908806),(344,601694174053453080856019460127),(359,614091710363148335048851832891),(362,601709892007965830849303593134),(374,75264598474127207284015278),(377,138553499271369),(398,94904624852840169098043423),(401,9335174031210683580598),(407,1085494517279613073),(408,14314948153214964662301),(417,42041764588989783207700376048128065724),(418,16913465473),(427,34457559077345613054541842),(433,297137346941367964621597106216),(441,30830486416546749686562822),(448,8929206034605582499975),(452,4908912642396202648349303235002568),(460,102266997989527),(463,896304296508899468),(466,130302598029450),(469,34759974995184208725999622),(475,32039633624114613744893962),(481,1117025214578606280),(487,128657491869899),(494,921139219441970303187357696050),(496,74962293200719308108980422),(500,131951059410991),(516,1540284404713799735),(529,27506272503543844001349638),(537,76171292838837628536807630),(550,133055269986450),(556,1666466566462398514),(563,9003105606939157668054),(579,9187577558973267247304),(594,579418203378506929368363032608),(602,76171182140359338062487722),(612,102261762416683),(632,7969961829223347151006),(633,106389641527148872540094481),(636,563013731606028348),(637,12618090910408166268998),(638,76473745663677370069614807),(639,10551974491763392094230),(640,856757874586221213928269291551),(641,38688983890906357032017937),(642,8929206034601757237383),(643,10551929466763308433439),(644,26599578080272879938953242),(645,4722722293080878473238),(666,4746653352266591340085856501882939),(672,108202698242195238399959087),(675,1044962122311188519),(683,4237642543515028428393852329292736487647207468),(684,7627077366491404415415201427030088),(685,1135036313882026189),(689,1085494518957400233),(696,1121515067961442473),(698,76171477306278366437531848),(712,8670987641972487217325),(714,9187577560622870315190),(721,86867525984283),(722,37783396502006285545832488),(723,7707632599820903830494030009606216),(731,1058458625931321514),(734,1121528812594897041),(735,9335151511563211866289),(736,9298244509316563935374),(748,139104396075184),(752,1121528814205984944),(758,63145348290971402350547985950191345693),(762,1878064824006098994),(766,9187573052623585460403),(778,12765570287405265018909),(780,136905372541104),(784,139103322185943),(785,1139544311555645621),(788,626472622208523650349258932396),(790,9298276039463032750258),(795,986374640459923590),(814,128650578813027),(815,28992077918),(822,213856219643910),(823,113809588076679),(824,216055242899462),(825,1558304301049831450),(826,213308745809960),(827,222652312666118),(828,224851335921670),(829,224853617901608),(830,40213812287271249763470245097743179790),(831,1400676665629884486),(832,3514655),(833,3547451),(834,128658296430691),(836,11437445227251558113302),(837,8855491110951476633678),(838,13872496542763753201720),(839,3547421),(840,3383583),(844,213310893555784),(846,3501628076212217737214886696519013108675723278),(847,218256548134952),(848,220455571390504),(849,3187043),(850,164380478373928),(851,1139547611231617208),(852,47688366808428672603897123629693132814),(853,162179173138438),(854,3252579),(856,123709554942103),(857,539774198808951793601998962702),(859,4722830383870988599310),(860,2744623),(861,3099395317540793450536),(863,86871888756769),(864,1121530463137759433),(866,9187573050425501999261),(867,2434173912501107104681488659439663),(868,129758144315491),(871,3547447),(872,23112771413865797096608316941458128043909694840891),(873,3416379),(874,1612416773058781222),(875,1693419988130209847),(878,10551929453568162258970),(879,3252597),(880,16913268865),(881,218258695880776),(882,222656742391880),(883,224306009833544),(885,9187568539678377894089),(887,32039412254177976394006534),(888,3383631),(891,3481935),(892,3514703),(894,3514715),(896,3318099),(898,2892119),(900,316947410253449497213042688022),(902,3514711),(905,2842911),(908,4722789854223926706202),(910,3357640720225304567830),(913,36391713812676230963383885471431262230),(915,4169432588351221137440),(916,3285347),(918,563003285842886688),(919,436896997308620826),(920,4722762847470307696671),(925,1508763056686776390),(926,11585073225236054728730),(933,15705137307),(935,32342381659918175750930474),(940,200666509836360),(941,37480832969660159670714408),(942,8634004054891197104219),(944,4612194984015461744688),(945,3948044634570608992298),(946,26296202859679909463449626),(947,16107184225),(948,1302586),(949,35063091988392191936053318),(950,287236849716500806075570118703),(954,100949254004974105169363023),(956,36272091640008665385730100),(957,2842959),(959,3449209),(960,3449191),(962,11585118278274758623261),(963,344406966321081349235943612658917547024540),(965,563016481593081916),(966,576529479565672542),(967,4722911482202540408888),(968,127007485706375),(969,15200693646216236204092),(970,28186771550),(971,28455207006),(972,13893214350),(973,9003105606939157643476),(974,981871590654828571),(979,15033565217),(984,1121530462667980984),(985,5801308944722386652897029327806496),(988,73446966471083675018289231),(989,4722929496602325114974),(991,113257281757272),(992,123155906789409),(993,100953939941868726341124143),(994,131947905556559),(999,963870386419064855),(1008,8264925050529462878257),(1012,117659958239255),(1013,8043744286519219970071),(1022,963872581348958266),(1028,75264524642109965081100456),(1029,1117015865372917792),(1041,131955220553809),(1042,1585399024054968408),(1045,111829881506892948957519927),(1046,15033679905),(1048,38689205319406831163146266),(1049,136354475982937),(1051,8597218685024632193230),(1053,47524647472956074956047890093449797664),(1056,16309199026),(1060,136354474958935),(1062,747786514375139103323181146126),(1069,1094495120471548102),(1070,95667176218673),(1071,12322934001327489499206),(1072,74962293182702160619094216),(1073,11142049619144025038865),(1074,3383655),(1075,13893214406),(1076,34231393810884068181906870472183898134),(1077,10551947470165694996502),(1078,6420237140058287759494),(1079,113813010899089),(1080,1094503917638443206),(1081,13577312604388730871887),(1082,4464634545523806421080),(1083,2892063),(1084,4169401053256614273055),(1085,1433658),(1086,3088695),(1087,16174915760),(1088,576514084926259232),(1089,4722803383716452892704),(1090,36574286196931022469922886),(1091,8855148803293056737310),(1092,3481959),(1093,38689869460746878073749542),(1094,4722911475605470642232),(1095,74962367014719950362837190),(1096,118761685901447),(1097,9298280542513307254996),(1098,3023207),(1099,3547423),(1100,1094494570648551610),(1101,11142297321521979711530),(1102,65289927034731647728173070),(1103,28723642462),(1104,264946673646399610962649014289),(1105,13892698183),(1106,10551947470165694996494),(1107,11142315338119512449038),(1108,1094477525801844870),(1109,9298276039463032791218),(1110,100949475365900790123339790),(1111,510079054511245456065744420896),(1112,837771247731761298),(1113,139104596893867),(1114,8322285658),(1115,139104396075240),(1116,1139547611231568050),(1117,1139543212648317130),(1118,316950433269001833483308859424),(1119,3514721),(1121,3449143),(1122,32342123337914710390685710),(1123,2892123),(1124,9298244509318174744733),(1125,1292566082363932698),(1126,1094495120471548054),(1127,127008023109834),(1128,16980385992),(1129,1616823056242884630),(1130,3481903),(1131,1914056233065955342),(1132,16309305557),(1133,120407194820742),(1134,136904298930380),(1135,1292563883072208918),(1136,3449175),(1137,2810143),(1138,232759326963731751916523438102),(1139,2547999),(1140,38689426680315922522431502),(1141,3547439),(1142,1544761063621574670),(1143,16980336840),(1144,9150593984536427307062),(1145,3416445),(1146,31435871654542306642878486),(1147,87420973473870),(1148,1062978718233223343),(1149,1139547611231699122),(1150,1094504467595583658),(1151,2892111),(1152,3416411),(1153,4243161012353010024470),(1154,4243161012903638253594),(1155,1094494570648551599),(1156,1139547611097538785),(1157,9335174030110500782264),(1158,1139547611231748312),(1159,16644964481),(1160,2744607),(1161,138555109933185),(1162,16644833409),(1163,7637843854910089724038),(1164,14228742344),(1165,136904768684149),(1166,3247018808625517027342),(1167,129758144512075),(1168,13208413754460270542886),(1169,8633787858466026315806),(1170,232747236229651964539936358414),(1171,972895731307430035),(1172,16174620839),(1173,4722789838828884639758),(1174,132505715417264),(1175,3481969),(1176,129206173802669),(1177,94905289007702009469853725),(1178,120410080493651),(1179,3449203),(1180,833263249520951440),(1181,118211594518678),(1182,579412764798963876194101182602),(1183,38690090848697360352739384),(1184,118208171532426),(1185,123709622509772),(1186,133605831172309),(1187,1918659564040838266886),(1188,32340684347767820887670790),(1189,13208332681418425950255),(1190,9298275992726473170974),(1191,3416435),(1192,11142315338119445266446),(1193,13651153631026661179442),(1194,129207784136843),(1195,599234011486632664189098901639),(1196,129207784038539),(1197,968389382498336903),(1198,1139543212648317098),(1199,3481963),(1200,3416427),(1201,76473745654669618575777965),(1202,35063092006408789468790858),(1203,38689574254271261716135983),(1204,132506990731465),(1205,1058466323049865370),(1206,136903694131305),(1207,1711436585461702716),(1208,8302003220902327795859),(1209,128657491845258),(1210,13557612622),(1211,1302582),(1212,136905573990505),(1213,101717040849064),(1214,1302574),(1215,16643465271),(1216,8486470663288824971407),(1217,127007486189710),(1218,119311240364231),(1219,8486470663288824971398),(1220,1499166),(1221,85770296074299),(1222,13288718414),(1223,1013428127551529110),(1224,14161641672),(1225,1013428127551553686),(1226,129207314800838),(1227,1094495120404332698),(1228,13577366650333239574576),(1229,1914089222441615402),(1230,1040449725315760270),(1231,123709756743895),(1232,1121530462063894697),(1233,35063091961365645899743306),(1234,968390482010407111),(1235,118211594494102),(1236,136905573990569),(1237,923334690366144648),(1238,14564294856),(1239,118209782145162),(1240,120410617782426),(1241,113813010899103),(1242,15101288648),(1243,15101132890),(1244,1288077324331507738),(1245,118211393175753),(1246,1094498968359362743),(1247,1044953869195321459),(1248,9335169526511208923336),(1249,4612231017210527285304),(1250,576514084926324768),(1251,576512435457507354),(1252,576519582283087951),(1253,563003285842837578),(1254,1121520016703504534),(1255,26296202859679909463449614),(1256,138554640253160),(1257,7505387856700126030729720984199195),(1258,13356005721448725102666),(1259,13356179593),(1260,136905372786864),(1261,4612194984016132948048),(1262,16174678121),(1263,12765628834200219279389),(1264,5132051339615880619119951105081500),(1265,1040455771018895529),(1266,16107184253),(1267,69520835506141548071215146),(1268,1040449725517127830),(1269,1139539913509396685),(1270,1139539913509298381),(1271,113812742332561),(1272,34156102417216046910119953),(1273,12987052816778052313120),(1274,108211921663782136115421254),(1275,38689094625413994817773590),(1276,27918336094),(1277,4722789838828884672534),(1278,75264635254998422695338130),(1279,837765199746654355),(1280,56221766037669437796352171),(1281,11437373169657520209951),(1282,4722789853673566847002),(1283,1058459725509836934),(1284,4722789852024635015190),(1285,4722911470107442470962),(1286,118761685926023),(1287,13893189767),(1288,62128917250127),(1289,108202661326189092844003375),(1290,1950088878576943126),(1291,8486475169637500305608),(1292,118211593576519),(1293,1035945575932575944),(1294,1121528812863414441),(1295,75264635363109005894017224),(1296,1139547611097522381),(1297,1035948325181448397),(1298,13208413754460270772294),(1299,129207784259659),(1300,1121523315976634537),(1302,1121523315976364201),(1303,1121529913046130869),(1304,8560329705974532849870),(1305,1040455772629491847),(1306,1121530463808970968),(1307,1058472370632253645),(1308,8671005660219757420744),(1309,1558295503815794719),(1310,15101239456),(1311,1094494570648551583),(1312,76171477315288864494673999),(1314,73450951463264431780536494),(1315,1121528814004240556),(1316,132506990256299),(1317,8707921672962785788108),(1318,1950089428668399638),(1319,100949475365906288218857546),(1320,75264487721594174664466632),(1321,136905372827879),(1323,1558298803491651610),(1324,86441553801710807428620317),(1325,133605831123122),(1326,104576658707162443125579805),(1327,23879015370781403396653070),(1328,1053969321029198031),(1329,1053962173465329862),(1330,1842020078430904330),(1331,123623216985036756824997898),(1332,9187573055923462799541),(1333,10589007621191241433136),(1334,132506923409581),(1335,195164521971718),(1336,1053937981860438159),(1337,186368428949510),(1338,8458366497383761163935109255495706),(1340,1288079527045750813),(1341,1135044011470176487),(1342,1040449724778430602),(1343,1508769654561849426),(1344,563003286044213280),(1345,1711498159119638644),(1346,4464630029828476887066),(1347,264950604278852041168223092815),(1349,8486466158039729242251),(1350,70730646931632093518201032),(1351,1135039063265132746),(1352,76171292834334579537576138),(1353,9298240006267967471818),(1354,118761684787223),(1355,127008090284239),(1356,118761685925911),(1357,198463056855046),(1358,76473450479738995181469900),(1359,3911169165215450349574),(1360,284758853980834210783664201807),(1361,111610229284998),(1362,1058466322848006215),(1363,75264635376620353927921863),(1364,103916265373864),(1365,75264524642109967228846280),(1366,623996742093014360160223264968),(1367,13208337187768711700559),(1368,3039579),(1369,118211594018951),(1370,16175169641),(1371,104580053358430869177057351),(1372,179771359182854),(1373,16980181149),(1374,1666456664415027250),(1376,132503232192657),(1377,14020088512500852465771),(1378,8929206035155875692742),(1379,1085494518957662409),(1380,1666456664482406450),(1381,8929264583050610270409),(1382,972895731106193567),(1383,1121523315976626377),(1385,132506990485703),(1386,76171477315286115515269330),(1387,1094504467595583690),(1388,1139544311555875029),(1389,1044962121573015718),(1390,1139544311555596466),(1391,1139544311555612853),(1392,222108463186019),(1393,1085496717980950733),(1394,1841989291568349190),(1395,9150593985088197378198),(1396,986406530055225478),(1397,118207567044679),(1398,198465338834984),(1399,8523368657785053659340),(1400,8892371093253520957623),(1401,8966104026352293486731),(1402,127008761258150),(1403,15680817959912600256582),(1404,8966180598543021719758),(1405,1040450275608019079),(1406,9335137998014275797193),(1407,1139543212648243401),(1408,1396214294534086678),(1409,139104664559848),(1411,103367400792108542938767439),(1412,13577366650333038387277),(1413,1135039612953878729),(1414,118761684885527),(1415,891425031574052344718489354278),(1417,76473487400253688167121097),(1418,14698479773),(1419,1040450275608092807),(1420,972895730300870791),(1421,123709488201888),(1422,8560329705972183711912),(1423,136905572950073),(1424,132506923630797),(1425,12618090908207934595091),(1426,1085496717980852429),(1427,11585037196439035723823),(1428,136903762043084),(1429,1121523315976560841),(1431,1585329197751590944),(1432,1135044011537268952),(1433,9298280542513911357656),(1434,9298280542513911234761),(1436,101716906614956),(1437,9187577556223548539069),(1438,9187564043226314375342),(1439,1139547610493149365),(1440,4722888963654916227154),(1441,1612416766616059942),(1442,108208048433055081739894822),(1443,1121529912375042229),(1444,136901614297260),(1445,9335174030111171870889),(1446,797232803033186448),(1447,75264192600716640590979254),(1448,1094498968963309715),(1449,1085497268139040913),(1450,10551960978765486727194),(1451,1121529911972421813),(1452,1139547609621012695),(1453,5132066197314388150353245138157755),(1454,1139544862318100653),(1455,1062978718233084003),(1456,136904298455197),(1457,76473745663680668939780273),(1458,1044962122311327951),(1459,1035947225669820618),(1460,1058462474557808840),(1461,8670987639222433071242),(1462,9335174029561080512725),(1463,76473745650164371560169672),(1464,9298240006267967594703),(1465,13651153627726985224245),(1466,8929237561452778873033),(1467,13892935819),(1468,1058470171139195019),(1469,129207784562827),(1470,127007486197961),(1471,972895730904744074),(1472,1711436585998639164),(1473,123159933690012),(1474,10551929453568162258958),(1475,13892698187),(1476,1612398074985767010),(1477,819750800968704143),(1478,14564286664),(1479,127006881923177),(1480,4722789871267363643421),(1481,13893189647),(1482,7707632599821051413454918787891272),(1483,8855486620551492485288),(1484,129206508961931),(1485,1094493471136735379),(1486,1121529913046376658),(1487,129206509478030),(1488,1135039612953886923),(1489,9187564043225576104141),(1490,129206509478086),(1492,9298280541963685626060),(1493,1094493471136538771),(1494,1139543212648243404),(1495,136905372410025),(1496,1139544862318493869),(1497,113812742193227),(1498,14161633480),(1499,2596428235151942711924782415609888),(1500,886441239347285044121161228386),(1501,1040445326933483655),(1502,13355924648406880313355),(1503,1040455772629557383),(1504,1089990971155439762),(1505,8523368657784717525126),(1506,1044962120431968425),(1507,9150666051479267909830),(1508,1139543212782157992),(1509,56221839815635784063762582),(1510,133605831155925),(1511,1121530463137489065),(1512,139104932765880),(1513,113812943519879),(1514,12618090910408166268950),(1515,5903674262249538740366),(1516,132506721837201),(1517,8966090515553747280019),(1518,9298280541962477576307),(1519,8966104026902922125513),(1520,14020102025499160445013),(1521,9335137988668561154249),(1522,1139547610829095128),(1523,1139547611097530584),(1524,1139547611097399497),(1525,1139547609419415733),(1527,16443343048),(1528,139104932864217),(1529,139104932864160),(1530,4722789854223926640666),(1531,1950089428668301334),(1532,132506722140360),(1533,14905478146905801613352),(1534,972895730300936330),(1535,972895730904776839),(1537,1094503917571096746),(1538,14020102025498287628317),(1539,118211392684167),(1540,1842004685268148230),(1541,1824007878944710662),(1542,15101132957),(1543,13429788193594314203180),(1544,1058459725644292241),(1545,136903694803081),(1546,1094503917571219669),(1547,981904030141407378),(1548,32039412254177976394047494),(1549,9187564045425740357849),(1550,1044962122311000233),(1551,138553096478876),(1552,1049435480939176076),(1553,128107668996300),(1554,73450914551754191149842636),(1555,1121529913046163637),(1556,139104395698349),(1557,10551947455322220896270),(1558,1040448076048335047),(1559,9335092953221707718855),(1560,9187559539076260077768),(1561,1896072624640639014),(1562,120410416398475),(1563,13651113095330338922551),(1564,1121523865061097589),(1565,932356185419800747),(1566,98416425255046),(1567,8966135548799832473746),(1568,114852675792886373519163437),(1569,1094498968963571890),(1570,73450582456316567458594962),(1571,1094495120403939478),(1572,8523413684433464967302),(1573,123709554925713),(1574,986406526565662867),(1575,16643792928),(1576,32644945066125572801159182),(1577,1040450824424702118),(1578,1040455773166624934),(1579,1612398074918617126),(1580,73450766923757856256327884),(1581,69823804979453883109982342),(1582,1666447868322136114),(1583,76473561110659443088392348),(1584,111829918476942290041921591),(1585,129206173147179),(1586,129204025663563),(1587,4722789847626051567654),(1588,11437499272096421175334),(1589,127008023109774),(1590,977399330801049742),(1591,128107534688406),(1593,1121530462130905270),(1594,127008760782983),(1595,1040450275608436886),(1596,8486511180284925698087),(1597,128106997817486),(1598,1121528813870399654),(1599,11585118260682304167978),(1600,1040450824827379878),(1601,1139537714418933959),(1602,1049465171377447046),(1603,1035947225669755014),(1604,136905372827849),(1605,129207784546474),(1606,927828394320977935),(1608,86441553675605619815735313),(1609,12617969311018801094687),(1610,76473450479738993033724076),(1611,1085496717980573866),(1612,76170628652458287556034715),(1613,13577731441903123890273),(1614,113260301246479),(1615,164378196393990),(1616,16242073755),(1617,3383424),(1618,96217938935951),(1619,8523413693231168536710),(1620,1094503917571063974),(1621,126458199138375),(1622,1094503917638443174),(1623,119861130453138),(1624,9335169527061367193780),(1625,1139539913509134509),(1626,1139539913509036205),(1627,136905372278929),(1628,76171292811814381907820750),(1629,8707921662516351344815),(1630,73450730012249808406995078),(1631,9187577545776107536564),(1633,1139547611231781052),(1634,8486321992267675230262),(1635,8966104026349072146571),(1636,127008760971369),(1637,7969961829223346978962),(1638,130304208887976),(1639,15101263905),(1640,13208386729564038815782),(1641,13577348635934797389872),(1642,1085466478122467473),(1643,134705611301043),(1644,8597223194671640666322),(1645,1139547610761617589),(1646,1085497268139139241),(1647,1139547609419653289),(1648,1139544862318485692),(1650,9187460452737296728210),(1651,13355929156955920621615),(1652,73450582442805770187129014),(1653,1094503917571219657),(1654,9187573052624927580329),(1656,9187577560622870315189),(1657,8892398125847945208020),(1658,571983915489858026226276548746),(1659,1121524415823773900),(1660,972895730301067431),(1661,129207314800782),(1662,73450730057292955868840136),(1663,136905372336297),(1664,1121514518809747640),(1665,7600878300365559554063),(1666,224308023345251),(1667,10469777441),(1668,9298276032309361516649),(1669,8707921672960638042284),(1670,1085494518286573769),(1671,9298240006267967209642),(1672,104580717454789894455574554),(1673,13355924648408021327914),(1674,8043492070650799120522),(1675,7637744776267170939016),(1676,9335169527061702738093),(1677,123709622509725),(1678,963879732268687506),(1679,1135041812513841332),(1680,9150404784419448447030),(1681,1121523315305423032),(1682,1094502817254269082),(1683,12618117945200271351830),(1684,34760565385583354819829839),(1685,8965694149300729634845),(1686,11437499272096421175318),(1687,9187577545775906193576),(1688,981870484633411611),(1689,708167594684214036332414230542),(1690,267427390867144407925154725926),(1692,1139547611231748280),(1694,32342123337929553864810518),(1695,8966104026349407748235),(1696,4464548966684519170080),(1697,711654509138894875),(1698,963872585442344983),(1701,569514684466311517818929283094),(1703,1094502817254269129),(1704,1116992771736354838),(1705,11437373169657520111647),(1706,10551960980966120611869),(1707,7969961829223145488518),(1708,1360181098931675174),(1709,11437247068317056942099),(1710,1819518574713471015),(1711,9187311814154826997899),(1712,134705208270977),(1714,12322888959833724805134),(1715,109412398870107956040917039),(1716,1099011913835569335),(1718,12765583798204147130397),(1720,11585118260681968443421),(1721,9298240006267967193133),(1722,1058470171944239243),(1723,222109000056931),(1724,1842038771873669164),(1726,13208337187768711438383),(1727,13893156879),(1728,127007485730951),(1729,13356375013869389955087),(1730,1914089222441812010),(1731,70126220951324129169359015),(1732,120410415939723),(1733,120410415964299),(1734,1751932692720738310),(1735,1121530463808970936),(1736,4612194984015730294826),(1737,1085496716705767594),(1738,113813010915503),(1739,8966135553199758000274),(1740,63145347830456800377844448818769518618),(1741,106390084321065885076029457),(1742,1751930493697449994),(1744,15906537672),(1745,16175014064),(1746,1058466322848104531),(1747,11437526291494759424041),(1748,2596457942689168883803926728884255),(1749,17833574498879822037737478),(1750,299598718729367594470465421318),(1751,9003105606937009922230),(1752,136904298823840),(1753,136904298463389),(1754,3911169165217732329512),(1755,1139543212782420168),(1756,9335174031210683621558),(1757,8195009592078595304595239553302568),(1758,1823983689688825871),(1759,950361788171845811),(1760,8670987648569691291822),(1762,129206173704365),(1763,113813010768017),(1764,139104060121269),(1765,111829881547431942942285874),(1766,16175136817),(1767,1139547611231355037),(1768,626472924366146514227314466984),(1769,9335147005214604058805),(1771,1044962121707233446),(1772,76473745650166568704188588),(1773,38689869460746878073782314),(1774,1010267275345448851108805279782),(1775,86441553765684210439553055),(1776,136904298438801),(1777,1135026959375073312),(1778,626472924366146531820909822121),(1779,62266099888730169598541846),(1780,1085496717980688557),(1781,86441664446142054620454934),(1782,18943669410329915909079727572120764447),(1783,76473745663672971553325268),(1784,316941969976580766387864338463),(1785,9335110971468507898056),(1786,113259361722383),(1787,11142761241211866308646),(1788,200662080110598),(1789,15975290212992829071374),(1792,1121528813870317752),(1793,134702188298408),(1794,9335174031210683146397),(1795,38689869402176441069002778),(1796,1824007880823758854),(1797,100949475365906288218857486),(1798,98967926169768),(1799,128105185681579),(1800,108203104088588605979025455),(1802,10603995169),(1803,109416715953224384858914863),(1804,576514084926316576),(1805,85771571437601),(1806,284753715345052498618726211606),(1807,38689795628729638756933664),(1808,5801308944721869864786460504481814),(1809,1058470170803527819),(1810,9664471073),(1813,824229108673945694),(1814,12550152225),(1816,945838393240854617),(1817,1058470171944280203),(1818,113813078196363),(1819,118211593576471),(1820,1116993321492553822),(1821,73148646198809850488078374),(1824,1499182),(1825,126458200178759),(1826,133605830647955),(1830,9187491979034602627275),(1831,16980385997),(1832,1094498968694874259),(1833,1396198901371297842),(1834,8670983143871089336523),(1835,9003105598140849766568),(1836,1058472920522350799),(1837,8892371093802672767158),(1838,1531950),(1839,1121523865061081225),(1841,72846340893919642727350406),(1842,1058466322848161951),(1843,9187577560622266253494),(1844,75264524642109967430238414),(1845,9187564043226314096814),(1847,16644489273),(1848,3357640720225304567822),(1850,7969961829223346978955),(1851,1558295504352665631),(1852,70730204155700337332338718),(1853,3357676749022323531798),(1860,70375254458400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2537134,get4 s2537134 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2537134 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x385428988c7014d 0x203c08f813f102a 0x26aa053c0ab091e 0x153400f8bb704ee) (w 0x10442a1854b18ea 0x144c3958897028e 0x64c1a688150366 0x1f7c40780a701ca)) (q (w 0x56c00383850692 0x309c1f386c50dc2 0x206200fc0ab091e 0x23cc410814712de) (w 0x144c3958721112e 0x1f7c1a688151c2a 0x2ac407848f0dc2 0x50c00f832b0692))) (q (q (w 0x19c46c84ed0ff2 0x28c09c86c5120e 0x204c21983cf01a2 0x10cc520880e803f) (w 0x198c3dc40679026 0x203440387fb100a 0xbec7298c6e814f 0x180c32286410522)) (q (w 0x1e343ca86091186 0x27941a480ab0fce 0x396294882f0d16 0x225c0738ccf1bd5) (w 0x12ec03d871b113a 0x181a09cc0ab1cf2 0xebc09c842109e2 0xd2c3ef834d1032)))) (q (q (q (w 0x12ac60680e50a52 0x7c03380a3014e 0x2082033c0d10866 0xd2403380e593ca) (w 0x19e21980a3014e 0x108450b848f0225 0x20541a688191392 0x28c053880f01ca)) (q (w 0x10cc00f806705e6 0x14745b5401f9026 0xf941ef88f880cf 0x17fc51384ba814f) (w 0x2ac19484f10842 0x4e610689e68227 0x2ac4fc89010226 0x32643ef834502d2))) (q (q (w 0x30341a682d50a36 0x226400f83491a36 0x34427284e1120e 0x11742308a168227) (w 0x32e41798aad027f 0x14e20a1c01f0226 0x153c0e5820d16be 0x205c40f87e513ce)) (q (w 0x244c3ca87811036 0xf7c055834d0fbe 0x226409f84ed07ca 0x50c00f8cb905e6) (w 0x1f2a089c9070226 0xd24089414390f2 0x16c449c41139132 0x322430c8649035a))))) (q (q (q (q (w 0xca20a3c56b0a36 0x3940b481630272 0xd343ef86c51b66 0xd2c2558c0d028e) (w 0x346068801f1132 0xd3406885fd09e1 0x7c08988990956 0x44e1a4889881a3)) (q (w 0x9dc6ac40d181a2 0xf7c1f2887f0b26 0x83437089e68273 0xf7c1f28593069a) (w 0x13b444c80a70fbe 0x3441798cb9027e 0x26a4697401f803e 0x29e22e846516ae))) (q (q (w 0x204c00fc113003d 0x14742a68c3281a3 0x4e42c685df0d6a 0xb5209cc3df07ca) (w 0x1884686414799d6 0x237c6f5415b91a2 0x1d7440941698156 0x2adc3e1416b869a)) (q (w 0x1b2c36686f70dfa 0x1b444e80e705c6 0x205c3d283af0396 0x6ac4bf80ab1032) (w 0x1edc06288188367 0x6cc3e5807b018b 0x64c3ef880f1026 0xd2c0ad86210a36)))) (q (q (q (w 0x56e3f280d11132 0x22640ad890f02d5 0x1b3c0738b0082b7 0x108432f893b0c0e) (w 0x146a0b5c0ab1392 0x24543ae41b38356 0x204c0ad8899069a 0xd2c0a3835e82b7)) (q (w 0x149c4f08ad909c6 0x6fa111c89901a2 0xcec19f88b70ade 0x137c27188610686) (w 0x1b40ab42d581a2 0x206c3d283e9082a 0x1f2c076816882af 0x153c0ab81b312fe))) (q (q (w 0x207c40d86210396 0x1f7c407890f102e 0x88c44c82d50696 0x55e3f280d102b6) (w 0x64c0b4c6210a35 0x1d5a0abc0d102ae 0x21cc29285a90d5a 0x9e4432892f0a72)) (q (w 0x2cbc393871f0e4a 0x1e1c0e5881b0a9e 0xd2c27787df07aa 0x34432585e9027e) (w 0x205c4078b830af2 0x20540d18815103e 0x88c44c87b70fca 0x2bba0abc15702b6)))))) (q (q (q (q (q (w 0x272421089c5091e 0x56e055880f1032 0x204c0ad834b028d 0x20644bf816a828f) (w 0x206a0adc80f0a52 0x13ac1a1834d0286 0x2054407834109d2 0xd2c3ef80d109ce)) (q (w 0x13a4275814702b6 0x1f9440989151132 0x55c55d84e7102a 0x226440a8e2d01a2) (w 0x50e068815709ce 0xf0a0a3c0ab138d 0x12ac27e41578b5a 0x5ae1008b6282b7))) (q (q (w 0x211c3d589f10fa5 0x68e41c87bd108a 0x204a053c461014d 0xb563b38e1b094a) (w 0x6fc2b68cdd1a71 0x30416a81a2864f 0x34e41478207101e 0x68e0d887df0ace)) (q (w 0xb5619f833b037d 0x68c294831f11f5 0xf9c51f832705aa 0x13bc32c833b067e) (w 0x186c44c80a718be 0x241c068814302b6 0x161c0a98328814f 0x31cc0c28cc30216)))) (q (q (q (w 0x31bc22285fd17e6 0x12ac4688641106e 0xc8c111861b1132 0x56e0688143014e) (w 0x205470d87271035 0x177a0d1c80f07d2 0x30840d143278ada 0x37ec3e541a38a9a)) (q (w 0x209439588130f6e 0x81c0608c8d102a 0xc9c0b581a31a72 0x123c51f87c10362) (w 0xcfc1f381bf1352 0x317c27786590676 0x1f7c0ad8b83027e 0x88c30d88990696))) (q (q (w 0x29e0688143014e 0x19042b285291ccd 0x352a060c61b1652 0x3084073819f07d2) (w 0xd340b1816518de 0xab414787df0652 0x16d42c381bf0696 0x373c4d080c10646)) (q (w 0x19042b5856509ce 0x2aec30d84eb1652 0x13a42738b5b0682 0x22640a180a709d6) (w 0xe22053c11301a2 0x3060538a17027e 0x3466068d1b1595 0x5f2089c0ab02f1))))) (q (q (q (q (w 0x2ac23a413f8156 0x56e05585168287 0x5ea0b5c0ab0a25 0x2ac0bf41798156) (w 0x5f605584be82f7 0x12ea0bfc0ab0979 0x2ac28a41a38156 0x88e05585108363)) (q (w 0x11ea147c0ab08f1 0x2ac23b43398156 0xd0605584c0867b 0xfda1a1c0ab07e9) (w 0x2ac1f943cf8156 0xfd605583f887e7 0x24921fbc0ab1255 0x2ac27943f98156))) (q (q (w 0x10ce05589c2881b 0x282a23ac0ab1411 0x2ac3c744778156 0x11ee055865e88f3) (w 0x27e2252c0ab0f29 0x2ac44f44bb8156 0x12fe0558796897b 0x2812260c0ab1345)) (q (w 0x2ac4fd44e18156 0x13ce05585ec89df 0x220a27ec0ab0e9d 0x2ac5c845118156) (w 0x145605586148a27 0x222a28bc0ab13b5 0x2ac5a045a98156 0x17f605588808bdb)))) (q (q (q (w 0x2d522ffc0ab10e9 0x2ac3c646158156 0x1a2e0558d328cbf 0x1c6234dc0ab0f15) (w 0x2ac6aa46ad8156 0x1b360558d408d8b 0x3662388c0ab1b21 0x2ac4b347198156)) (q (w 0x1c9e05587608e4b 0x36a2395c0ab14e9 0x2ac6ed47378156 0x1d3e0558a808e93) (w 0x37c23aec0ab18cd 0x2ac47447618156 0x1e2e0558de68f0f 0x2fd23c6c0ab1061))) (q (q (w 0x2ac70c478f8156 0x1e5e0558e068f2b 0x24fa3d7c0ab1075 0x2ac3dd47b98156) (w 0x1ef60558e208f77 0x21a23ecc0ab1119 0x2ac71547e78156 0x201e0558e3a900b)) (q (w 0x22f2406c0ab1a21 0x2ac70f48258156 0x20ee05588e49063 0x37aa425c0ab13ed) (w 0x2ac39148578156 0x2ae0558e388e47 0x39c38d88970225 0xea41ef899302fa))))))) (q (q (q (q (q (q (w 0x20ee077883a90b3 0xa3a060c9b50181 0x1f3c3e348618e1a 0x39345b347cf8fd2) (w 0xd340d748658956 0x21ce17388b090d3 0xa3a43ac1a90f6d 0x21e607881cb11da)) (q (w 0x22063cd861f037d 0x1904324861f1671 0x1864644856b049a 0x16c46e285e29107) (w 0x22360cd87a49117 0x203c40c89df0f6d 0x1f0c3ef48998f96 0x1c5c2de82830dee))) (q (q (w 0x204c29488991102 0x2044407881706d2 0x177c30e8da09133 0x29343f2489d8c82) (w 0x3bc14882e70e82 0x1914302853705f6 0x236430e845d0a3a 0x99445787de8e83)) (q (w 0x9dc44c8593041a 0xd7c1f283df10fe 0x204c40783690e82 0x207460681931022) (w 0x273a44cc7cb102e 0xb9c20187e500c6 0x18141b082fb0522 0x13d430e87410c8a)))) (q (q (q (w 0x226450d83df176a 0x146c0c988110f96 0x205c2b6854d181a 0xb9e40e889d0abe) (w 0x187422e8e570c89 0x1cfc37c87c28e83 0x286c40783690a82 0x1d041af83df0272)) (q (w 0xd4c3f287df0396 0x205c17381ab06a2 0x22742a6856d0abe 0x146c4088813103a) (w 0x1fe419a8b268273 0xb9e41088190f6e 0x4e640e88830271 0xd441068195115d))) (q (q (w 0x4a435988190b26 0x21e43f283490ff2 0x205c40783691026 0x2d5c0ac46b38f6e) (w 0x1c00e8c170322 0x2e40df8033000a 0x18c6fa8c9d0b7a 0xf9c24788110d66)) (q (w 0x9dc5298b8d16ce 0x30342ef856d1b46 0x207425785190962 0x7609c88dd07ca) (w 0x1f2c09180ef02ed 0xa1c3d281a106a6 0x204c3db801d0fbe 0x368c40b848f1022))))) (q (q (q (q (w 0x2e346068b67101e 0x23741f28a530962 0xdd4731401d8272 0x12ac60681ad0ad6) (w 0xff45da84848273 0x1f2c091885882ef 0x146643781ae87cf 0x1f945cd81fd0015)) (q (w 0x14ec28c87df0396 0x1f2c61586950f02 0x7f603187b70326 0x10040fe8bab11ed) (w 0x7f644883eb0a36 0xf7c4c9818507cd 0xd8440b87b703fa 0x22742a6855f02ee))) (q (q (w 0x22440c98139183e 0x74255801f0a36 0xce200ec813103a 0x12c4441401f91c6) (w 0x7640e801d136a 0x138c46888dd1105 0x61640e801d0273 0x10041c58e7507a5)) (q (w 0x21fc27a41fd8806 0x1466035813e87cf 0x1f7a282c0230a09 0x2a541e746b384ea) (w 0x34626980d090b3 0x127624e84a10dcd 0x100a250c2d70615 0x40c493486f8106)))) (q (q (q (w 0x220e0848bfe90f3 0x6c244cc07b079d 0x31bc2b9489d880e 0x227e09081788ae7) (w 0x43600280090219 0x22be348871f02b5 0x27a2458c1ef04b5 0x189451a48bd8886)) (q (w 0x231e47f81b09183 0x936529824d13b1 0x150246fc5b10bc1 0x22fc11148e58a9a) (w 0x23a63348495097a 0x11ea0b2c1650171 0x23e60bd88ed912e 0x294a47fc21709c1))) (q (q (w 0xe6c4ca49078b5a 0x249633587949227 0x204a431c27d10c5 0x2ac41a0492797aa) (w 0x14743b1492b8bee 0x259e2148146927f 0x2686077801f02f5 0xc0617e83010eb5)) (q (w 0x268e14e81210ec9 0xd023b2c29d0ec9 0x372432249ab8852 0x271644b8a789387) (w 0xd024e3c2850fbd 0x147c54349cf8e26 0x157c60d8a3493b7 0x27861a981ae93bf)))))) (q (q (q (q (q (w 0x68a4f2cdf90b55 0x1c1c48089f18852 0x28e440789f7960e 0x205c24784b1095e) (w 0x133c4098c1b0abe 0x204446e80e5003a 0x247c37083450956 0x306c2d7855f0a56)) (q (w 0xd1446e801d0bd2 0x25da48fc6e101ca 0x123c5ea89f981e2 0x39400e84ab1022) (w 0x286a4fdc6e1068a 0xea41d7880f14f6 0x27ec38389010346 0x10a448f88190962))) (q (q (w 0x39400e84ab1022 0x1eda383c6e1068a 0x1c3c44b8a7909ca 0x1c1c3e580ef17aa) (w 0x12ac408848f003a 0x1b84072834511ba 0x247e6fa897c8e0f 0xd142588707136d)) (q (w 0x17a459887078dc2 0x1b841a280e5003a 0xd840778902936f 0x6ac05b87cb0806) (w 0x26d4409851b003a 0x1b841a289b70ad6 0x146a4fdc70701ca 0x15ac6068a05835e)))) (q (q (q (w 0xd1438386e1136e 0xd8448189f901ca 0x286c4da83a91026 0x1c1c00e85e91666) (w 0x20444db856b0dc2 0x325a504c0e5068a 0x14ac04e828d169a 0x742f487071666)) (q (w 0x282e370834501ca 0x30ac3f283490f69 0x1f2c345cb850d16 0x282420180631416) (w 0x15b428d819313f6 0xf7c54583d3181a 0xea40d1871b112e 0x10a42f48b331436))) (q (q (w 0x15ac4da8813003a 0x1b841a28811136e 0x204a4fdc70701ca 0x61c3e5468b8d16) (w 0x64c031868b1417 0x15ac4da8c0d0a36 0x3943708345136e 0x8405d468b8e0e)) (q (w 0x1a2c2018c851412 0x225c4fd85e3074a 0x2a2c21481a30e36 0x26d450d88130752) (w 0x2ccc4db856b181a 0xd14072801d0bd2 0x1a2e40887070dc2 0xce24dbc3df07a1))))) (q (q (q (q (w 0x1a3c470815f022a 0xcd4482871b0e2a 0x20843db81290a2a 0xd14072801d0852) (w 0x98208ac8130dc2 0x1c3c0d588eb1bea 0x3c452c83390f96 0xda428d81930396)) (q (w 0x1c1c2f48b33102e 0x2044214868b101e 0x1b841a280e5003a 0xce438788970f6e) (w 0x8341a487e501e2 0x1fe411485970fbe 0x146c0c989b7022a 0x2ccc40b83690a56))) (q (q (w 0x1c1c345880f0bd2 0x7440888130852 0x57e370834501ca 0x388c08ac1150ff1) (w 0x64c07889030752 0xd14072801d1026 0xd2408a42298dc2 0x64c0af82290fca)) (q (w 0x205c1b4852b0a36 0x1b8400e85e91666 0x203c1a280e50e0e 0x26d208ac8110d16) (w 0x742f48115166a 0xd1407287070dc2 0x45459a8c0c822b 0x1c1c370801d0bd2)))) (q (q (q (w 0x206208ac34501ca 0x26d4409842913b6 0x20444e8854d0ad6 0x2ccc40b868b101e) (w 0x1c1c370801d0bd2 0x45608a834501ca 0x8720afc25f0fbd 0x32c161836d038a)) (q (w 0x14e44e9803f0476 0x15f42f885f70a6e 0x253c3c083411a26 0x1bcc37a890112c2) (w 0x20620e2c3af0a3e 0x1174566421d9496 0x1c1c08a86e10a36 0x2ec02283a48453))) (q (q (w 0x2dfc06040458802 0x742f48b351666 0xd1438386e101ca 0x21e41838059022a) (w 0x5dc4eb8b310ada 0x8a40d78b330182 0x303423286450a36 0x742f48115166a)) (q (w 0x1b8407283450e0e 0x1841438d1680b3 0x23d40de8d5f0fbe 0x6bc02c87e50616) (w 0x39c17d89d70452 0x117423284890c8a 0x205c606851b06ba 0xd84598856d0a9a)))))))) (q (q (q (q (q (q (q (w 0x2cd459980c102ee 0xd1400e85e9022a 0x16638386e101ca 0x24e4030c09d035d) (w 0x5de18580b7037a 0x18ac0de80610519 0x6ba030c0b70c8a 0x1840bb822986a2)) (q (w 0xd7c1ef8401016e 0x30344da805907ce 0x15b459980c10a36 0x17a408a8b351662) (w 0xd1438386e1003a 0x22844c4401d81ca 0xd243fc87a51032 0x1364409844f1996))) (q (q (w 0x1e6202cc19f003a 0x1640048061813e 0xa0c3ef889104ee 0x1b1c180876c80b3) (w 0xd441a687e50ff2 0x192c40b8819103a 0x257411a83d50b8a 0x257402c852b003a)) (q (w 0x6fc14182430fbe 0x14ac3048d6106be 0x3804322856b0ada 0x18bc48586a70c92) (w 0x281c5314059803a 0x2dd45ed89bb06ea 0x224426884e311a2 0x45600e891501cb)))) (q (q (q (w 0x134409c8b7511a1 0x19046b081be82ef 0x32242b582358b76 0x37240df42c3803a) (w 0x804161835f0b72 0x45402c801d02ee 0x16e42ef863d1762 0x5dc10082c306be)) (q (w 0x16608a8059003a 0x17942f1856b1b6d 0x16600e811500b2 0x22442018aa307f9) (w 0x5de242848b01ae 0x394180c7671029 0xc0202cc01d00b2 0x3961ad890f14a2))) (q (q (w 0x372432d8c29037d 0x189432289a90b5a 0xd160728115003a 0x117424482ef0615) (w 0x18944d4864505a6 0x1f921d2c01d022a 0x205c40c881d0d8e 0xe961d2805887cf)) (q (w 0x1f9428f867f1a59 0x18ae40b8819103a 0x6fc6af809f03f9 0x2d741a5834d11de) (w 0x26a400e862b0ff2 0x191417d86410a9a 0x28341b082ef01ce 0xe9422e8489090a))))) (q (q (q (q (w 0x19141a2852915b2 0x39408a86251182 0x7402c835b06ba 0xd541ef8d9480b3) (w 0x30a414640e5861a 0x15b4072865b069e 0x2ca42f185df0c76 0x1642558301003a)) (q (w 0xa346148b5c81cb 0x39431d856d06a6 0x2ca42dc85e30bbe 0x1642558301003a) (w 0x196c19f81be81cb 0x1fe208ac01d19b6 0x18ec2b6811501ca 0xc0459485b90bbe))) (q (q (w 0x39602c801d0956 0x16407286211229 0x39c43fc4059803a 0x30a432d8cd70652) (w 0x2d34146815312ba 0x61c13687cb013e 0x15bc1d480630096 0x177c1fe840307c2)) (q (w 0x139c56989690bc6 0x204c28d819311a2 0x7448a890f09a2 0x238424c814281cb) (w 0x207c3db85150e2a 0x298c1b0881309ce 0x245400e84e309a2 0x1e6c40e41539022)))) (q (q (q (w 0x14a4408842904db 0xddc26f81531026 0x234427184d114c6 0xfe20a9c915003a) (w 0x1f9403481cb01fa 0x1f2c1a583490fbe 0x20443d28817069a 0x64c02c81530ff2)) (q (w 0x9dc1bb86570a36 0x16b4531839d0bca 0x234427184d101ca 0x3964878915003a) (w 0x2ddc1e98c3b0461 0xbbe00e84e30486 0x2ddc119834b0461 0xf4c50d43458486))) (q (q (w 0x17945bb85b90ad6 0x3921d2c9d90bc6 0x10a445a462b8c82 0x7432588110cff) (w 0x5454d468b8ece 0x1c3429e81f10672 0x1dbc3b883b51112 0x213c28f85f109fa)) (q (w 0x5641a883d10a6 0x1dac3b785c71b09 0x206440b851f0be2 0x18ac304868b002a) (w 0xe34061890d103a 0x283c50d8c850016 0x2ddc53183d306c2 0xc04271820d0c5e)))))) (q (q (q (q (q (w 0x1640728345074a 0x2aa43224015803a 0xed66418a628187 0xe9418084e3002a) (w 0x39402c801d068a 0x100c0c381ae802b 0x6bc1a8830a868b 0x21a411743a58372)) (q (w 0x192431389e1074a 0x23441a2839d0c82 0x139c28d8b7701ca 0x30a1a2c301003a) (w 0x30e459865b1352 0x32241af8a53146d 0xe9431280c2874b 0xd142d6805901ca))) (q (q (w 0x1f9200ac015003a 0x2a32061c81d0eca 0x27642f285b90ad6 0x2aa21a2c5d90bc6) (w 0x196a27ec01d1852 0x18ae1a285dd0c7a 0x13f431582350bbd 0x3945d7801d00b2)) (q (w 0x18f65f488d0846b 0x8d600e80e5046a 0x25ca363c5dd0c91 0x286c2958a8b12ba) (w 0x1a9c3638c8914a6 0x16400e8345046a 0x234211ac01501ca 0x3943248a63073a)))) (q (q (q (w 0x7411a830109c6 0x2344691852a8d8f 0x5436385b50b1e 0x39435382350602) (w 0x15c44684015803a 0x740728015037e 0x3945f582350602 0x1b3c3444015803a)) (q (w 0xce44d9870f0fbe 0x240c40b868b0752 0x3c41b08377103a 0x8240d783a7121a) (w 0x139c28d80e5040e 0x164408801505f6 0xc0400e88d11026 0x18c63d4209846a))) (q (q (w 0x1b2c46a825f0c82 0x1f7c42e81cb05c6 0xbec072881706a6 0x74468881b002a) (w 0x1b043f282350602 0x6fc31381af01e2 0x146c07287e50412 0x234402c881109ce)) (q (w 0x2d2411a8301003a 0x146a104c01501ca 0xc0400e84e70452 0x6f400a830b046a) (w 0x296200ac2090372 0x23ba104c123139e 0x2ebc324422997d2 0x15c6114801c846b))))) (q (q (q (q (w 0x15c4344c4d10601 0x1f3c09f46c7803a 0x1c1e0cf87cb0dc3 0x5607286c70029) (w 0x39648784b10601 0x190a363c4d10039 0x1f7a3b2c34f1272 0x1c1c04e834d0cfa)) (q (w 0x147c2be8753112e 0x14b440e8b2b102e 0xea4031859904ee 0xe6c20189951032) (w 0x245432b876500b2 0x742ef85bb0d8e 0x541d080e5125a 0x18145d7897a8cfb))) (q (q (w 0x195c3b2867d1a72 0x177c2dd892d0986 0x245400e80e50742 0xff45f180150d8e) (w 0x5400e839b01ca 0x1a26344801c8cfb 0x72363c91d1415 0x1c1e48a867d11a2)) (q (w 0x286c52985b91359 0x16400a867d0e0e 0x238c19e4707803a 0xd8403186c68ecb) (w 0x16440883fd0802 0x745f98193091e 0x1c1c180890f002a 0x5633e8015171a)))) (q (q (q (w 0x16629b85c70af9 0x4a409988750f95 0x19f64b489ac8b8f 0x2452363c0b70805) (w 0x19022b8c3010ae2 0xa240df8d610bba 0x32dc00e8571068a 0x1c1e48a8301002a)) (q (w 0x14ac1e9822f12b9 0x286c3538a8b07be 0x1c1c6448dc919b6 0xa1c0df8d61146a) (w 0x742b883450512 0x245400a8301196e 0x6fc6b089c287a7 0x32dc00e85e30512))) (q (q (w 0x15c648a80150602 0x29c468a832906a9 0x12240478083011a 0x177418382cb008a) (w 0x19043228c1308ba 0x195c0df8a6306be 0x16ec2dc85ad0cb2 0xb0c1148abb0ae2)) (q (w 0xc0465b801d07a6 0xca2022c915002a 0x2c62887f90556 0x131c031808914e2) (w 0xff4201886f0752 0xd7c40c839b17c6 0x16642dc85ad0cb2 0x16f40df8277003a))))))) (q (q (q (q (q (q (w 0x1f7c48a8cb708c2 0x540228da3050e 0x2345e542ab8602 0xff42008481005a) (w 0x196c5c682cd16ce 0x32245298dc919b6 0xa1c0df8d610556 0x1142308da30b7a)) (q (w 0x7448a8301196e 0x2b4c363402d802a 0x54c3fc40458bc6 0x138c53183750cae) (w 0x2f8c28d80450b5a 0xb4268801511a2 0x240c4094153803a 0x6143e58b3f0fd2))) (q (q (w 0xd840d9881102a6 0x6fc20083a906ea 0xe742f2828b016e 0x16ec27185ad14c6) (w 0x13445f1851b008a 0x7400a802d11a2 0x2074481881082a7 0xd2415687cf1026)) (q (w 0x1d2c0df81530652 0xa2c05b84010752 0xdd41ce85e505de 0x16b432c8a6306c2) (w 0x146c0d980450b76 0x134400a88d117c6 0x54e00e802d09c6 0x1a9c5ab8d69197d)))) (q (q (q (w 0x1084345881d0c36 0x26e4349890102fe 0x204c487801d1022 0x3941ba8176830b) (w 0xb426f84e306be 0x2e5a0bbc153003a 0x186c48689a90aca 0x1c7434583a9103a)) (q (w 0x61407787f91cf6 0x1f2c09181771022 0x3945f981b30326 0x243c1af87b71026) (w 0x137c27184e702a6 0x5400e802d09a2 0x1c2a016c80f002b 0x2a84583859915ee))) (q (q (w 0x19ca0a9c51f06d2 0x6fc15e83dd062a 0x1f7c3ab82830dbe 0x344c10982170b56) (w 0x1ce437e8961129e 0x7432585370e7e 0xc042e289150c5e 0x24aa0bbc51f005a)) (q (w 0x2792155c42f0542 0x19ca161c21b0426 0xb0c68987510dfa 0xbbe1d7864b0556) (w 0xb0c34c84250ec5 0xbbc09b81350cda 0x192c0bb836506da 0xb418085c5003a))))) (q (q (q (q (w 0x4dc33941778a3e 0xaae09a82aa8587 0x19e437384250345 0x641b282c30556) (w 0x1e0437e85390a6e 0x5dc2be874d0ea2 0x178c2ef854d0ada 0x204459483d50b72)) (q (w 0x123c00e851f02a6 0xb41d789150602 0x2f34051879a8033 0x204c00c881d0c36) (w 0x6648a8015003a 0x37443983a10c85 0x186c47d860111de 0x30c09087b68147))) (q (q (w 0xa1c1a9819f0f96 0x20441f384dd0fbe 0x8040df8b29167e 0x190c2dd85b905f6) (w 0x171431785df0bca 0x205c40c80190146 0x2454180830d0a52 0xe846448657003a)) (q (w 0x2064294801911de 0x205c1808915003a 0x243688c168033 0x994117852b0c0a) (w 0x164c2c68813059a 0x23bc536865b068e 0x176431d84eb07be 0x2bfc5d685ad116e)))) (q (q (q (w 0x5400e830d0032 0x45200cc301122a 0x22dc051c3270c76 0xc0448a801d0b5a) (w 0x245405185de8187 0x186c23340a38602 0x744098aa1103a 0x20440168915091e)) (q (w 0x225c0ca885681bb 0x1f3c147870f09ba 0xd2c1a687df0f96 0x204400e802d0692) (w 0x2ca4408836901ba 0x14a405185990b72 0x643fc80c31032 0x2454247801d102e))) (q (q (w 0x34d200cc02d0602 0x131419487f9042e 0x140038231182e 0x70413487df03c2) (w 0x18141af839b0a92 0x13f40df82cb08c2 0x186c69c82011692 0x2ca4518851d0a5a)) (q (w 0x9dc2cc85b91032 0x2764529824d116e 0x5400e80190abe 0x1fe200cc301122a) (w 0x3c43f240a38692 0x90411d831a8187 0x250c1d08a3081bb 0xebc4fb411586be)))))) (q (q (q (q (q (w 0x205c40884d11026 0x64247801d1286 0x54e40c8015101e 0x2eb40a9852d0229) (w 0x118400a801d09c6 0x1f2a0a9c019103a 0x96c03d82170ed2 0x1f7c3a988eb04be)) (q (w 0x9dc0e082690afa 0x24b42a485990a3a 0xe84230867d022a 0x134440983af0736) (w 0x234457f84e31032 0x5400c880f003a 0x14a4581879a822b 0x188457f83a1022a))) (q (q (w 0x11840a988d109a2 0xd7a08ac019003a 0x243c07284af09c6 0x6600e8019022a) (w 0x3965ea89c50e1d 0x15940ca8e431075 0x11ac0b7890f002a 0x234400e830109ce)) (q (w 0x48c072881d121a 0x6400e84e70f6e 0x3960778301121e 0x59c28e8537102d) (w 0xf3c3538def0b9e 0x11b440c881d00ee 0x39dc69e8a5d0846 0x24043c086f71476)))) (q (q (q (w 0x1a4c34a86970ff2 0x6540778a79030a 0x192c46884df071a 0x5bc40d890f0ece) (w 0x48c072846b0972 0x6418084e70f6e 0x39043f240e5803a 0x225c0bc861500f6)) (q (w 0x456091817f0e36 0x1a4c48086730439 0x108424480e70226 0x64c3208657022a) (w 0x14ac5f9839d0246 0x29c5658ac50f6e 0x234426f84e309ce 0xc0400c8015003a))) (q (q (w 0x243c07288110972 0x743258767116a 0x45600a8df681cb 0xf3a0a9c29d05c9) (w 0x9720b3c015123e 0x1f7c42e820d1bea 0x5de00a83530b26 0x20641d7851f00b1)) (q (w 0x23ac4b0878102ee 0x59c37d86f30dea 0xe7420a86410cae 0x2b1440b87a506c2) (w 0x29c56581b3103a 0x5400e88d109be 0x1f2c40d83010032 0x243c344881301ca))))) (q (q (q (q (w 0x1dd428f8a7e80b3 0x1ae40b341858852 0x5de3d2841502ee 0x1dd40c2896d0389) (w 0x205c72181771032 0x1f2c4878019002a 0x206c3d2841501ca 0x164408881d0852)) (q (w 0x26220bbc6891026 0x2ac4630418581ca 0x18241a687f914ba 0x139c2b287b70c82) (w 0x6400e864b11a2 0x1f2c180890f0ece 0x1f94344881301ca 0x5dc0c281c5903a))) (q (q (w 0x1b020bbc0591022 0x6400e88d10cae 0x175a0c2c301121e 0x217408a85f10a62) (w 0x23ac4a7875f0fbe 0x1bec37986f106a6 0x1e9420a860902ce 0x175a08ac5990852)) (q (w 0x1bc41a9875f10ba 0x454320854d02ce 0x16640c288171c86 0x6400a881d02ee) (w 0x204c07287cb121e 0x105402c88110d12 0x1cea08ac81b0f4a 0x390c6f781670a3a)))) (q (q (q (w 0x1f2c00a8b6d102e 0x1e9420a868901ca 0x64486854d1036 0x23420b3c01d121e) (w 0x24340b381778aca 0x243c00c801d022a 0x1f2c0d980590602 0x16600c830101ca)) (q (w 0x10a41f9877b0345 0x2fdc37d411586d2 0xbec3ef83f30396 0xd4c1b080e70fca) (w 0x2b144c383511a02 0x17a422781151022 0x1e9420a8813121e 0x6407287cb0366))) (q (q (w 0x137c46883a91036 0x24002801d0602 0x16400a8689136e 0x29c0b340598a5e) (w 0x542978059103a 0x3943e581b30d12 0x204202cc0190602 0x24341a88acb038a)) (q (w 0x234402c88170aca 0x3943e58689121e 0x16600e80190602 0x1ac2072c3530141) (w 0xbec46941158032 0x72c28f8d010a7a 0x14b459e8817142e 0x1f7c2f480151032))))))))) (q (q (q (q (q (q (q (q (w 0x1224073848506c2 0x189c18541678032 0x2d2c50b8a351c02 0x45448a816715fa) (w 0x204424481070fca 0x6400a801d06a6 0x456214842100b2 0x28d40c2c8370c81)) (q (w 0x146c2e38768838b 0x285a100c019122a 0x2bf40b3421d94a6 0x1f9400e8353043a) (w 0x642448107002a 0x164c00483d0820f 0x22cc1a6887314da 0x14a416581bf0b5a))) (q (q (w 0x18042b6855f0c0a 0x2074353890d0c36 0x59e00c8015003a 0x1f9473780c311e9) (w 0x7445b83510a9a 0x5f43bd87c2843b 0x245428d80150b8e 0x20641d787df0032)) (q (w 0x1b2c37b87c28463 0x1f9473780c305c2 0xa4411887f9137a 0x1f7c10e85290c0e) (w 0x205c1b481b306a6 0x29c40888d112d2 0x245402c8019003a 0x59c40e80150972)))) (q (q (q (w 0x16421084b9022a 0x6cc1188768843b 0x6448a85ad06a6 0x4540b3801d043a) (w 0x8c602c84210972 0xda440b83511cb5 0x137c1af823106c2 0x4540b389150032)) (q (w 0x8742dc84210972 0x204210ec01d00b2 0x245428d821d159a 0x6425c811502ce) (w 0x204a08ac42100b2 0x87600e891509a2 0x204c118cc8911dd 0x16408a821d003a))) (q (q (w 0x204c477856b17ca 0x6400e8115043a 0x8c448a411580b2 0x15ac5f2801d00b2) (w 0x16400c801d11de 0x64320421d922a 0x8ee2ef80588463 0x330a155c3890891)) (q (w 0x117415586a709fa 0x8ec2b5856d0abe 0x16400c8015003a 0x264211dc21d122a) (w 0xaae48a80590ad6 0xebc28f891b12c9 0x245400c890d103a 0xdec22442c3803a))))) (q (q (q (q (w 0x205c460854306be 0xaac486852d0586 0x16642dc85ad1032 0x16400c801d0476) (w 0x8744098915022a 0x14b41a98b3c8477 0x6400e8a530b5a 0x245411d81670bd2)) (q (w 0x2a72177c059043a 0x74180c58d07be 0x25e44ed4327802a 0x41c26088110c12) (w 0xc9c40c83af0a3e 0x205c40981150032 0x59c2f482ef0a56 0x16410e89150476))) (q (q (w 0xda40e28810820f 0x18243a687810a6e 0xb0c4b2857d0a9a 0x16b440c83af0a3e) (w 0xbbc40b81070b32 0x874409823b02ce 0x6400a801d122a 0x2f92083c11500b2)) (q (w 0x7400c80591212 0x242402c85df020e 0x59e00e8059020e 0x30a42b783530519) (w 0x166432d85df0bc6 0x6cc02c851f0afa 0x257c00e8019020e 0x4541d781a30e2e)))) (q (q (q (w 0xb8c1b08546838b 0x1f9473780c30672 0x1584565881106a2 0x1b3c47081c5102e) (w 0xebc0d1871b0e2a 0x234458988190a5a 0x6402c8115002a 0x204c2f48107003a)) (q (w 0x8041a041c582ce 0x147c2f887710dfa 0x14ac54e8819075e 0x138c08a80150a5e) (w 0x7402c81070bd2 0x71430481671026 0x195c4b488d08403 0x41c1008817043b))) (q (q (w 0x13440e2801d00b2 0x1e6a0e2c107003a 0x134426f8813127e 0x41c08a801d043a) (w 0x1fe41a987df042e 0x1640e2881d069a 0x16b452285d88403 0x80462382ce843b)) (q (w 0x6043fc821d1032 0x541a683530d62 0x6402c81070a36 0x59c0e2881d003a) (w 0x134429a881282cf 0x41c0d984e7022a 0xd4c0b3801d0032 0xce20c0c34d0ff2)))))) (q (q (q (q (q (w 0x14dc39f870d13f2 0x29c28e881106d2 0x1344271854d153a 0x59c40b8181116e) (w 0x45400a81c5103a 0x41e083801d00b2 0x4562688b1311a1 0x22d40538b130189)) (q (w 0x5432584d111a2 0x64c28681070f96 0x6402c89150a36 0x2f643ef807b003a) (w 0x29c0d78ac5073a 0x134426f84e711a2 0x146c08387cb002a 0x7400c8059122a))) (q (q (w 0x64c077813e82cf 0x147455788168303 0x22dc54e8af90a9a 0x138c00a85ad022a) (w 0x13440c086950f02 0x245428d81671022 0x1f2c00e801900b2 0x139c40980c5020e)) (q (w 0x64c08387cb09a2 0x7400c89150a36 0x204c69e887a818b 0x176426880ef1032) (w 0x1ac3ef87a5050e 0x59c40880c500f6 0x24543e5851b0326 0x41c02c8019003a)))) (q (q (q (w 0x4562dd8c88818b 0x11743008d291039 0x195c40c852906be 0x176440b854d0ad6) (w 0x27642f2887f0bc6 0xa1c40980c5003a 0x180440e416780b2 0x1f7c0b387a48303)) (q (w 0x41c3e5807b00d6 0x20dc2dc82aa82cf 0x744ec85e50bc6 0x31402c8019002a) (w 0x1ac3ef87a5050e 0x1643e5881100f6 0x7431e8167020e 0x5606280590032))) (q (q (w 0x1e94143861911dd 0x1f2c03d806b0fbe 0x41c02c801d002a 0x8a402c4015818a) (w 0x59e00e80c50032 0x6450e80150dc1 0x31402c81070f96 0x204c1d78818838b)) (q (w 0x1a5c37b83f5116e 0x5400e8369038a 0x31402c856d02ce 0x28a45a5852c838b) (w 0x205a100c56d121a 0x3141008811038a 0x71600e801900b2 0xebc09f891107e9))))) (q (q (q (q (w 0x204c3f2881901da 0x26a43128ac506c2 0x59c00a81c51696 0x243408387cb143a) (w 0x31400c80590ada 0x41c41641c5803a 0x7140c9851b038a 0x6428d41c58032)) (q (w 0x876083882d0326 0x8ee40981230f6d 0x2cea118c2310189 0x16b40be865b0752) (w 0x231434988191202 0x15ac55d823b02f2 0x16400c801d0462 0x1f2c10e8015018a))) (q (q (w 0x660b38813020e 0x8ec53688c51031 0x5402c8abb06be 0x204c08387cb043a) (w 0x189c0df862502ce 0x71400e80c50032 0x542b58b02802b 0x31400e801900b2)) (q (w 0x9340df4015805a 0x28d410086270033 0x2f9c2b68bc8803b 0x1665238be6805b) (w 0xd441af86251a5d 0x3160498401077e 0x23543d988a70f5d 0x12f425f83290d02)))) (q (q (q (w 0xefc26c805300c6 0x23440cf804f020f 0x1914312835f1576 0x9dc00a82b912c6) (w 0xa0c3ef824b0512 0x90c661852b12ba 0x16461480c50bc6 0x2f9c2b5856d005a)) (q (w 0xd2415d810682cf 0x2aec468819f009e 0x330c00a862506be 0x41c4b18644820f) (w 0x92c144827702ce 0x14ac4ae82830fbe 0x3142f182431986 0xb402c8c290016))) (q (q (w 0x3165f3856b0ada 0x18941af835100c1 0x41e004856b0cb6 0x213440187870fc5) (w 0x18943cc835e82cf 0x23540b380630cb6 0x9dc2b58015097e 0xa2406281070fbe)) (q (w 0x14ac4ae828317ce 0x1641218c291986 0xd7a083c02d0bc6 0x196c312834d00c2) (w 0x15ac0628009020e 0x178c141828917ce 0x18601680591852 0xd7c062c3df141d))))))) (q (q (q (q (q (q (w 0x2f9c2b5865b0c4a 0xb402c8c2900c2 0x357c68a893c805b 0xd2c1a2893b069a) (w 0x16b42ee8c5f08ba 0x8a455d88d10b72 0x6f45f3856b19b6 0x189c32282d30596)) (q (w 0x18c1fb4059805a 0x543e5819503fa 0x12ec4b08e1680c3 0x39c03083530fbe) (w 0x2aec22e83451276 0x191418380150452 0xd7c2ee85990c4e 0x1642d6856b0b72))) (q (q (w 0x22446e48be7005a 0x191416988ef0c56 0x2f9c2b5802d0c4e 0x2aec4688c5e80b3) (w 0xc1c47780590e82 0xb4313864505a6 0xb65f3856b0ada 0xb202cc4290671)) (q (w 0x328c38f401d803a 0x18670d8814805b 0x1292083c01d101d 0x12fa0e2c5f3126e) (w 0xd9c29b41fd925e 0x1264077833c843b 0x8c638683388453 0x1be40bd847307e9)))) (q (q (q (w 0x92e2fa84ba8477 0xce2155c07b02f5 0xaee1a0817b07e2 0x12fa161c1230c29) (w 0x14fc32042cf9336 0x1904250864885a7 0xc9e4af84be85df 0x166c3318ca30f25)) (q (w 0x100c1dd8c2c868f 0x107c0d843678802 0xe26208815a86db 0x37621d0c5ef0681) (w 0x118425943d3837a 0xf7e37c84bc87ab 0x112a167c3af059d 0xf9e22e84c501b6))) (q (q (w 0x6221f9c8d5097d 0x28ec0648453007a 0x3c37e878d0a2a 0x13bc25e868102f2) (w 0x17f474483950242 0x11265128816885f 0xcd46028c630635 0x3c109894688cf)) (q (w 0x13bc0bc831b0076 0x12ec36984bd0d02 0x124424986e688e7 0x12861ef87748903) (w 0x12be22184410571 0x12ce1b488610979 0x1a62260c60b0cbd 0x2e3220ec419083a))))) (q (q (q (q (w 0x131e20084030736 0xc2060c4ab0181 0x100c0fd80b50036 0x146c32483a70a92) (w 0xc6258856506ee 0x160a05ac0150975 0x1fac3e84327864e 0x2052258c4fb051e)) (q (w 0x285423d44fd833a 0x14d62dd85e28a2b 0x12f229bc29d09c1 0x2eb408345478cc6) (w 0x91c2c482328adf 0x1d72119c27516ee 0x16bc1d24571802a 0x100c0f38232874b))) (q (q (w 0x23c2f285e30802 0x22920f3c34f050e 0x8ac2cb423391da 0x23b40bc45b98796) (w 0x107c53581788b8f 0xf1c5bc45cf80d2 0x1776076884a8baf 0x5922fac54f11e9)) (q (w 0x2614324416382c6 0x2e120b2c6430c4a 0x71200fc0fd003e 0x104439341c58a3e) (w 0x1f540ce88428c2b 0x1661b480588c33 0x12f2310c9271021 0x18ae4308625802a)))) (q (q (q (w 0x2f04322845f089d 0x26741e5852c88bf 0x1aa40bc463d98aa 0x10541e746598266) (w 0xc1c30f8d8e8cbf 0xe3c1c985d28cfb 0x1a26078828e871f 0x2384252468b892e)) (q (w 0x1f841fc87d28d53 0x2f8c46843f9908e 0x1232358c51b09a2 0x1ae61bf84450206) (w 0x204440e8dcb1025 0x2072360c819102e 0x5440c8817038a 0x1b1e0ee8af4838b))) (q (q (w 0x72368c49502d5 0x21bc48b46df9652 0x1bc626e87c08dc3 0xdb2379c61b0c01) (w 0x19940b5436d8cd6 0xe2633583888deb 0x201237dc66117c1 0x27ac2ad46698cd2)) (q (w 0x199633288248ab7 0x1b82055c0150155 0x6743ca46e1800a 0x198e33187ba8e0f) (w 0x3542258c46b0961 0x9f42e7470b802a 0x199e33387b88b9f 0x1302387c015100d)))))) (q (q (q (q (q (w 0xc1c6e844c18cc2 0x19863358830860f 0x1e2a38ac19d1249 0x544f34717802a) (w 0xac600a82b08e3b 0x1a722e7c66b0b9d 0x1b74408466b8266 0x1c9e1f28cc28d3b)) (q (w 0x311c246814b14f9 0x31aa39cc4411a7e 0x310239dcc5b18ea 0x1af413f47418666) (w 0x484465427f8d3e 0xe64302469f913e 0x56e24b815a8733 0x5e235ec61d154d))) (q (q (w 0x292a0bfc17f0e26 0x383c2ef47138b86 0x1d2e64585af0bc6 0x1d3622282b50c0d) (w 0xb9417182bf054d 0x1d464578178854f 0x203c3d285030ff1 0x1f2c281c0151026)) (q (w 0xb600a802c8ea7 0x132a3b1c3690285 0x2a0c2c9444d889a 0x6e4390822f11e6) (w 0x79430488210dea 0x181445c834f105a 0xd44081848f05f2 0x2e6c1a486b90566)))) (q (q (q (w 0x1114003880f002a 0x20b42ee41e5902a 0x14f235cc0150f96 0x1c8628e84a50f02) (w 0x1f7c5b587678396 0x404246836106a6 0x1fe400480150d72 0x163466685968d73)) (q (w 0xffc1b0853a8ed3 0x226c0e580630ba2 0xc45f743ff8d6e 0x17462af8b2113be) (w 0x88a3b5c46117f1 0x108419e476d8f8a 0x1dc61e68af28edf 0x50a3bac8dd0c91))) (q (q (w 0x118461847058e0a 0x16d44988cc28ef7 0x149c51487688f17 0x1e561428cfe8f27) (w 0x1da430fc61f19e1 0x36c06c88b88f33 0x334c44a8a248f37 0xdd471a89ba8f5f)) (q (w 0x1ee62728b1a8f67 0x2cca3ddc8f30169 0xce23e1c55f0ed6 0x13ee21484fb0232) (w 0x1f1625f86f707e9 0x1ffc0918d430f69 0x16ec4b441239a62 0x1f8630d89a88fa3))))) (q (q (q (q (w 0x1e3a11dc6810475 0x199c40b47e3842e 0x141c40746679036 0xd844478e428a0f) (w 0x12fc4af857c8fd3 0x544098819075e 0x390c2b488708fd7 0x250c565456986c2)) (q (w 0x100c0258bc2900b 0x2da2403c891119e 0x100c2008b6d06ea 0x20961f581071cb2) (w 0x32f2418c997014d 0x1cc35b4835800e 0x3dc6ad483b842a 0xf5c1ed857c81ef))) (q (q (w 0x7dc0f7853887b7 0xe961ae83a4907b 0x3912423c8ed113d 0x2ff457a484d8a4e) (w 0x213e293837b19d6 0x10e452d8bcd1aad 0x21866d7864490a7 0x1fc2434cd071029)) (q (w 0x12542884873998a 0x21e610b889a90eb 0x21ee230891306bd 0x5aa44ac01508f5) (w 0x13f425188a1802a 0x22be40f802d0a1a 0x1f7c459c51d1295 0xd241a585970fca)))) (q (q (q (w 0x23cc3c08c050ff2 0x1f2c61586930d2a 0x1edc40984890306 0x3034266819308ba) (w 0x250c1af8b1b1042 0x164c2cc85af0b5a 0x18c1fe8361002a 0x60e46788170802)) (q (w 0x5413886b70fbd 0x233c40b840100c6 0x2922349c183041a 0x9c44b8822f0b5e) (w 0x1a4c3f283490206 0x10040c18b770016 0x22cc3f24183941e 0x1ad41a4858d0f02))) (q (q (w 0x9dc121825d045e 0x1a4e3ef820d0bc6 0x179235ac01507bd 0x129413b878111ca) (w 0x1ad432f881b0f0e 0x25aa459c369002a 0x203c47b84470296 0x23064a08c468297)) (q (w 0x231600a8cab0f89 0x2e2c1af85690f89 0x149c653894516a2 0x132c1d488c1118a) (w 0x2c46d84471362 0x54042807f0116 0x3922b4c3eb00c6 0x18c2b488c518ea)))))))) (q (q (q (q (q (w 0x3961d4814b07d6 0x111c652834d16d5 0x39bc17147c58996 0x39607287c491a7) (w 0x12943c08a1312ed 0x39428e8527102e 0x1c47b8015000a 0x1f1640880970fbe)) (q (w 0x396293895901c9 0x166437186fb1729 0x22d41dc85930dda 0x102c20780350092) (w 0xf3c3b1800b0826 0x1be43868421088e 0x328c25e84cb0f12 0x205c65588c50752))) (q (q (w 0x20440c687c501ca 0x542bc85e900c6 0x52c2b487a50972 0x236c66388c081cb) (w 0x39607284411566 0x29a0a5c8b30f49 0x25da1dcc09901ca 0x1f7c1dc88110296)) (q (w 0x18c04b808511ee 0x9c6548817000e 0x1abc10f4097804a 0x4c460581330297) (w 0x1adc3c388f9046e 0x1f9409980a28263 0x11ec44b813102f6 0x15e400680ef002a)))) (q (q (q (w 0x204404b87cb00c6 0x9c65488170fbe 0xce2051c813004a 0xfd420784230d52) (w 0x1f9407e83df1aca 0x1e944078e43069e 0x204405180870136 0x205c006801500c6)) (q (w 0x1f2c01280271952 0x140a051c813012e 0x26c3d2819b0696 0x21e04b87cb010e) (w 0x204c00a80ed0261 0x1fe409981468263 0x1f7c09887e50692 0x542bc8063010e))) (q (q (w 0x25c3e58817001a 0x28c55984211026 0x21e01280271952 0x28e04380271329) (w 0x2472098c4411565 0x25c3e58063092e 0x21c0988e431022 0x28c01280271952)) (q (w 0xf7e1d488c48773 0xfd609880630996 0x102e00a86a90ec5 0x1f941a484d302a1) (w 0x10841fa811f0a12 0x20443e588170816 0x27d2205c8150262 0xe9c34c854d0d46))))) (q (q (q (q (w 0x35941eb8395136a 0x1a5c52f87810dee 0xfd409f811f0d2a 0x18c210846f08a6) (w 0x1f2c00d85790bd2 0x123c40a88171022 0x4c472183b90816 0x25c04380a3101e)) (q (w 0x6e01280271952 0x1fe426988470f6d 0x6c00f87e50692 0x28c72183b9102a) (w 0x25c3e5801500c6 0x32a404381311022 0x65200dc025004e 0xe9e41680a389a6))) (q (q (w 0x6e04b80870036 0x2312043c0470c6d 0xea44b5880f00c6 0x25e00d80870996) (w 0x101c2878a670901 0x1be43868d650ec6 0x203c23d84bd112e 0xd43e5801500c6)) (q (w 0x10645ca43b9902a 0x328c2fe8e890f12 0xd8400f87e50cd2 0x67c2c98599132a) (w 0x20841dc80830f4a 0x134c26e838d102a 0x2c024804b162a 0x18c04b8421088e)))) (q (q (q (w 0x1f2c00d80150bd2 0x25e297846b01ca 0x1f941a488470ff1 0x1afc4ca8361003e) (w 0x1f2c00a80630106 0x108404b87b701ca 0x26821dcc04b0996 0xfd63db87cb0242)) (q (w 0xd243f28195003d 0xee472183f50ff2 0x18c02584cb0842 0x14bc23580e50f96) (w 0xf7c40743b9812e 0x2c223896b0996 0x11ac00d80630772 0x5442343b98a5e))) (q (q (w 0x18c0ca87f907bf 0x2c0a787b70f96 0x6c04b83b9008e 0x70428a409781ca) (w 0x1f94653829101fa 0x21345a8896b0c0e 0x149c4ac800b088e 0x542358097102e)) (w 0x25e07287cb0036 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(10,129),(12,1121528813870022824),(13,133606434529415),(14,1139547611097399503),(15,26297162157928485549760526),(21,119310837670039),(22,353),(24,1121523315909451977),(27,4612122900030191558685),(34,8892393606853006991505),(39,13892804747),(44,103367400792108542871592982),(46,8892109854235006476430),(48,123155772473377),(51,8670879544034477555811),(67,986374640459964550),(75,1094503916765306967),(81,123709756260385),(82,117659959279767),(83,133605294268622),(85,16644497505),(90,416),(96,9187514500331140137160),(97,12214525975),(98,13893214343),(104,1089998118517923997),(110,1414190210337841178),(114,1094503916765438095),(123,11437373171306787553299),(131,1139547611097399374),(134,117658348609675),(135,12987070831177098764368),(137,1288047087694594070),(138,1139547611097276589),(142,4722911475605000609830),(145,8043618172539943247899),(152,1094495120403849351),(156,1139547611231822049),(159,1288047087694561294),(161,1540279456911474758),(163,70374851756058),(165,14905446625006609326090),(168,837756402579759239),(169,11437499272096353927190),(170,981886983952629915),(171,9335169526511544615112),(173,12987084341975980834848),(175,1360182748199043086),(177,707150363380269192),(178,9335174025161289031864),(179,6125867125761287662362824324538382),(180,139103322169504),(181,1585337444088872992),(187,1139547610560651489),(188,1288047087694594062),(189,1288046537603203086),(190,190221619118106),(191,3357676734178849406990),(192,134155586912370),(193,72846451614924178816843976),(194,75264635318065312367788238),(196,3099395317538511470598),(199,17833685210871661313736710),(202,10604478497),(207,123155906691105),(209,190221619183690),(210,109412398870107956041179215),(216,1585337444088807456),(217,123709554942097),(218,911232676960712175905661231149),(219,222104838832168),(226,1089999768120098866),(227,13208413748962376736809),(234,1121523315976298665),(241,1035929631336022183),(242,338961617520547595412119079787299429498958),(243,1085481322133446801),(244,74962034905763282190721184),(248,891425031574052344718489616454),(254,3022976),(256,9335174030110903435433),(260,225331384312115152915699851293),(261,15637487750),(270,13208337187768711700553),(273,1585337444088873040),(276,1540297598853333023),(280,1932092074401251350),(281,4722776342873476685838),(282,1121528813937426601),(285,1062178850905948235338357096462),(290,626472622208528154501192302766),(293,576524531696025650),(294,136905372786861),(309,100067437764751),(310,9003029041347177382002),(319,4132304886632550826000),(327,1540279456911376406),(337,17531416866987303042629638),(339,6287829244992428595538186706436102),(341,10551893420373029634070),(344,73448995856122863337988127),(349,57496048109911269118111202800784588822),(353,1288079524898267165),(359,4722852930459380867114),(361,9187577554025263595719),(362,139100906021032),(371,94909975052706117683920943),(374,75264598474127207284015278),(375,1121523865061081256),(377,138553499271369),(384,76473450484247543148134606),(387,76473745650164369345388712),(398,94904624852840169098043423),(401,9335174031210683580598),(403,576519582752784426),(407,1085494517279613073),(408,14314948153214964662301),(412,1540278906820018198),(414,1540279456911474710),(416,1558295504352788506),(417,1504246261309063182),(418,76473745654661373983580336),(419,563013732679901244),(427,34457559077345613054541842),(433,297137346941367964621597106216),(435,1040451924674601102),(438,1585329197751205905),(441,30830486416546749686562822),(448,8929206034605582499975),(452,12987016787981637378080),(455,13577380161132188737607),(460,9003105598140916899991),(463,896304296508899468),(464,104576326593708772664172570),(466,9187564045424532250829),(467,14698135585),(469,34759974995184208725999622),(474,76473192207307014982459596),(475,32039633624114613744893962),(481,1117025214578606280),(487,1504246261309030414),(489,9335174029561348718773),(490,123159866687688),(493,1630361895557537869),(494,921139219441970303187357696050),(495,265729972281516046),(496,74962293200719308108980422),(499,14363025563),(500,131951059410991),(505,2482304),(507,576478346570022926),(508,326708294157513406181957256344753058005006),(511,487334531986583714675317283691045404925994),(516,1540284404713799735),(518,12987016787981636993041),(526,1747449987371507729),(529,27506272503543844001349638),(535,38689205305878437075083293),(537,563016481593032760),(548,13208904651218371756102),(550,8929210537655118545042),(556,1666466566462398514),(559,9187568539678109270162),(563,7708093146764150943407310551359514),(569,21269818298956882983922769333749760018),(570,576491542320398358),(571,576527278595825714),(572,576527280542253112),(573,3539072),(576,1837521980254511180),(579,9187577558973267247304),(590,224306882355276),(592,38689574294820702671994959),(594,3440768),(599,8080642294215360282803),(600,846816880043695580120248672326),(601,4722830402015615115286),(602,76171182140359338062487722),(605,3408000),(606,3506304),(607,3473536),(608,68727597850732),(611,14564319374),(612,102261762416683),(624,576493191252230170),(631,576478346570055702),(632,7969961829223347151006),(633,7708172398800220013494626989596701),(636,563013731606028348),(637,12618090910408099020857),(638,15032655903),(639,10551974491763392094230),(640,856757874586221213928269291551),(642,1089990971020664967),(643,10552465399517012033567),(645,4722722293080878473238),(648,576514084523606048),(649,576510785049026589),(651,563012083009781840),(652,10551893412126692392977),(666,139104395591853),(667,4722884429266077171738),(672,108202698242195238399959087),(675,28723617905),(683,4237642543515028428393852329292736487647207468),(684,7627077366491404415415201427030088),(685,129207784661197),(689,1085494518957400233),(695,9335174030111171772494),(696,26391433527334),(697,8855486620552029077654),(698,76171477306278366437531848),(712,8670987641972487217325),(714,9187577560622870315190),(721,86867525984283),(722,37783396502006285545832488),(723,7707632599820903830494030009606216),(724,4722884455657577693222),(731,1058458625931321514),(732,1058470171138973835),(734,1121528812594897041),(735,9335151511563211866289),(736,9298244509316563935374),(739,576478346570055694),(743,279807093454505574191325200401),(744,9187564045425673248975),(747,1058470171944542347),(748,139104396075184),(750,4722776342875020197919),(752,1121528814205984944),(758,576524531696156754),(762,299615645461810701747874029590),(766,70375254392864),(767,544999334170386520),(778,4612194984015663063088),(780,1035951070201561121),(783,1121529913650462901),(784,12618554848791562485782),(785,1139544311555645621),(786,428),(788,626472622208523650349258932396),(789,48384350666774),(790,9298276039463032750258),(798,73148535450834849361936523),(812,18943669410329915171187442776304508942),(814,128650578813027),(815,12322933991431280402446),(816,508960090113040416),(817,68727262290027),(818,4612208489316382900256),(819,1080990362527006776),(820,12281913441),(821,427444833521999235499864098696168592367630),(822,213856219643910),(823,113809588076679),(824,216055242899462),(825,1558304301049831450),(826,213308745809960),(827,222652312666118),(828,224851335921670),(829,224853617901608),(830,9187573055923462529205),(831,558509582155702355),(832,3514655),(833,3547451),(834,128658296430691),(836,1540279456911376439),(837,1540284404713701431),(838,13872496542763753201720),(839,3547421),(840,3383583),(841,40047780603579928103703636278579347470),(844,213310893555784),(845,68727597850684),(846,10552501410720838311962),(847,18136064199188913963900942),(848,220455571390504),(849,3187043),(850,164380478373928),(851,1139547611231617208),(853,162179173138438),(854,576493741612089370),(856,1139543211977072800),(857,792727004046802990),(858,335),(859,4722830383870988599310),(860,39050616168310814692289938948686045239),(861,3099395317540793450536),(862,75264598429080764441837767),(864,111834567592453645356679218),(866,1288061932712222749),(867,1040455772226838663),(868,129758144315491),(870,544988887132012576),(871,3547447),(872,12987084355170791514144),(873,3416379),(874,1612416773058781222),(875,1693419988130209847),(878,10551929453568162258970),(879,9335174030109829619916),(880,932353986195079307),(881,218258695880776),(882,222656742391880),(883,224306009833544),(885,9187568539678377894089),(887,32039412254177976394006534),(888,1139533865725181985),(889,1139547611231699154),(890,1585335794821431328),(892,3514703),(894,3514715),(896,3318099),(898,1589819052812550214),(899,70375254450207),(900,316947410253449497213042688022),(901,136351656067094),(902,3514711),(903,1089999768119722022),(904,563012083009732650),(905,623994324019996184319509495980),(906,62128917241887),(907,927837191353401366),(908,7708172342585058639871938595741722),(910,8486430115495793778730),(912,1022387491070066726),(913,4442347877523953975019148354519062),(914,4722848401019082522671),(915,1139547611231527100),(916,3285347),(917,1032515441575166157706720935962),(918,563003285842886688),(919,436896997308620826),(920,4722762847470307696671),(923,316950431165883833704062992415),(924,8966158071747717619862),(925,8523413693780991590574),(926,11585073225236054728730),(928,114852675792886373519155245),(932,4722884455657577725994),(933,1085496717980836020),(934,1094498968694907027),(935,68725987016736),(936,316941969755170267668999782414),(937,8043708259925788590112),(940,200666509836360),(941,37480832969660159670714408),(942,576487143736950822),(944,38689205305893832049819679),(946,1292581477406097430),(947,8375398326845986758703),(948,1058470170803470504),(949,132506722181320),(950,12987588762177347715151),(951,1540347076943732758),(952,8966176086146227085451),(954,1121523865665241272),(956,36272091640008665385730100),(957,1121528264047370440),(959,3449209),(960,3449191),(962,11585118278274758623261),(963,4722830383871055749134),(965,9335174031210683383981),(966,4722803382066446860314),(967,576493741612023834),(968,127007485706375),(969,75264598447103409489789108),(970,136905372328105),(971,4722884429816101527578),(972,9187573052624592257192),(973,1139547611231117459),(974,981871590654828571),(979,15033565217),(983,36574175493948582075613232),(984,1121530462667980984),(985,118211393167499),(988,123709487841437),(989,381),(990,708167595791243854139286085654),(991,113257281757272),(992,123155906789409),(993,9298280542513911357640),(999,117659959279639),(1000,1139543212379676845),(1004,576527279736946744),(1008,1139547611231617193),(1009,4722848401019082498074),(1011,4178636939805184104210838994542614),(1012,614091710584585824026916094023),(1013,1053962166820683855),(1022,963872581348958266),(1026,73148535495876896238436553),(1027,1040450275608486086),(1028,75264524642109965081100456),(1029,1117015865372917792),(1030,12766200861180406939674),(1041,131955220553809),(1042,76473745627638676774838414),(1045,111829881506892948957519927),(1046,15033679905),(1048,1094492920777097370),(1049,136354475982937),(1050,8966153565948462940307),(1051,8597218685024632193230),(1053,38689426612764127604891659),(1054,1612345298024603689),(1056,16309199026),(1060,136354474958935),(1061,4722776342873476685846),(1062,1094503917570711699),(1063,8966176092743297212554),(1065,8966135551550423122054),(1067,10551893420373096783894),(1068,100953275899579284265820174),(1069,1094495120471548102),(1070,95667176218673),(1071,12322934001327489499206),(1072,75264635376617605148655798),(1073,11142342353119804121105),(1074,9187514500331408662735),(1075,13893214406),(1076,15033663521),(1077,10551947470165694996502),(1078,6420237140058287759494),(1079,113812742217867),(1080,1094503917638443206),(1081,8634112154473641828406),(1082,4722911471756710117408),(1083,2892063),(1084,91277847448039477437923375),(1085,1058466323519627468),(1086,3088695),(1087,16174915760),(1088,616567590146571189319584022696),(1089,972895730905047175),(1090,36574286196931022469922886),(1091,8855148803293056737310),(1092,3481959),(1093,132506923385005),(1094,9663946783),(1095,74962367014719950362837190),(1096,118761685901447),(1097,9298280542513307254996),(1098,432),(1099,3547423),(1100,12322785372643577421855),(1101,11142297321521979711530),(1102,12987084341975443939360),(1103,10551803340134145040398),(1104,193520556769312),(1105,13892698183),(1106,10551947470165694996494),(1107,11142315338119512449038),(1108,1094477525801844870),(1109,9298276039463032791218),(1110,100949475365900790123339790),(1111,16643792927),(1112,11142090152090762821673),(1114,8322285658),(1115,139104396075240),(1116,1139547611231568050),(1117,1139543212648317130),(1118,8523382168583599734931),(1119,3514721),(1121,3449143),(1123,1508776250423509024),(1124,9298244509318174744733),(1125,1292566082363932698),(1126,1094495120471548054),(1127,127008023109834),(1128,16980385992),(1129,11438098318466759311382),(1130,3481903),(1131,1914056233065955342),(1132,16309305557),(1133,120407194820742),(1134,136904298930380),(1135,9187564045425672847533),(1136,3449175),(1139,2547999),(1140,66526963753040),(1141,3547439),(1143,16980336840),(1144,9150593984536427307062),(1145,3416445),(1147,87420973473870),(1149,1139547611231699122),(1150,1094504467595583658),(1151,4722848400468722704410),(1152,3416411),(1155,1139547611097555175),(1158,1139547611231748312),(1161,1058466323519627465),(1163,7637843854910089724038),(1164,14228742344),(1168,13208413754460270542886),(1169,8633787858466026315806),(1172,16174620839),(1177,94905289007702009469853725),(1178,120410080493651),(1179,3449203),(1181,118211594518678),(1184,118208171532426),(1185,123709622509772),(1186,133605831172309),(1187,1918659564040838266886),(1188,32340684347767820887670790),(1189,13208332681418425950255),(1190,9298275992726473170974),(1191,3416435),(1192,11142315338119445266446),(1193,13651153631026661179442),(1194,129207784136843),(1195,599234011486632664189098901639),(1196,129207784038539),(1197,968389382498336903),(1198,1139543212648317098),(1199,3481963),(1200,3416427),(1203,576523980329639962),(1204,132506990731465),(1205,1058466323049865370),(1207,1711436585461702716),(1210,13557612622),(1211,1302582),(1214,1302574),(1215,16643465271),(1216,8486470663288824971407),(1217,127007486189710),(1221,85770296074299),(1222,13288718414),(1223,1013428127551529110),(1225,1013428127551553686),(1226,129207314800838),(1227,1094495120404332698),(1228,13577366650333239574576),(1231,123709756743895),(1233,284752505349182113926925770781),(1234,968390482010407111),(1235,118211594494102),(1236,136905573990569),(1237,12765664862997775466522),(1239,118209782145162),(1240,120410617782426),(1242,15101288648),(1243,119860593516682),(1244,1288077324331507738),(1245,118211393175753),(1247,1044953869195321459),(1248,9335169526511208923336),(1251,132503030800430),(1252,576519582283087951),(1253,563003285842837578),(1254,1121520016703504534),(1255,1292583126337929242),(1256,138554640253160),(1258,13356005721448725102666),(1260,136905372786864),(1262,16174678121),(1265,1040455771018895529),(1268,1040449725517127830),(1269,1139539913509396685),(1270,1139539913509298381),(1271,113812742332561),(1272,1558308699096408138),(1273,12987052816778052313120),(1278,75264635254998422695338130),(1279,837765199746654355),(1280,56221766037669437796352171),(1281,11437373169657520209951),(1282,1013428674018640016),(1283,1058459725509836934),(1286,118761685926023),(1287,13893189767),(1288,62128917250127),(1289,108202661326189092844003375),(1291,8486475169637500305608),(1292,118211593576519),(1294,1121528812863414441),(1295,75264635363109005894017224),(1296,1139547611097522381),(1297,1035948325181448397),(1298,13208413754460270772294),(1300,1121523315976634537),(1302,1121523315976364201),(1303,1121529913046130869),(1304,8560329705974532849870),(1305,1040455772629491847),(1306,1121530463808970968),(1309,1558295503815794719),(1310,15101239456),(1319,100949475365906288218857546),(1321,136905372827879),(1323,1558298803491651610),(1324,86441553801710807428620317),(1325,133605831123122),(1328,1053969321029198031),(1329,1053962173465329862),(1330,1842020078430904330),(1332,9187573055923462799541),(1334,132506923409581),(1335,195164521971718),(1337,186368428949510),(1341,1135044011470176487),(1346,4464630029828476887066),(1351,1135039063265132746),(1352,76171292834334579537576138),(1353,9298240006267967471818),(1355,127008090284239),(1356,118761685925911),(1358,76473450479738995181469900),(1359,3911169165215450349574),(1362,1058466322848006215),(1365,75264524642109967228846280),(1370,16175169641),(1372,179771359182854),(1373,16980181149),(1374,1666456664415027250),(1376,132503232192657),(1377,14020088512500852465771),(1379,1085494518957662409),(1380,1666456664482406450),(1381,8929264583050610270409),(1383,1121523315976626377),(1385,132506990485703),(1386,76171477315286115515269330),(1387,1094504467595583690),(1388,1139544311555875029),(1389,1044962121573015718),(1390,1139544311555596466),(1391,1139544311555612853),(1392,222108463186019),(1393,1085496717980950733),(1394,1841989291568349190),(1395,9150593985088197378198),(1396,986406530055225478),(1397,118207567044679),(1398,198465338834984),(1400,8892371093253520957623),(1402,127008761258150),(1404,8966180598543021719758),(1405,1040450275608019079),(1406,9335137998014275797193),(1412,13577366650333038387277),(1413,1135039612953878729),(1414,118761684885527),(1415,891425031574052344718489354278),(1418,14698479773),(1419,1040450275608092807),(1420,972895730300870791),(1421,123709488201888),(1422,8560329705972183711912),(1423,136905572950073),(1424,132506923630797),(1425,12618090908207934595091),(1426,1085496717980852429),(1427,11585037196439035723823),(1428,136903762043084),(1429,1121523315976560841),(1431,1585329197751590944),(1432,1135044011537268952),(1433,9298280542513911357656),(1439,1139547610493149365),(1441,1612416766616059942),(1442,108208048433055081739894822),(1443,1121529912375042229),(1444,136901614297260),(1447,75264192600716640590979254),(1448,1094498968963309715),(1449,1085497268139040913),(1451,1121529911972421813),(1452,1139547609621012695),(1456,136904298455197),(1458,1044962122311327951),(1459,1035947225669820618),(1460,1058462474557808840),(1461,8670987639222433071242),(1462,9335174029561080512725),(1463,76473745650164371560169672),(1464,9298240006267967594703),(1465,13651153627726985224245),(1467,13892935819),(1469,129207784562827),(1470,127007486197961),(1472,1711436585998639164),(1473,123159933690012),(1474,10551929453568162258958),(1475,13892698187),(1476,1612398074985767010),(1478,14564286664),(1479,127006881923177),(1481,13893189647),(1482,7707632599821051413454918787891272),(1484,129206508961931),(1485,1094493471136735379),(1486,1121529913046376658),(1487,129206509478030),(1488,1135039612953886923),(1489,9187564043225576104141),(1490,129206509478086),(1492,9298280541963685626060),(1495,136905372410025),(1497,113812742193227),(1498,14161633480),(1500,886441239347285044121161228386),(1501,1040445326933483655),(1502,13355924648406880313355),(1503,1040455772629557383),(1504,1089990971155439762),(1506,1044962120431968425),(1507,9150666051479267909830),(1508,1139543212782157992),(1511,1121530463137489065),(1512,139104932765880),(1513,113812943519879),(1514,12618090910408166268950),(1515,5903674262249538740366),(1517,8966090515553747280019),(1518,9298280541962477576307),(1519,8966104026902922125513),(1521,9335137988668561154249),(1525,1139547609419415733),(1528,139104932864217),(1529,139104932864160),(1533,14905478146905801613352),(1537,1094503917571096746),(1538,14020102025498287628317),(1539,118211392684167),(1540,1842004685268148230),(1542,15101132957),(1543,13429788193594314203180),(1544,1058459725644292241),(1546,1094503917571219669),(1548,32039412254177976394047494),(1549,9187564045425740357849),(1550,1044962122311000233),(1551,138553096478876),(1553,128107668996300),(1554,73450914551754191149842636),(1556,139104395698349),(1559,9335092953221707718855),(1562,120410416398475),(1563,13651113095330338922551),(1564,1121523865061097589),(1566,98416425255046),(1567,8966135548799832473746),(1569,1094498968963571890),(1570,73450582456316567458594962),(1571,1094495120403939478),(1572,8523413684433464967302),(1573,123709554925713),(1574,986406526565662867),(1575,16643792928),(1577,1040450824424702118),(1578,1040455773166624934),(1579,1612398074918617126),(1580,73450766923757856256327884),(1581,69823804979453883109982342),(1582,1666447868322136114),(1586,129204025663563),(1588,11437499272096421175334),(1589,127008023109774),(1590,977399330801049742),(1591,128107534688406),(1594,127008760782983),(1595,1040450275608436886),(1596,8486511180284925698087),(1598,1121528813870399654),(1599,11585118260682304167978),(1600,1040450824827379878),(1602,1049465171377447046),(1603,1035947225669755014),(1604,136905372827849),(1605,129207784546474),(1606,927828394320977935),(1608,86441553675605619815735313),(1609,12617969311018801094687),(1610,76473450479738993033724076),(1613,13577731441903123890273),(1614,113260301246479),(1615,164378196393990),(1616,16242073755),(1617,3383424),(1620,1094503917571063974),(1622,1094503917638443174),(1623,119861130453138),(1624,9335169527061367193780),(1625,1139539913509134509),(1626,1139539913509036205),(1627,136905372278929),(1629,8707921662516351344815),(1633,1139547611231781052),(1636,127008760971369),(1637,7969961829223346978962),(1638,130304208887976),(1639,15101263905),(1640,13208386729564038815782),(1641,13577348635934797389872),(1642,1085466478122467473),(1644,8597223194671640666322),(1645,1139547610761617589),(1647,1139547609419653289),(1648,1139544862318485692),(1650,9187460452737296728210),(1651,13355929156955920621615),(1652,73450582442805770187129014),(1653,1094503917571219657),(1654,9187573052624927580329),(1657,8892398125847945208020),(1658,571983915489858026226276548746),(1659,1121524415823773900),(1660,972895730301067431),(1661,129207314800782),(1662,73450730057292955868840136),(1665,7600878300365559554063),(1666,224308023345251),(1668,9298276032309361516649),(1669,8707921672960638042284),(1671,9298240006267967209642),(1673,13355924648408021327914),(1676,9335169527061702738093),(1677,123709622509725),(1678,963879732268687506),(1679,1135041812513841332),(1680,9150404784419448447030),(1682,1094502817254269082),(1683,12618117945200271351830),(1685,8965694149300729634845),(1686,11437499272096421175318),(1692,1139547611231748280),(1698,963872585442344983),(1703,1094502817254269129),(1705,11437373169657520111647),(1710,1819518574713471015),(1714,12322888959833724805134),(1715,109412398870107956040917039),(1718,12765583798204147130397),(1720,11585118260681968443421),(1721,9298240006267967193133),(1722,1058470171944239243),(1723,222109000056931),(1724,1842038771873669164),(1726,13208337187768711438383),(1727,13893156879),(1728,127007485730951),(1729,13356375013869389955087),(1730,1914089222441812010),(1731,70126220951324129169359015),(1732,120410415939723),(1733,120410415964299),(1734,1751932692720738310),(1735,1121530463808970936),(1737,1085496716705767594),(1739,8966135553199758000274),(1741,106390084321065885076029457),(1742,1751930493697449994),(1744,15906537672),(1745,16175014064),(1746,1058466322848104531),(1747,11437526291494759424041),(1749,17833574498879822037737478),(1750,299598718729367594470465421318),(1752,136904298823840),(1753,136904298463389),(1754,3911169165217732329512),(1756,9335174031210683621558),(1757,8195009592078595304595239553302568),(1758,1823983689688825871),(1759,950361788171845811),(1760,8670987648569691291822),(1763,113813010768017),(1765,111829881547431942942285874),(1766,16175136817),(1769,9335147005214604058805),(1771,1044962121707233446),(1774,1010267275345448851108805279782),(1775,86441553765684210439553055),(1776,136904298438801),(1777,1135026959375073312),(1778,626472924366146531820909822121),(1780,1085496717980688557),(1782,18943669410329915909079727572120764447),(1783,76473745663672971553325268),(1785,9335110971468507898056),(1786,113259361722383),(1792,1121528813870317752),(1793,134702188298408),(1794,9335174031210683146397),(1796,1824007880823758854),(1797,100949475365906288218857486),(1798,98967926169768),(1800,108203104088588605979025455),(1802,10603995169),(1806,284753715345052498618726211606),(1810,9664471073),(1816,945838393240854617),(1817,1058470171944280203),(1819,118211593576471),(1824,1499182),(1825,126458200178759),(1826,133605830647955),(1831,16980385997),(1832,1094498968694874259),(1834,8670983143871089336523),(1838,1531950),(1839,1121523865061081225),(1842,1058466322848161951),(1844,75264524642109967430238414),(1845,9187564043226314096814),(1847,16644489273),(1851,1558295504352665631),(1860,70375254458400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2537134 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c06a884d188d 0x6c29389591886 0xfda1dcc0971022 0x18c62380e7074e) (w 0x204407287cb002a 0xcd433243a7812e 0x133c47788151042 0x123c43d8913032a)) (q (w 0x181446689810c12 0x53c06c80d30ff2 0x11c043800b0f6e 0x1104072801b074e) (w 0x21e1dc80971022 0x64c41687b90329 0x5403183f7012f 0x6c00581010f96))) (q (q (w 0x2f6c60640e581ce 0x53e1388d931286 0x540c1816b1029 0x1a04312416b891e) (w 0x4cc03183a782f6 0xee63fc80871026 0x181425b863f03c9 0x206a0f2c4450566)) (q (w 0x60c40f83f58bfe 0x11a430481e5139a 0x1f9415980df0c0a 0x123c40b83b901da) (w 0x12341fd83750912 0x1114072898107d6 0x252a1dcc01b0016 0x2ac25f87e51112)))) (q (q (q (w 0x1f92205c817002a 0x102c25386b903ca 0x111440b8813102a 0x39ba0f2c3eb0016) (w 0x60c40f866706a2 0x2dac28e81e5139a 0xee43e5809d0fbe 0xd84244848f010e)) (q (w 0x260424683fb06ea 0x6c005844501ca 0x1f943b387de83cb 0x7941a4834b0e9a) (w 0x1114072848d06c2 0x205c00d80150016 0x205c00a872081cb 0x1f9407281cb12b2))) (q (q (w 0x1d4a0f2ce5d102e 0xd2c3e587a50336 0x21c04a80910102 0x1c7c0b5881a8103) (w 0x5e43a88691083e 0x123c00a8815033e 0xfd2048c7a50f96 0x18240438155029e)) (q (w 0x123c04e80d90c0a 0x36c4e6881f0912 0xfec048834b01a6 0x123404e808f0736) (w 0x34c08f88350912 0x20400580e501b6 0x20640b801b00c6 0x1ebc40f877b1b41))))) (q (q (q (q (w 0x206c1f4897506c2 0x16641f588170306 0x25d2048c0810fbe 0x2461f5809106ea) (w 0x25d41a4836103c9 0x206c2e781330ff2 0x2043ef80871026 0xbac665409d8f4a)) (q (w 0x187424486450c0a 0x53e1af84391652 0xfdc3f28d9d0839 0x11440a780ab0bfa) (w 0x2746c989bb06be 0x16640488815033e 0x11c4ac85930a3a 0x21b400480350096))) (q (q (w 0x5403187a5013e 0xfac3e580810036 0x364c2d78692806b 0x118c1af8361102e) (w 0xdd406c86050912 0x2c06d80d3091a 0x2054416872c8097 0x207c3cd84ab1042)) (q (w 0xfec025881b110a 0x1474304848f06c2 0x39143028489091a 0x39406c80db01a6) (w 0x18c01a80830016 0x20404388130036 0x16b4180401b902e 0x12e2a78e10806b)))) (q (q (q (w 0x186c35388dd0f61 0x18c67d88128103 0x3f45c2886b0123 0x3054675835e813b) (w 0x27604e87f8813f 0x14a440982b11b2d 0xd7c1de83bb1032 0x2245e98791141e)) (q (w 0xd3c3ef83510f96 0xac44a2881281a7 0x20646c0852914b6 0xd3c3ef83510f96) (w 0x36e0d68a3c81b3 0x20543e588a30e5d 0x204c099808901b6 0x212a06dc7cb0ff2))) (q (q (w 0x36c072c19501de 0x34c06c8cfb1026 0x1f2c0448811002a 0x34e1a487f906a2) (w 0x204c3e5801501c9 0x85c3a4881681b3 0x113440c83a91b02 0x540a880d919f6)) (q (w 0x1fe41a880891022 0x34c40e834f0fbe 0x2e1c3a440d98692 0x20646c08217102e) (w 0x204400a80db12ae 0x1f7c3fc83510112 0xd24069881d069e 0x85c3a440d981b2)))))) (q (q (q (q (q (w 0x205c1d483bd1032 0x2f4c3c88a0f06be 0x1f7c069881d01b2 0x2241a4834f0ff2) (w 0x2e22069c00b002a 0x16642f140d98a9a 0xfa450783a90b02 0x23544af88a704ee)) (q (w 0x5440c8217097e 0x1f7c03483490ff2 0xd443e587a5069e 0x204c0cd823281b7) (w 0xd243fc8015078e 0xd443e587a500d2 0x283c1a787df01b6 0x2662069c00b01a6))) (q (q (w 0x176a06dc81b07d2 0x9dc3ae40e583fa 0xef45b5414f841a 0x1c00280d282a3) (w 0x8e011866e82ab 0x256c50784ad1769 0x5560aa88830212 0x20543d2840d1035)) (q (w 0x426084895a82d7 0x60e1e58b770b25 0xefc02d8b7700a5 0x7a027c083009e) (w 0x163a029c36100c6 0x36f46bb405b896a 0x79610b88a71136 0x1a8c6de86b70a45)))) (q (q (q (w 0x9e413d8675036e 0x79610b8d6703ca 0x4f609e807f0321 0x7f66248483187d) (w 0x2e32175cd870a89 0xff44038a6119d6 0x1912180c0a706fe 0x10e430e84890732)) (q (w 0x8ba1dcc35f0733 0x16bc44585e31976 0x8d21ddcd93077a 0x69c09e42358ada) (w 0xb4e1698484827b 0x2ca41af86bd0909 0x121429f8ce8877f 0x14fc06a848c8797))) (q (q (w 0x1d321fac6010c0a 0x18ec24283cb0a7e 0x1bf40d143cb87ea 0x1ed416187c88347) (w 0xfd60d687b88587 0x360a1fdc4cf1b61 0x102e25f83f712be 0x146a206c0151945)) (q (w 0x3241a0440f9b46 0x12f437e812d09de 0xea44638342883b 0x1c7c0d843438996) (w 0xd0c08f81790d22 0x114618282e28687 0x146a231c4990d11 0x3d415d4469898e))))) (q (q (q (q (w 0x11c41e742bb8856 0x1272235c6610822 0x8145e2446f95ca 0x11c609487b6840b) (w 0x1b8c14c84270bed 0x1d6c3aa87570cda 0x8fc0fa85cb0b56 0x1d741c9803d0026)) (q (w 0x11ec4758cd104c2 0x12ec4a784bf1112 0x8fe28f832707b2 0xd1a14cc3350d35) (w 0x134418043478c16 0x12760bb890c884f 0x69225ac4e70329 0x216428c44b78a3e))) (q (q (w 0x240405a44bb80d6 0x140e654881c897b 0xee2284c7271039 0x17c1cf43b99652) (w 0xd7c1ba89ee8a1f 0xc8e191881c8a2b 0x79228cc2170e6d 0x257c14e82930536)) (q (w 0x11ec25f851911d6 0xa4e621881c83cb 0xfe21dac4d10769 0x31e43d580fd00d2) (w 0x232c44f43f98fda 0x65e0348121032e 0x17bc23dc6071039 0x207228cc4210a3a)))) (q (q (q (w 0x22e440e456995f2 0x16ae5948de48adb 0x2faa2e7c5651bad 0x1ac45645db9652) (w 0x180607687ca80d7 0x206a303c8351039 0xd1e4108819068e 0x6fa1dac4e30769)) (q (w 0x171a31bc24d14d2 0x1f7a2e3c01500f6 0x54072463b8f2a 0x10a430585ec81cb) (w 0x4b415d463f802a 0x1126224881a8577 0x187a332c8fd1039 0x128c74446678a4e))) (q (q (w 0x110440e466f802a 0xaa6154881c8883 0x2072156c2ad1039 0x180c40e42af855e) (w 0x1816302881c8c07 0x2072293c5271039 0x17a429646899152 0x17ee2fd881c8a5b)) (q (w 0xae22fcc5f91039 0x17a422742b98bd2 0x186e30d881c889f 0x18ca31cc0150c71) (w 0x5431a4633802a 0x10e621c881c8c6b 0x207221ec43d1039 0x111c40e443f887e))))))) (q (q (q (q (q (q (w 0x1116222881c888f 0x193a2e9c0150ba5 0x5432a464f802a 0x175600a85d48cab) (w 0x6c2328c0150ca1 0x5411141b1802a 0x194e00a86528447 0x207230ec61d1039)) (q (w 0xacc40e42b5856a 0xfde00a83f68567 0x14aa349c9971039 0x17a4449452b8bd2) (w 0x1a5e00a8e888d2b 0x11d2351c9451039 0x5423b4475802a 0x1aa600a873088ef))) (q (q (w 0x207235ccad51039 0x21c440e46bd95b2 0x11e600a84788d7f 0x12922acc0150ab1) (w 0x5425f44a5802a 0x1b8e00a89c8897f 0x2072270c01509c1 0x296c40e46ed91b2)) (q (w 0x13be00a84ee8def 0x2cca279c01509e5 0xbb440e46fb8bd2 0x1c8656b881c85db) (w 0x2e52393c5e91595 0x216c40e472f802a 0x1d265cd881c8e63 0x20723a8cb471039)))) (q (q (q (w 0x2f7c40e4755911e 0x1bae2f486ea8eaf 0x20723aecc151039 0x165440e4763988a) (w 0x144600a85108b2b 0x2cc23b3ca911039 0x309440e477b8bd2 0x1e6e2f48ca08f2b)) (q (w 0x16a2289c0150a25 0x542f645a9802a 0x1eae455881c8bdb 0x20723d7c8fb1039) (w 0x542fe462d8c5a 0x1ed62f48d188bfb 0x20723e2ccc31039 0x5408e483595ba))) (q (q (w 0x211e2f48cb0823b 0x2072314c5e90c51 0x2d5c40e484d9a72 0x216e61f881c90b3) (w 0x2072356c0150d59 0x311c40e486b9a4a 0x188e311881c90db 0x1c62438cd4f1039)) (q (w 0x543924719802a 0x1a9e353881c8e4b 0x2072442cdd31039 0x28bc40e488f95be) (w 0x22a66cb881c9127 0x1cae00a872b1039 0x1cda455cdb91039 0x540da4737802a))))) (q (q (q (q (w 0x22b6601881c836b 0x1e1a459cced1039 0x542d34787802a 0x142e00a850a8b4f) (w 0x1e3a3c6c0150f19 0x54384478f802a 0x1c1e00a87068e13 0x1e5a158c2b11039)) (q (w 0x33f440e4797802a 0x1f6600a87d89173 0x1f9a460c0151809 0x17a438747e7802a) (w 0x2316728881c8e1f 0x912463cb511039 0x5442542458bd2 0x1c8e00a87229097))) (q (q (w 0xe02282c5e90a09 0x17a44ab43818bd2 0x2366722881c9197 0x1ada053c0a71039) (w 0x381440e46b7802a 0x239662c881c91c7 0x34aa0a3c015028d 0x2272476c81d002a)) (q (w 0x544b3489d802a 0x59e00a816691eb 0x207247ccdef1039 0x1bcc40e48819102) (w 0x23ee486881c8de7 0x347a09cc1391039 0x541f948fd8bd2 0x14de00a853687e7)))) (q (q (q (w 0x1772239c01508e5 0x32b440e45dd802a 0x12ce00a84b29207 0xc9a233c01508cd) (w 0x541674327802a 0x10be00a842e859f 0x1b42250c0150941 0x543b046d1802a)) (q (w 0x56e00a815a8ec3 0x1b0233ec67d1039 0x17a422f46c18bd2 0x7162f481c488bf) (w 0x2f021c7c015071d 0x1ce440e49058bd2 0x92e00a824a8e73 0x1d0231ec5e90c79))) (q (q (w 0x2e7440e4741802a 0x11362f4844c9213 0x20723b6c0150ed9 0x541ff478b8f16) (w 0x20c6418881c87ff 0x20123c9c7931039 0x187c40e48058bd2 0x23fe00a88fe8c3f)) (q (w 0x2072119c0150465 0x1dc440e47e18fc2 0x1d363a6881c8ee3 0x20723f4c7e91039) (w 0x5441d47998f32 0xc06180881c9077 0x2072427c84f1039 0x17a43e140818102)))))) (q (q (q (q (q (w 0x1f8e00a87e28f87 0x207204fc09f1039 0xefc40e4087810e 0x7f60fe881c877f) (w 0x20720a7c015029d 0x214c40e43998732 0x2336466881c90a7 0x2072430c8611039)) (q (w 0x6c40e43cb8796 0x102e00a840a8037 0xd0a098c1311039 0x5420e4343802a) (w 0x3462f480d0883b 0x8fa2f4c01510e9 0x210440e423f802a 0x109e213881c9083))) (q (q (w 0x207224ec49d1039 0x540f243b98772 0x79631b881c802b 0x57a31bc6671039) (w 0xc7440c415f90ba 0xc7640987cb0ff2 0x344a333c4211019 0x205c409880f0a3e)) (q (w 0xcd438c831a903b 0x147c6c2431b8252 0x125441f4335897e 0x17ac32847199072) (w 0xc1e0dd83068bd7 0x20fe3f2829d0389 0x205c40c8e110fc9 0x21d614e847490bb)))) (q (q (q (w 0x11e2485c29d11fd 0x1292486c6050c12 0x24465ea890f91c2 0x13ba48ac2910c09) (w 0x15ac177491b823e 0x125440f491d846a 0x247e28680610d2e 0x16ec492cc290f89)) (q (w 0x21c643885de924f 0x2054495c4950d2d 0x184497c81f125b 0x178c26884dd0512) (w 0x23bc43885bb1022 0x21c62dd89250b76 0xa0c3ef806d0f0d 0x454477406d84ee))) (q (q (w 0x24c461487b49263 0xcfc423487190e2 0x2ad431a4931837a 0x196c30484a50efe) (w 0x30a440f85bb0eff 0x64c5f9493992fe 0x2aec2b58b52927b 0x24e44348e250b76)) (q (w 0x24f649c893d102a 0x6e42f082831011 0x45608a8aba8bc3 0x1e1a404c879102d) (w 0x19bc40a493f80d2 0x207c49e84e7128b 0x35f440b4115822a 0x1534252878112af))))) (q (q (q (q (w 0x14e444484be92b3 0x2a741f5856e92b7 0x2ad442e496394da 0x258c3fc834b0fbe) (w 0x1e0429585bb05b2 0x1fe24b1c871094a 0x258e4b185bb1262 0x257432d8609107d)) (q (w 0x14dc3cb820d0656 0x16ec16c88130252 0x1edc4b1852b10e2 0x2b242f04129822a) (w 0x16ec32d87b50c12 0x11c623888128bc3 0xa742f0832b0e7a 0x1a0c094811505b2))) (q (q (w 0x21c42528937112a 0x1cf62dd8a528bc3 0x1cf449885e10ff1 0x2042094c5bb0252) (w 0xa241e18301123e 0x16ec40a85e31706 0x2494094811510e2 0x1bba2f0c1290b76)) (q (w 0x85402a829b00ca 0xc640be878700da 0x1e94404889b02c2 0x204c3db8471102e) (w 0x23ac34786831202 0x24f44388895016a 0x1f7c1448277022a 0x234202ac5350506)))) (q (q (q (w 0x1562f080550fa2 0x1543fc833f0efd 0x4a409c897f0b76 0x178409c881f0bc2) (w 0x1f1449c40558252 0x16ec02a832b0252 0x19620b822280ab 0x229a036c39b18a5)) (q (w 0x46c48840af815e 0x225208acd2d1026 0x204407881150d9e 0x20b426e87f912ee) (w 0xd34416411589ce 0x206208ac4e7022a 0x108437185f700ce 0x204c4db8941134e))) (q (q (w 0xd4c2528937101e 0xe7c1d184848253 0x15c22781618172 0xa74094800900fe) (w 0x1fe428a83510fca 0x20541af8e25069a 0x13a42738193105a 0x45608a84eb09ba)) (q (w 0x20441a880c31221 0x1e940d9848f1286 0x192c3db88b50342 0x21a4271850d032a) (w 0x35742f94115822a 0x152440b41298a42 0x15340af865f0a66 0x189407288eb0df2)))))))) (q (q (q (q (q (q (q (w 0x1f7c2e283e9112a 0x1bc2072c7a5082a 0x1d9409f415f89a2 0x236406a886c8367) (w 0x245206ac7630526 0xd844f7433f8c12 0x8761cb821c89d3 0x197a275c28713b1)) (q (w 0x24dc252453386c2 0x28d416b81be8a6b 0xa0e14282831c02 0x92a100c20105dd) (w 0xd1c40f42858852 0x2aac7348bdc868f 0x17864c588208b77 0xcd232fc7bb12dd))) (q (q (w 0x9f449f468f8b36 0x1bbe487833c84fb 0x1e8c3de8133139d 0x2c1e483490f52) (w 0x1a41fb46f18752 0xff444684210de2 0x35c3e5847f1106 0x2c4378e4101ce)) (q (w 0x1bc606b847f1106 0x43437880d701a5 0x8c4312410d8de2 0x4342418d1c8463) (w 0x17a440f410d81ae 0x17843fc45e9902a 0x1bc608680a48bc3 0x35c08688910215)))) (q (q (q (w 0x1f2a085c6f108fe 0x186c243410d915e 0x1bc61a8810a890f 0x442261c4c3195d) (w 0x120c20140238046 0x42c06b83eb11ee 0x8e37880d70046 0xcc206bc44f014d)) (q (w 0x494392866d065a 0x724485829d024e 0x3c4228410b8386 0x33453984348223) (w 0xda4259823108a6 0xfdc277803900ee 0xcb626c8080824f 0xa4419e84210ad9))) (q (q (w 0x3c431284750e1a 0x10d623e8c868663 0x2e8c227cb29152d 0x149c592809e88a3) (w 0x120e1e388ce88a7 0x140a336c0fd0461 0x12ac54b46f183b2 0x1cee293873a8e7b)) (q (w 0x1d5e47789130ead 0x242204dc09b180d 0x1d440df4763887a 0x17623b2c88b143a) (w 0x158c442895d1c1a 0x1eac67a45638a4e 0x233a3bfc1bd0552 0x1e441e847a39caa))))) (q (q (q (q (w 0xb4419287691916 0x7fc0c0847b10b6 0x31d400380050d7e 0x60628181df0a4e) (w 0x178a168c5270dd9 0x1d546458cf3029e 0xb44225884f06be 0x149c35f81c10302)) (q (w 0x7743ef8005000e 0x187448c414f8a06 0x53c2ca85650f32 0x77c35f81ff0a4e) (w 0x31ac053414f8a06 0x149c624850304e6 0x10fc4844181829e 0x77e20183d083bb))) (q (q (w 0x2442d82d10895 0x9cc4568c8b03be 0x3124281834b04de 0x6060c0814f0a4e) (w 0x140c29382f108f5 0x149c17886f684e7 0x112a192c1810a06 0x27c139832519f2)) (q (w 0x60428185271916 0xd643b342738012 0x223c37b8cf30aee 0x1c843b482a91126) (w 0x7fc293827300a2 0x9ce0c085030d7e 0x1f2c091817f1025 0x146c1a8819309ce)))) (q (q (q (w 0x11ec031862d0842 0x8bc15981df037a 0xd641a4800b16d6 0x7fc2938bc70aee) (w 0x6040ed814f0d7e 0x11ea0bfc2730a06 0x15943cc82f1176a 0x18b20efc1ff0a4e)) (q (w 0xbdc17885630efe 0x140c29381df02fe 0x5fe13981810d7e 0x77e37b82b30015) (w 0x195c27a8c4b122d 0x27c403826d06a2 0x19944568c8b07a2 0x76c13981df02fe))) (q (q (w 0x149c281814f0302 0x1dd42da86b8829f 0x19940eb82e91c06 0x149c645835f15ea) (w 0x195c5a786b882ff 0x22a4225817f10b6 0xdec1e8826d0012 0x19941af8377073a)) (q (w 0x149c645809f115a 0x5fe29386ed029e 0x1bb432b80a704d9 0xddc376835e8303) (w 0x53c2d985270302 0x15a41bb8b688303 0x60426f872103af 0x75c0a74181829e)))))) (q (q (q (q (q (w 0x75e29386ed0e42 0x27fa0edc2d11b42 0x380c58e88a90692 0x179413681f904c6) (w 0x2bd41ce837b0ece 0x6040a7852706b2 0x5fc0eb82470b12 0xbba0a7c1db05a2)) (q (w 0x6061af817f8aca 0x11d44888609163d 0x21dc37a41d78496 0x77e158847a83b7) (w 0x7fe2bc8685064d 0x12f4406842103bd 0xfac3e5871d0266 0x7fc2bc85290972))) (q (q (w 0x77e1a883af042e 0x251a131c5130f6d 0x29c408427383ea 0x178c40d85cd0942) (w 0xb3c2cc83eb0972 0x1f940e5857104ee 0x85c0ff881703be 0xebc13141df875e)) (q (w 0xaa6594864884c7 0x1f2a158c3c70d25 0x20420cdc7a50336 0xb3e1b0837f0d52) (w 0x18b2081c1031179 0x27ac04f42d18a4e 0x31da174c527119a 0x29a178c35f013e)))) (q (q (q (w 0xba42d98721077a 0xba629386bd05e2 0x123406bc44101ad 0xe1463a875d18d6) (w 0xbde293800715f6 0x2422288530d71 0x10e424443258a4e 0x20c2178c09f05e2)) (q (w 0x2c026805116f6 0xbc464582f7064a 0x224c0df404d8a4e 0x1e4a028c527145a) (w 0x312442d847d0c3e 0x8ac113822d00a2 0x322c17b8009078a 0xba4026852705e2))) (q (q (w 0x7840dc8a0080a3 0x11ec48182af04de 0x11143a688c50796 0xbdc02680510016) (w 0xba429382f11916 0x1466358810809b 0xa12113c1a717ad 0xdca116c2c10592)) (q (w 0x124c01c812d0026 0x24441fb84ef0462 0x153c31c42af8852 0xa44304860285d3) (w 0xb84473811285e3 0xc966378ada85c3 0xbdc01483850a05 0xbde5c787d88053))))) (q (q (q (q (w 0x22621bdc37f178d 0xfbc28843c58d6a 0x3f41fb43cb8c56 0x33ec02989948873) (w 0xfce1f988a680a7 0x2af221fc1010099 0x442250cc5b0842 0xcfc23a44bd8396)) (q (w 0xd2c0f3433f88f2 0x48e0b7812283cf 0x1f9a0ccc199085d 0x17f440a434b82de) (w 0x11e0238d88885f 0x1fe43db8217032d 0x17843d288190f96 0x22b46178377162a))) (q (q (w 0x2ddc6c583510692 0x1f7c265843d07fa 0x65e1e48401012a 0xf7e3fc83df0f6d) (w 0x140e0ca843d8f96 0x140c26e808713a1 0x10040318197190a 0xd441a4800507fa)) (q (w 0x10ba0cbc3c90d26 0x100404187a5083e 0x10be40d83c9102a 0x119c40c4503832e) (w 0x103432f86830f12 0x1edc2f08121112a 0x143426984d1116a 0xd443e583c90972)))) (q (q (q (w 0x65c40d83490ff2 0x20540ce8502832f 0x65e1a887cb032e 0x65a0cec3770dc1) (w 0xd440ca4197808e 0x18c049843c88cf 0x4843c7446788ce 0x119e2338d888a07)) (q (w 0x11341e489bb1629 0x5240cb83c90012 0x1f920a4c34908ce 0x36220cbc7f90f2e) (w 0xdb43d04095812a 0x1f4a233c7f30fda 0x1f6a1fcc7df07f2 0x1904478849501fa))) (q (q (w 0xd8464281430672 0x20c0cd41439022 0x26d219ccd890126 0xff20cec095033a) (w 0x20c1e48a05086a 0x24c002819d09a6 0x6761e484cb1b12 0x10be0ce8339085d)) (q (w 0x23ac0b3827710fd 0x12bc1944167912a 0x8d414681bd0492 0x10bc0b383c310fe) (w 0xdd421a835f07ca 0x233c29585d7186a 0x2543ef8149000a 0x3624024808300c6))))))) (q (q (q (q (q (q (w 0x132c21b83c90d26 0x107c2fe41678792 0x1f4a124c7a10fe6 0x1f3c42487230366) (w 0x30bc6428c8711f6 0x20440ce833900c6 0x36240498149000a 0x10840b38009089a)) (q (w 0x10be1e484cb08ba 0x92612480630871 0x10be1e4842f07f9 0x2ea400f88f10d2d) (w 0x9241fe8a2306c2 0xce46c4808300c6 0x10840b38811033a 0xf24265842f08ba))) (q (q (w 0x10e43f642498292 0xce46c480630492 0x5240b38811033a 0x23c452984668493) (w 0x1fb4206874f0e3e 0x7c1af87f707ca 0x9241fe836106ee 0xce46c4808300c6)) (q (w 0x59c0a48811033a 0xf24265845d0842 0x2b4c1c5401f885e 0x1f6c1fe859914f6) (w 0x125444384190e5e 0x1d3c2fe87890926 0x1f4c3cf87dd081a 0x20c002842f003e)))) (q (q (q (w 0x67419c8d890126 0x59c004844d1022 0x1c340a1401f8792 0xff41b0853d0e7e) (w 0x1f1c3e987d50396 0x1c1436840838fbe 0x321432087f511e2 0x20441fe805306c2)) (q (w 0x17e41f2887b0106 0x164c45685d70a3a 0x132c210801f0092 0x6740b38009089a) (w 0x2546c480930672 0x50e00283c90292 0x20c0a180530fd9 0x14742fc83e510f6))) (q (q (w 0x7c2eb8593115a 0x2044265844d0842 0x24c19c819d02ce 0x240028d890092) (w 0x11c04a81490792 0x11e14f82e4803f 0xeea024c9550321 0xfda041c5af0306)) (q (w 0x14c42ea40958796 0x50e20685710ebe 0x206c3e5806b0f49 0xecc5de406b902e) (w 0xc5c01f83188293 0x23ec3f0857282cf 0x67626488188307 0x216a124c2871035))))) (q (q (q (q (w 0x8fc19a43398a4e 0xeee29885f28767 0x622170c0ed05c1 0xf5c01e8425093e) (w 0x28ec6b688a10362 0x1a0437e88bf02f2 0xf2620385fc8313 0x1fe2074c0e90ced)) (q (w 0x142a1e5c8130266 0xa040cf43d781da 0xe6625383988503 0xa74634811705c9) (w 0xb5c1658604822f 0x83c10a894685af 0x101e2938b1c842b 0x10662198e371a59))) (q (q (w 0x17ca217c0e705c5 0x2002233cda71b6a 0x29a1f9c84507e6 0x1232050c0a10262) (w 0x642098c48b120a 0x207a24fc1930f36 0x12ac2a68e6f0fb2 0x21401287a70a92)) (q (w 0x123458b848f093e 0x961a88105070a 0x108431286fd1019 0x110408f818d180e) (w 0x940268385091a 0x1424594418d820a 0x21404c80a0893f 0x940c6819106a6)))) (q (q (q (w 0x9608280050326 0x1e9c013899f1631 0x2062013c505010a 0x146a050c7f91216) (w 0xfd40ac818d933e 0x1f920acc007000a 0x47c1a683510142 0x9c1a987df0322)) (q (w 0x3032050c193020a 0x1c0a0813106fa 0x6843db437d820a 0x1e9c1be81a18f4a) (w 0x64c08280270322 0x4c428783d086fb 0xdf40ac88690282 0xd3460380a116d6))) (q (q (w 0x14ac013819106a6 0x41400380050326 0x5040534025804a 0x6441a6815910d2) (w 0x940428193180e 0x3140534027820a 0x9c3d380251636 0x267c46640a18326)) (q (w 0x9401387a70142 0x3132012c097020a 0x64c0c640278202 0x9c012800a8143) (w 0x82c05c40c5812e 0x21d44bf82fb0c92 0x5640368b1482b3 0x45c0e081cb102e)))))) (q (q (q (q (q (w 0x15c03f88950d9e 0x1f7c3d3813d01ce 0x2e20acc19306a6 0x2c5429488e50746) (w 0x3543b884d709b6 0x1fc02b87e502b2 0x3143d387f906a2 0x25c0508193004a)) (q (w 0x1c92050c0a110d2 0x10ec49d40c58522 0xd7401289410016 0x117c1cf848482b3) (w 0x34b438582fb1652 0xd743f28193053a 0x1fe444a86cf014e 0x4f403f805701ce))) (q (q (w 0xd4405081590012 0x128c19f415990d2 0x6361cc8e6f103e 0x7040e5863d102d) (w 0x2254367818d022e 0x25043fc83530fbe 0xd443f280e70046 0x6360ac808d102a)) (q (w 0xdf609e82270015 0x940ac808d031a 0x941be415990d2 0x13c28a418d811a) (w 0xca027c18d1282 0xce05c80bd0406 0x15c053811505e6 0x940c9894100fe)))) (q (q (q (w 0x123c529876c817b 0x20620c6c48915ce 0x108437185f70d92 0x45c0e58817031a) (w 0x129438f86cf126e 0xf9414e840d112a 0x204c40789b7014e 0x1fe4019808b0fbe)) (q (w 0xd443f280250326 0x56402780bd027a 0x21a402f83590142 0x2f64d3835e8117) (w 0x22c053811509d9 0x56443480a1009e 0x682027c7a7102a 0x64c58d804f09ca))) (q (q (w 0xa64410408b809e 0x1fe43db881f02b3 0x64c0b48d1b031b 0x68666780a70956) (w 0x12a44a183e30065 0x371c28d80250326 0x2840c981a1011a 0x652012c08b009e)) (q (w 0x940cd802507ea 0x1f7a012c025105a 0x47c29b404f811e 0x153c64d88148117) (w 0x66e15c83288143 0x96012834d012d 0x14e41e8854d1641 0x16b4117851d0b26))))) (q (q (q (q (w 0x1f7c0e58055192a 0x14f41d48066812f 0x122c21083610682 0x189437e8105141a) (w 0x208a033c4a50f02 0x123c6f18511012e 0x77c3c0881900ce 0x203c40981cb094a)) (q (w 0x9429788150fca 0xd4c3ef834d06a2 0x6440a0811f180e 0x2c04281a7020a) (w 0x1234014866680cf 0x18941c286fd0262 0x5040338105102e 0x301c0d38191023e))) (q (q (w 0x1fe40058105010a 0x31bc6d04067869a 0x2062042c5e30bca 0x2dac407881303be) (w 0x181c29587f9136e 0x89c04680270fbe 0x2bac1e740978202 0x205440788230cc2)) (q (w 0x206c31286f9004a 0x89c0468063020b 0x313c1f941318202 0x2aec1f287c30b26) (w 0xa24192822f06be 0x4c4042827704d6 0x94222843b136e 0x18c01387df06a2)))) (q (q (q (w 0x25c0808227011a 0x9e1a6835300ce 0x17c56082cd02d9 0x335202fc0bd010a) (w 0x38c57389d90b7a 0x118402f408581c2 0x4ec0d3808501be 0x9c08281010912)) (q (w 0x18c1a9834d012e 0x19c0808227011a 0xce0b08032804f 0x17e05c820b1cbd) (w 0x39c01288751015 0x9c09e83511cde 0x117406b834d12ee 0x9c09e80090046))) (q (q (w 0x1fc00281a70066 0xca033c02700ae 0x1fc00281a708fe 0x19a019c13d00ae) (w 0x141a881a700be 0x9c019805700fe 0x122c636848c800b 0x6dc11e8654804f)) (q (w 0x2c242d286e50baa 0x106c47440338c26 0xc0c17f86330066 0x1f64479875f0efa) (w 0xce24a80b5081a 0x15e2778b0d028d 0x17e22181010911 0x2392033c0771811))))))))) (q (q (q (q (q (q (q (q (w 0x1fe59483bf06b6 0x16a2042c12d09dd 0xc9a04bc0110026 0x22c2020c03f0082) (w 0x159447740b983e6 0x204a06bc8fb017b 0x3861e580df91ea 0x284c17282910a31)) (q (w 0x43440a40e38396 0x19e4682821c8203 0x21dc45041058846 0x244434b8838821b) (w 0x4c638487fe825b 0x204c0778e1d0ff1 0x206c12489d88277 0x50635581d0827b))) (q (q (w 0x58614e84290ffd 0x1e344d58c1902f1 0x5b631286fd0d02 0x31a20d0c8e10c41) (w 0x7462a6863910fa 0x12020a9c0fd02a5 0x1a5c157878d14ca 0x8763728d5c8407)) (q (w 0x206c3d2853301c9 0x97c0e086250df2 0x225447587df07d2 0x89e1ac838681cb) (w 0x1492124c0fd0fc9 0x377c407429994de 0x15ac60642b99026 0x17f41f6817c85e7)))) (q (q (q (w 0xd3c2e387de8607 0x1a041818178864b 0x24041e588150c4a 0x123c25d4341816a) (w 0xd6e106878e86a7 0xd0640984fd0681 0x1f7c1a780ed0fc9 0x212c1c2c5c706fb)) (q (w 0xe663fc8133070f 0x2404386848f0a01 0x204405a86250a36 0xd041cc8193004a) (w 0x65427388c8873f 0x5bc1cf814f0732 0x20421a0c8130682 0xe6607380fd009a))) (q (q (w 0x203a1cfc06318d5 0x2e1c4d543bf8682 0x24040318c6b1022 0xf3e09980b50466) (w 0xefe1df83e38ff2 0x1b0a1f6c7a3152d 0x298a152c2a51b7a 0xefc18043f390ce)) (q (w 0x2044077884a8603 0xc063fc8301077f 0x2d9424781c103a1 0x204a0e8ca9718aa) (w 0x2a1440f43018602 0x204c01288110796 0x53c0f444238602 0x944078423105a))))) (q (q (q (q (w 0x5bc1a083010326 0x31ac101881083d3 0xd3c3ef806300de 0x4cc1f5852f0466) (w 0x80e54b88108267 0x203a180c48f092a 0x1fe41e58813070e 0x18c07e80508683)) (q (w 0xe1e3f282331096 0x108e40983e30681 0x10a4312870d0451 0x108c40980251022) (w 0x3b43f84423903e 0xdee1bd8a968877 0x1c7c40a84a30711 0x377c40c8691029e))) (q (q (w 0x14bc16c8e411bda 0x10ea1c4c7f91026 0x212c37e83990ce6 0x203c1c487e50c4a) (w 0x1fe41e588130846 0xe260f4881b103e 0x149c40c839f0cb1 0x390416c852f06f6)) (q (w 0x1fe44098423077e 0xe241c3838903d2 0x20b21bdc8130ff2 0xdec211816f029e) (w 0x104424a8222870f 0x94408840d0e3e 0x208429181a48713 0x1c433c84e70e6a)))) (q (q (q (w 0x20341d7823b00ee 0xe2440a814f1032 0x1c3437e89610576 0x225431280b5112e) (w 0x5bc0ca852f101e 0x206c1e588130846 0x94408881f03d2 0xb3c6bf41a586f6)) (q (w 0xcf421582a483d3 0x23fc3f181730582 0x14bc16c8e410cd6 0x1a0c47580251022) (w 0x1264312870d112a 0x118a11dc0251022 0xe9c031840306c2 0x1c3411d87e501fa))) (q (q (w 0x6941c388190c4a 0x204c1e587f9103e 0x108c1bd80251022 0x225c37c8352834b) (w 0x8ee44a86250a22 0x1c7c604889d0901 0x25420684ef00ee 0x255443542bb87ee)) (q (w 0xa4c17a8c3d1206 0xa4e293804d0052 0x204217ac16f0201 0x130c35c43539256) (w 0xdee29384cd151e 0x158457a82690bc9 0x149c3514387936a 0x149c1c383548713)))))) (q (q (q (q (q (w 0xe7e5be89b4870f 0x134445a85e11701 0xefe28684b909a6 0x69417a840d0f12) (w 0x3bc2854411903e 0x69414988111c82 0x2a149c411101e 0x1c5c3f48e330d8e)) (q (w 0x1ae421084470462 0xe1c1cc881109a2 0xa4c3f280d50712 0x69417a84110a4e) (w 0xf1c1cf429382de 0x69417a8293070f 0x28c0b7882d0527 0xa4e149816f034a))) (q (q (w 0x74a15dc0fd0575 0x120445041d38d56 0x8ee209823a85eb 0x2c5447781590f6d) (w 0x1fe43688811158e 0x1b9c24d88a082b3 0x6921ccc89d13e6 0x103438f852d02b2)) (q (w 0x206a0acc293103e 0x203c40a8159165e 0x5bc416840d0e3e 0x7c081800a82b3) (w 0x40e2968353177e 0x2e120e8ce6f03a1 0x744408849503d2 0xa4c2968895112e)))) (q (q (q (w 0x205440f87f902b2 0x6940ac81030fca 0x20b440a8293103e 0x2bc4477410382de) (w 0x26bc4f441598882 0x1a5a0e8c01f0882 0x104654b839f891e 0x39c247810d10ad)) (q (w 0x135c26d89a711ca 0x1f7a086c441162a 0x4fa211c34f0fc6 0x1474301443b81f2) (w 0x1d042d086090afe 0x1a7c3db44438426 0x40c0ac810d0bc2 0x1fe410b8815034a))) (q (q (w 0x327440782931032 0x207c1a98e4102de 0x1104408410d902a 0x43441185e90686) (w 0x203c40a81a50206 0x436720816f193a 0x4bc095836b03a5 0x20acc2ab051e)) (q (w 0x1f8c47f823d0582 0x9840f6815902e2 0x1a0438688eb04ba 0x204424a8625112a) (w 0x203c64e810d004a 0x207c081852f02de 0x390410b82d9102a 0x614988190ff2))))) (q (q (q (q (w 0x132c0a287c10da1 0x189419388bf0752 0x204422388c70a3a 0x400f81d101a6) (w 0x6940818e41042e 0x206440f87f902de 0x13ba000c8150526 0x19e2033c3f700ce)) (q (w 0x19e03380f901e6 0x14740a4810d8732 0x1f9440c87f901aa 0x1c7c40780b512c2) (w 0x3f404a4149881a 0x1f940a48811092a 0x5bc0008e15101e 0x20540d282930206))) (q (q (w 0x10441a94095903e 0x2c03187908293 0x7c21084470366 0x20540a4881e82b3) (w 0x14741934171812a 0xea462482170367 0x79c1fe8d810fbe 0x57c0d241d19032)) (q (w 0x193a0afc16f02e2 0x20842cd80330c62 0xcfc0e8881b02be 0x1e243868c930842) (w 0x40c2068625059e 0x25414988190ff2 0x205424a816f033e 0x9440880fd103e)))) (q (q (q (w 0x600087e502e2 0x4fc1a583f51919 0xce312868102de 0x1eda04acb0b1369) (w 0x20842cd87f91182 0x57e0f483f68207 0x10343c484d30205 0x206426880951036)) (q (w 0x60008293034a 0x15fa07ac0f502d9 0x26da0b6c2130b42 0x99c2688ad30806) (w 0x8ac2d685d902ae 0x5c60768d2c82af 0x17620d2c3bd1325 0x14ac122895d04ca))) (q (q (w 0x13441e541d18002 0x25740ab88ba83a7 0x55e000852b048a 0x13bc0db80eb01d1) (w 0xcd402183130472 0x12943c0883d0afa 0x28ec45a40e9858a 0x3a4120875b07b2)) (q (w 0x258431286fd058a 0x12943c0883d016a 0x31c14b847283d3 0x7a40e984ef0d5a) (w 0x55c3428819107a 0x205c3fc8c4f102a 0x12943c085c51042 0x13743db41578002))))))) (q (q (q (q (q (q (w 0x7b61e5812103d3 0x126c3ac422b8ff2 0x1a5c1ed8395181e 0x3674696423d8bfa) (w 0x126c34c834f0fca 0x17f434b83db072a 0x339c3ef84a51186 0x25842be80430ff2)) (q (w 0x10e40b8335016a 0x10a122c34f032d 0x372021c8190d0a 0x10c11e87f903da) (w 0x225434185c5103e 0x1a140ab80b512c2 0x20840e888190002 0x13443f5880e8087))) (q (q (w 0xc4c0bc80630802 0x205c2be83350752 0x2d44b086250d02 0x207206ec8190d0a) (w 0x28ec1d4857b0802 0x5e403188b50972 0x1a043fc80dd0456 0x2d44b086250dfa)) (q (w 0x20840e888190002 0x65a06ec043102a 0x205406e81d30846 0x1fe40e888190086) (w 0x8cc40940439042 0x376201899500c6 0x1e0440f844906c2 0x37020abc80f094a)))) (q (q (q (w 0x23e1e58cfb011e 0x33ec1d48a3b1025 0x23c0bc80630802 0x1fe42e9841f0f4a) (w 0xe84270408f8a9e 0xf1c10688130796 0x1fe42c6858f0752 0x23a0e8c6250dfa)) (q (w 0x203c0ab81d10b32 0x1fe42958815165e 0x1c7c40b881f1036 0x1bf4340840d0ebe) (w 0x23e00080430c4a 0x5a43d281ad07bd 0x203c721841507de 0x20843fc836101ba))) (q (q (w 0x23c021881b0002 0x5e412b837c81bb 0x55e312868109de 0x55a0b4c4d30f6d) (w 0x174c06e892103a6 0x207c40d854f19a6 0x1e04206875f102e 0x23c0008043094a)) (q (w 0xeac1db40dd9042 0xe34212803d07b2 0x22d446881471476 0x143431286fd1042) (w 0x74c2778179001e 0x1fe42bc808f01ba 0x23e31286811042 0x16fa06ecb2f101d))))) (q (q (q (q (w 0x1f7c0e282750c12 0x1fe41068217061e 0x7fa0abc32b1032 0x1f7a0e9c0631766) (w 0x74c10b8157048a 0x103438f87f901ba 0x14e40e0844906c2 0x1e0440b881b0a9e)) (q (w 0x8ac0bc8063094a 0x1a0441086851032 0x19cc40741578c4a 0x8ac31286fd03a7) (w 0xd8420188131032 0x1a04115817900c6 0x55c40a84d10c4a 0x1e0404786850892))) (q (q (w 0x207c4108043094a 0xc4434d40438002 0x24dc30585f3011f 0x2ac3f24157894a) (w 0x744407839900ce 0x4bc0ab84c10b32 0x10c40f87f90a56 0x2ae000840d0e3e)) (q (w 0x17b42108e311141 0x39c206871f0c16 0x1c4150867882af 0x83440784e10732) (w 0x13042cc858f03a2 0x13bc0bc800f02ae 0x10c3fc852b0156 0x1a04206871f103e)))) (q (q (q (w 0xf2a055c0010c4a 0x10343c4881f077e 0x1d4c4c78c0c82af 0x1edc4dc881107ea) (w 0x1fe40b7881309e6 0x1a0c37e840d0f12 0x1a0427780e7112a 0x55c1df81d18c4a)) (q (w 0x207c02180ab102a 0x1f7a055c40d0f12 0xfd43d2834f1922 0xc6c31f87b71022) (w 0x55e40c87f91026 0x5e40b78c9d1c81 0x1bf432581571772 0x18c40a88950d06))) (q (q (w 0x20fc334808f02f2 0x1a1440b84a50f02 0x1e2430580ab038a 0x1fe440f8043081a) (w 0x23e00086250d02 0xd1c346859b01d1 0x1a1440c808f1036 0x2d43be89610156)) (q (w 0x440b87f9081a 0x207c021860b0c96 0x22841ca85a68087 0xdd44e0408f8362) (w 0x2ae29486bd07c2 0xf0a04dc09b0fbd 0x2a074c5ad15fa 0x231c00f84410212)))))) (q (q (q (q (q (w 0x55e0d284008213 0x6962e085750801 0x1cb402bc48f00ad 0x181430486528363) (w 0x1b4c47983190522 0x18c67d41ed8882 0xac408f81ec847b 0x189437e830283db)) (q (w 0x2042122c80f0466 0xea40be425781de 0x15c40842658802 0x204c40f892b0d2e) (w 0x95a02bc8150796 0x15c1a080e702ae 0x1fe4425823300c6 0xf2c0e940579026))) (q (q (w 0x189437e88131032 0x189403186fd04ca 0x204c1e580570466 0x19c3f240578ff2) (w 0x1fe409783990cd2 0x1f92033c40d0e3e 0x1f7c038834f021a 0x1a0403385c702f2)) (q (w 0x1fe420686250e3e 0x203c40a8067903e 0x203c0168b2e80e3 0x21c67d402d9036) (w 0x15c0218071021b 0x74e090816880e3 0xe1427742578ff2 0x922132c80f04ae)))) (q (q (q (w 0x22e2133c5c71c82 0x204213ac441134e 0x13bc073827504ce 0x4021880f04ae) (w 0x10c086807100ae 0x42406a407180ae 0x1f9446380d284cf 0x203c133835281a7)) (q (w 0x10c02b881f00ce 0x19e03880010a52 0x1fe406a81d30649 0x3bc093428f901e) (w 0x205c407828f1022 0x108411441278972 0xa5e0e98814851f 0x204414b86dd01a5))) (q (q (w 0x2054093801f04ce 0x14a4312868100ce 0x10c3fc805700e2 0x15e27e80438002) (w 0x19e0be8c650ca9 0x5cc07d81051ac9 0x1be433984b30762 0x12943c086250dfa)) (q (w 0x1c601288110856 0xea40388b67101d 0x146c247814702fa 0x9431286fd0326) (w 0x2044214822880e3 0x18943868813103e 0xf2c0388043004a 0x10c4098057102e))))) (q (q (q (q (w 0x65402b84d30002 0x1f7a021c16f0086 0x9a4146405783ce 0x1c612689d91252) (w 0x23ec038806d0ed5 0x8d40f2406d8abe 0x1de03b843a81a7 0x17942d7856b0771)) (q (w 0x1bea07dc2870bc6 0x6fa082c7c3095a 0x19f430d8927179e 0x5be1f28a52824f) (w 0x257464a82430bb1 0x10dc2538a1682e7 0x79e2568bdc83cb 0x189437c846b07ed))) (q (q (w 0x186c5ac81848453 0x2b3c47742438882 0x10845ac82d284cf 0x14742f985f70c12) (w 0x10dc23282d284d3 0xa1c67b8694850f 0x5060f78140850f 0x1fe22084cf00fd)) (q (w 0xb920ecc1d9037d 0xa74696812b0282 0xa5e6bf83f68283 0x11ea150c1c105ed) (w 0x502155c023187a 0x2df43e142b1825e 0x229c40c42c5878e 0xc0e247851a85ef)))) (q (q (q (w 0xb1c4b582150115 0x7240e18421085a 0x24dc0a985f70be6 0xa7425284751186) (w 0x1b3c0a9408b81fa 0xf1c5be8b14842b 0x19dc39a81288633 0xc5c0958c09041e)) (q (w 0xa743cb8b2702ce 0x225434184a5126e 0x2b8c1af41298392 0xcfa18dc5270712) (w 0x9e40c743258842 0x6c4408418f84f6 0x10c21a3c7610687 0xd2e2fb85f308aa))) (q (q (w 0x1e242fe84170e5d 0x24ac1a7c59b081a 0xd2a1a9c6970926 0x1bfc1ee83370312) (w 0xc16486d90ee6 0x8e410d85f31b3a 0x1e5c14e85370a3e 0x1a0436e84a5126e)) (q (w 0x13bc07c80f30c4a 0xfdc00989208007 0x12943c080f9039e 0x73e0e58c568313) (w 0x31c16082a502f1 0x23fc3f184ef0d02 0x1084029421b8c4a 0x2ae41b8405392d6)))))))) (q (q (q (q (q (q (q (w 0xa9607e80f901e6 0xb2614f82951291 0x230c1fb82e500ea 0x1d4153436b894a) (w 0x52a01cc0390396 0x1e1c01f82370cee 0x3cc07c81750d6e 0x44c01c813e8297)) (q (w 0x204201cc8970d9e 0x44e073824904ea 0x200c3ff80590ff5 0x1f4338868680b3) (w 0x2a7c415407d801e 0xe04250424981fe 0x39c124881113d2 0x1bda124c29d0a5e))) (q (q (w 0x1f41b3803d0366 0xfac16e895100c6 0x85c054889511d6 0x252a03ec29b0522) (w 0x2c435b41b3847e 0x2b82058c21710f2 0x8fe47a882b1c12 0x240a683cd0899)) (q (w 0x1cd46bc8418829b 0xccc21088110a42 0x1a6c4a982850be6 0x1b3c14e852f0c16) (w 0xa162528937112a 0x12f20d9c1b319cd 0x38c118429b8d9e 0x20ec07b829901fe)))) (q (q (q (w 0x15e40e583691426 0x12943c088950d9e 0x16644b488ee81c7 0x35428e852919ce) (w 0x230214cc0b512c2 0x36fc37942a78b36 0xeec31a43678f5e 0xdd614e860b18d2)) (q (w 0x16208ec54f0239 0x253461b405981e2 0xdf63e487d51246 0x27421c0c3a51b61) (w 0xcfa1c2c9b50ad6 0x94c0f0438d8ede 0x88611087de83c3 0xa32117c253045d))) (q (q (w 0x94c1aa428d84a6 0x9be13787de86ab 0x245a138c2710fbd 0x16443ef439584a6) (w 0x78e12981e28743 0x2c72176c25305d9 0x30443ef43ab84a6 0xede1298b6a8763)) (q (w 0x316a1ddc2531891 0x94c68543d984a6 0xf7e45987de87b7 0x1f7a1f0c2530e2d) (w 0x94c6e043ef9976 0x106612988ca87fb 0x39aa0b9c25302e5 0x7543ef442384a6))))) (q (q (q (q (w 0xcbe19787de83ab 0x1f7a212ccb50fbd 0x30743ef442b8b72 0x7f612981fc886f) (w 0xbaa0a8c25302a1 0xa0c3ef42eb84a6 0x10ee51987de8507 0xfe2224c2530e75)) (q (w 0x13ac3ef43f984a6 0x39612980e488bb 0x1f7a09ec13d0fbd 0x94c20342818502) (w 0x9261298248880f 0x1f7a129cbbb0fbd 0x9440840fb81f6 0x2fc0108c8488bf))) (q (q (w 0x24e0498b988043 0xc5a0ebc42903ad 0xbfc233820f0666 0x10cc3678683126e) (w 0x10ce14e8895094a 0x57647f815d0e49 0x31619980c50885 0x1022057c0b3015d)) (q (w 0x2ce40087ff0852 0x149a199c0c50aad 0xf42221c51d1056 0x89e1db83bb044e) (w 0x80e24784970405 0x1f2a150c3610541 0x11964be83d18086 0x119e29c854d116d)))) (q (q (q (w 0x1ada235c6d11021 0x47c18a819100c6 0x25f414d8894862b 0x251422f83d1102e) (w 0xbc416f429b903e 0x1df43468c6905e3 0x147444a86cf081a 0x1e042a781cb0a72)) (q (w 0x11fe7378473894a 0x120616c88171036 0x147440b81cb08cd 0x1e043fc848102e6) (w 0x19a233c465094a 0x1e24409847106b6 0x19e31286fd081a 0x1ee41adc0c31021))) (q (q (w 0x7b413a44a18352 0x178403380c31022 0xdd417180e70942 0x10343be80b505b2) (w 0x129449b88950d9e 0x39bc41088170ff2 0xa6c16c88170396 0x7b6233846507a2)) (q (w 0x207a13ac4810ff1 0x177440941ed83da 0x1fe40b8810d0537 0x205401688950d9e) (w 0x176c2d581be86eb 0x131a233c42513da 0x119c29586a70036 0x225c3e5809d1022)))))) (q (q (q (q (q (w 0x20da233c1ed112a 0x1166324864508b2 0xdd417d84670059 0x1f2c27e88150f96) (w 0x33ec138859686eb 0x2db41af86eb078e 0x9c629589ed1652 0xdd2121c243014d)) (q (w 0x2743e5437592fa 0x119e16c8354813b 0x2ca45b7448186ea 0x27c440944a78dd6) (w 0xedc1d486250dfa 0x129c40880930953 0x7b429583fd13da 0x123c4f7816a895b))) (q (q (w 0x14e41b0854d11f6 0x1c7c40b81cb1296 0x14742528781081a 0xb6424084ad0646) (w 0x206a240c1ed06ea 0x103438f881501ba 0x205c071880e895f 0x12ce40880e38ff2)) (q (w 0x327a240c481095d 0x3c11c821f018e 0x31a416f82e30076 0x12e60e587871136) (w 0x14ac1fe8b7b0951 0x12a6240845f06ea 0x213424782fb0661 0x256a198c45f11f6)))) (q (q (q (w 0x256419844c18396 0xb6425483230a3a 0x12a6240837503da 0x32740738049076d) (w 0x382c17283a900c6 0x203c14e81cb149e 0x1fe440b88151036 0x189437c88950d9e)) (q (w 0x64c1ba80498a56 0x1326254848108be 0x1324266c0e308bd 0xdd61ba84810952) (w 0x225444b897d0139 0x7b413888110903 0x1f2c17d817084e3 0xa74255897d08b2))) (q (q (w 0xb640618d2c8953 0x1b740e983ca8993 0x74e3fc8895112e 0x390c26484fb1169) (w 0x192c3fc84a91022 0x225436783750a1a 0x129449b86250e1a 0x12ea138c27103da)) (q (w 0x446d54415882a 0x12ee5c281530dba 0xdd4138897d0969 0x225444b82c284e3) (w 0xb5c3c581be8587 0x51c0be84210752 0x1bf440982c30f3a 0x1f8427384d10c4a))))) (q (q (q (q (w 0x25f472788dd0d4e 0x51e1ba81ed04e2 0x12ac22c417d88ce 0xb9417d827186b6) (w 0xb6440b81cb18d2 0x24dc44a86cf0587 0x12b43fc829d094a 0x7b40a3837502fa)) (q (w 0x23ec2a6895682fb 0xc8c727851d11ba 0x51c252878102fa 0x51e0f682d906ea) (w 0x14ec125854d1871 0x122c24483610842 0x225436782e501ce 0x2420bec4a50f02))) (q (q (w 0x3b4048c3f71096 0x206c06e82d78f96 0x1fe4206871f102a 0x1fe21bac97d06b7) (w 0x46417242d785ae 0x4666f181cb18d2 0x51c1fe829d102e 0x225436787f90a56)) (q (w 0x11661ba8815005a 0x117c40985a311e9 0x217c1d48a8e895b 0x189437c88151036) (w 0x12b45b8880f06d2 0x51c30c87f908be 0x25f41b4c4590a56 0x272c1d483b68993)))) (q (q (q (w 0xff404988130852 0x208402480938a56 0x117c0c98147102a 0x1261b484c908b2) (w 0x12ac1fa84150f49 0x20446f0806a86d3 0x1edc16b880f06d2 0xa7402487cb1ae2)) (q (w 0x151c37c86810ff2 0x1a0c0a388211036 0x652035c1ed112a 0x10560c983f59b66) (w 0x7b4024897d00d6 0x13260c983fa88b3 0x204c3c28b610f6d 0x9c41fe882109af))) (q (q (w 0x72c63482e505f6 0x1fe414e806b102e 0x124295814705b2 0x24dc44a86830d9e) (w 0x1260f68459094a 0x1b3c40b81cb022d 0x116402487f9112a 0x204c1e583428093)) (q (w 0x1f2c40a810d013a 0x432035c895112e 0x95c277409d8092 0x12416c809d0226) (w 0x1fe204ec7cb06b6 0x1f2c04e81138536 0x252a08bc97d013b 0x147440b8087154a))))))) (q (q (q (q (w 0x1e04024808787fa 0x9c608b8257894a 0x172429d4343895e 0x105c4f7872f06c2) (w 0x366c2fe87a50836 0x20846f188130396 0x1e2438f88171036 0xb42528781081a)) (q (w 0x18bc08b88150686 0x27402481ed028e 0x73e28e81ce822f 0x204425580d50e62) (w 0x1e0416c881701c6 0x25f413881ed094a 0x9c6024809d022e 0x1784033c0671041))) (q (q (w 0x45c3fc827116c2 0x2760f68147013a 0x9c64be8117905a 0x117c02480e304ae) (w 0xc5212bc271013a 0xa4439586050046 0xc5407882e4862b 0x72c05a84f90c12)) (q (w 0x117a18ac8950d9e 0xffc111434381e2 0xc4452b83a90236 0x1c7c17282e3061e) (w 0x225436788eb081a 0x12943c086250dfa 0x204c18a83430396 0x205c40a881b1042)))) (q (q (w 0x51c3fc845f0326 0x45c138809d0092 0x12413880e304ae 0x19a08bc09d08be) (w 0x12943c087f9010e 0x10545b085e112fa 0x7b40248117013a 0x25f41fa4067828e)) (q (w 0x64c024808781c6 0x7b408b809d08be 0xf2c0d8404980ce 0xff408c40679026) (w 0xa7416b897d02e6 0x1243fc8817102a 0x27629588950d9e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(1,20605366676720917797968311814289874970),(2,1008924524702572689),(10,37783101309035419481268255),(12,1121528813870022824),(13,71032878373021100350234738),(14,1139547611097399503),(15,14698537099),(16,576949579437717825921834164366),(17,14161666199),(18,1761313),(19,968387732626915470),(20,1058472920454586482),(21,119310837670039),(22,131955220553760),(24,1121523315909451977),(25,557138005042121663762443526166),(26,9335137998015014060238),(27,4612122900030191558685),(28,8782565639842110285384908540207126),(32,58830448975883),(33,16644522015),(34,8892393606853006991505),(35,11437499269896189689875),(36,1080993118621745207),(37,886401642377635721902182293551),(38,1058472920454709362),(39,113809185431598),(40,127007485706326),(41,581898014790398278840720031775),(42,139104395567159),(43,132505043869742),(44,6937153602761000625204830342168631),(45,9298240006267967348906),(46,8892109854235006476430),(47,986407080079646867),(48,123155772473377),(50,1585329197751664717),(51,65894390106687241806151711),(53,4766920916564516465480706856247328),(54,9335174030110902845554),(56,1121528813869916304),(59,10551893424771143294983),(62,2576034192180425337551266979949396744441413655),(63,9187519003931036016754),(64,9335174015265684258930),(65,1085496716705767610),(66,409845160357314579),(67,338960288191142235637392896553450106970145),(69,39050514736427039979787215294714732575),(71,7708187196958503680857185689698336),(72,8670901992204095709206),(73,39050737842954140832133982949879767087),(74,9298244509318174744795),(75,517972787932028935),(77,118211392626734),(78,581901339963830262787178160160),(79,1058472920589369458),(80,111229440473698957228081255),(81,123709756260385),(82,117659959279767),(83,119861197521010),(85,5132063720829772909830683879923826),(87,91277847348960285098778641),(88,747748126294438480562763456529),(89,846818694760716676160597475383),(90,416),(92,1360118426701742121),(94,1139547610560651483),(96,9187514500331140137160),(97,12214525975),(98,940943842255763620476385353773),(104,1040455223410401395),(105,1121528813870317682),(106,8338914727845095194738),(107,9335174024612539990130),(108,1612416773058781282),(109,111230030490288337657135151),(110,1585380326116171808),(111,119854485659674),(112,981886981066383391),(113,581901339299652860957161873455),(114,1080943080708104206),(116,76473708761182573487120594),(122,156547503022194906266844678020992598204422),(123,11437373171306787553299),(125,616566986015689249135226929198),(128,16644833438),(129,14020660505390407884907),(130,9298280541963484323955),(131,1139547611097399374),(132,8338914727846504489074),(133,34760565182894980355907613),(134,129207314800754),(135,12987070831177098764368),(136,1396182410777255974),(137,981886977039400991),(138,16979484705),(142,4464621029226292109350),(145,981886983817388059),(147,9335174030110903165042),(148,2332729662324020583085567151235103),(150,67707889196797712646012950),(152,4422025842050874692518251537367062),(153,4685749180932399450771056817864735),(156,1139547611097473138),(157,65893319875755051472650271),(158,1121523310539964462),(159,1288047087694561294),(160,421969244703354975981790823339307602886662),(161,34156139364758386114945066),(164,1040445321497026592),(165,262474420308425731350280232983),(166,8670956120620299018355),(167,1058472921126355058),(168,71032730763038616022237231),(169,93695994163116321102151711),(170,136903090692231),(171,8670983142771040370830),(172,38385900748465908241769819784737972246),(173,1585320400987488288),(174,3947868971642803986461),(175,69823103431138356519755798),(176,65893319875754501448589363),(177,707150363380269192),(178,9335174025161289031864),(179,1414163272303001611),(180,15101288476),(181,12987588814957059964960),(182,13356005718149585920045),(183,136905372786893),(184,11437499272096421175327),(185,9335137998015013797935),(187,1139547610560651489),(188,1288047087694594062),(189,1288046537603203086),(190,5050854846392788943917650935169062),(191,9187518998982025461928),(192,75264155639666801374576808),(193,626472924366146531821647741042),(194,75264635318065312367788238),(196,36574175471404191230189575),(198,1135043458022735987),(199,279792282563706816537764642822),(202,10604478497),(203,837769593967050778),(204,436899195593678877),(205,465521978768795551508016021619),(206,128655343083563),(207,123155906691105),(208,15533140412437671641110),(209,235851351736394),(210,76171477306278366437564558),(217,4036922185888840249218562394648995687376961574),(218,111234457600773039487164461),(219,222104838832168),(226,1053968764427460658),(227,13208413748962376736809),(231,13208891183299771686959),(232,557138910998341929592068235290),(233,8301872550532436197407),(234,1121523315976249390),(235,75259875432023017860251670),(236,1040430481513177223),(237,1292601819042349088),(238,1121520566324584562),(239,8485984209099603533871),(240,819747502366441519),(241,1035929631335964719),(242,75264118759691102709203144),(243,9298280541962410467443),(244,16980336668),(246,1117021915640709175),(248,891425031574052344718489616454),(254,38386042735230309766233806054984925231),(255,1035891143395065898),(256,76473745654669071705899190),(257,127007485337689),(258,127006882013353),(260,225331384312115152915699851293),(261,15637487750),(266,130870463116266168224366623),(269,282282669899700414925699801114),(270,35364179619045444489150503),(272,129204227498030),(275,319903810948424822068940415737287215726639),(276,34155733464320174276730894),(277,139100703416347),(278,517963990765641781),(279,837764100167647279),(280,47834259308566),(281,409860003831472142),(282,136905372663977),(285,7932536844291819167761),(286,129207314800655),(287,7504776311600451459777818459037702),(289,9335174024062515658866),(290,62263258788363705981853722),(292,276887973036918224417305723566735580994081216612417546),(293,63779392602162),(294,136905372786861),(297,1040445326933155886),(305,702620371849437243),(306,8302021234749872537631),(307,9335174024613009776855),(308,7505118026275152148489828236681266),(309,100067437764751),(310,9003029041347177382002),(311,11476983854),(313,31736221446968253834412038),(314,74962256289192566413778991),(318,4169428061659701960721),(319,4132304886632550826000),(320,8264938577274283081761),(321,9187564043225642967086),(322,571966081546338682240187719735),(323,5111783784083626957172986143670387),(326,797231703320035375),(327,1540347079158325279),(329,1117021915707818015),(331,932353976664580118),(332,344405803063988875593930018472252611715119),(333,981817158051037215),(336,8522940745992001486887),(337,17531416866987303042629638),(338,23576710133417695275835402),(339,14020088508102268641309),(340,1121523864994152632),(341,8338860649461973041266),(342,102816485367922),(343,2332729673507765141262236626706454),(344,51509917566327511716527200114661572614),(345,100617327632498),(346,102816350888050),(348,86446239810636085341716511),(349,29319661214940392795144223),(353,503669415678715103152884581839577828180015),(354,623997044324491785664011559027),(356,284758549830683712087677796358),(359,8523328116583991533599),(360,76171477279255116050219122),(361,75264635322574959376261330),(362,139100906021032),(363,8670902062031539986464),(368,2066283061724913590298),(371,94909975052706117683920943),(372,13872496541113814548536),(373,8560329705972183736367),(374,75264524660127114650861615),(375,1121523865061081256),(376,93700089475438910080737318),(377,1121528814004609181),(378,15054128484547981574176),(379,11142887295272188502030),(384,1040445321497026649),(385,15100805209),(387,9335174029561080242357),(396,1058472920723611805),(397,8892389116448727433330),(398,94909310897861870236352559),(401,9335174026812032729202),(402,36574212297353739012333590),(403,58830449360938),(406,9335174018015134417010),(407,1085494517279367214),(408,9335174025155248054305),(409,517290349550174368700421426915617247027247),(410,517973337956999210),(412,71032915243979706371031154),(414,1540279456911474710),(415,63473070155292609173970966),(416,981897980946939935),(418,76473745654661373983580336),(419,37782510941167465194053658),(421,916177787546131378791088799762),(423,2535598340524442599375464454225952),(425,37783138229571555762561056),(426,102266796490799),(427,34457559077345613054541842),(429,72544220155500975687655456),(433,297137346941367964621597106216),(435,76473745587089785239273586),(436,55501070209729031645754972435726467103),(437,19109822793423367188100046196108943382),(438,1585329197751205905),(441,30830486416546749686562822),(442,72544220155500968775368736),(445,41875712499088807383029145113600344178),(446,61481906586361469475084013708197158942),(448,75264524660123815982522528),(450,9298280541963685732571),(451,1058472921126363343),(452,1058472920723660914),(454,846787561083497463969036558358),(455,1657386792527667271),(458,7637843846113057095727),(460,15054128497742792220704),(463,14563418144),(464,8670987641972487200814),(466,9187564045424532250829),(467,17044175241230),(469,8560329705972183662639),(472,1058459725644046382),(473,307043890308155370335036063782),(474,1139539364089176271),(475,8670987639222432776239),(476,9187446934790850691186),(477,8523413684433464639535),(479,14020538926344424071283),(481,1117025214578606280),(482,360331405596942367),(484,53331616178208),(485,119859249930267),(487,69823103552755339480006687),(488,16644522142),(489,9335174029561348718773),(490,123159866687688),(491,355814610286411807),(492,69823804979453883109654575),(493,8707921672960638025775),(494,921139219441970303187357696050),(495,9187537021624724111406),(496,927828387811295254),(497,69823103872524109310328863),(499,14363025563),(500,131951059410991),(502,1058472921126330575),(503,8707921662516351344686),(505,128657491878086),(506,1121520013012090913),(507,17594266599438),(508,39881505382408465625774246879419555872),(509,136904298946720),(510,8670987648569691291695),(511,59489078611643519304379446552884011050),(515,71032952232041246001872943),(516,1540284404713799735),(517,62565896143685233074757654),(518,413),(519,132506252083360),(520,1040449725314900000),(522,136904298446881),(524,581898014790542424270735040559),(526,409868250168680467),(529,9187564043226314096687),(530,1139539913509019694),(531,1139537714418999410),(533,1058470171138678830),(535,1396198901371297830),(537,20771641892938202008934586470543843375),(538,1035947225468428422),(539,1044962122310950958),(540,391843406298734606),(541,1040455772629164078),(542,837756402578751502),(543,8671010164365583343730),(544,120410953375858),(545,916146661986501892092209881143),(546,118211661160562),(547,120410684416114),(548,71032915266509249379713071),(550,8080637785666051260531),(551,1121523315238363340),(552,1121528813870309583),(553,8892389116448593272946),(558,1121528813869735982),(559,704545),(561,1540297598853234743),(562,16644522030),(563,102265185034287),(564,123708950970510),(565,1585384724699553824),(567,29319734988390493440786438),(568,119857236893723),(569,36574175471406391864254511),(570,30790016974870),(571,66526292402226),(572,66528238829624),(573,124258908258418),(575,614073270074962111201827807279),(576,71032029692123342906441760),(577,1058472920723677391),(579,76473745650164371560136818),(590,9335174024612942643314),(591,9335174016915689930866),(592,1013409982388084759),(594,420),(595,5132066196407472397690141375299699),(596,503669415678715103153217033091257284878382),(598,981871587903365153),(599,131956429406240),(600,846816880043695580120248672326),(601,581901339594890877713292648495),(602,139103321702433),(603,896306371617738378730550288463),(604,51513710409124042249651836107134205999),(605,421997657215505529257503794614824891318303),(606,11437526317885521584175),(607,424),(608,468430992672481327),(609,117661905805458),(611,14564319374),(612,136904298946593),(614,581901339299652860955014324257),(619,777501608605506528610403967026),(628,113810124972103),(631,17594266632214),(632,7969961829223347151006),(633,940939013525403965817992208413),(638,15032655903),(639,10551974491763392094230),(641,270248416054075421),(643,10552465399517012033567),(644,1139547608681250930),(651,563012083009781840),(659,129208120270962),(661,15436898419),(662,15705333875),(666,371),(667,517946396431958042),(672,108202698242195238399959087),(684,931039717331005828323848421448),(685,129207784661197),(694,1139547609016713330),(695,9335174030111171772494),(696,26391433527334),(697,8855486620552029077654),(714,9187577556224219463794),(724,517972787932479526),(725,626472924366146531271154008233),(731,1058458625931321514),(733,623997044324473768516387455091),(739,355810211233259546),(743,1121523315372531878),(744,9187564045425673248975),(746,1657386792527921200),(748,139104396075184),(749,9335174015815440072885),(750,409860005374984223),(752,138550948626493),(757,114852565067381536404766771),(758,63779392733266),(762,299615645461810701747874029590),(765,134705409581170),(766,6510215200),(767,544999334170386520),(768,10603651095),(770,134154512908402),(778,4612194984015663063088),(781,139104933027954),(782,136905641074802),(783,1121525514999603314),(785,1139534963089514610),(786,428),(788,626472622134709627167352127603),(793,1693419988130267224),(795,1121525515335147634),(796,1693419987324829752),(797,136905372278830),(808,1711436585663037500),(810,208915598770236),(814,128650578813027),(815,68727060914236),(816,508960090113040416),(817,68727262290027),(822,391858252256043039),(823,8120967200),(825,1558304301049831450),(826,213308745809960),(827,222652312666118),(828,224851335921670),(829,224853617901608),(830,9187564043223428407410),(831,558509582155702355),(832,3514655),(833,3547451),(834,128658296430691),(836,842271545871089778),(837,1540284404713701431),(838,13872496542763753201720),(839,4612203994514123972650),(843,6510280736),(845,68727597850684),(846,10552501410720838311962),(848,220455571390504),(849,124259512524914),(850,164380478373928),(851,1139547609419415666),(856,1139543211977072800),(857,792727004046802990),(859,463901001343385614),(860,76171477279255118197964914),(861,3099395317540793450536),(864,111834272426527470155358258),(866,1288061932712222749),(870,544988887132012576),(871,3547447),(874,1612416773058781222),(875,1693419988130209847),(878,10551929453568162258970),(879,9335174030109829619916),(881,58829979664463),(885,9187460451637516640371),(887,48384350765078),(888,8671010155020405497970),(889,1139547610090717298),(891,124259109585010),(892,3514703),(893,9298280541963484332147),(894,3514715),(896,3318099),(899,6510272543),(902,3514711),(903,1053968764359983142),(904,563012083009732650),(905,623994324019996184319509495980),(906,62128917241887),(908,9150593986729276547159),(910,8486430115495793778730),(913,542278793642921171429886263318),(914,481918149437308975),(915,8523377665534265466995),(916,3285347),(918,563003285842886688),(920,986407080079966322),(923,37781108826483329887191071),(924,8523382168580378509426),(926,1121523315909517519),(928,14020088509751536082989),(932,972895729294139506),(933,1085496717980836020),(936,1121515066753458290),(937,8043708259925788590112),(939,9335110967620418527346),(944,3579078225698459222047),(945,1121520566727778418),(946,75264524660118867374694514),(948,1058470170803470504),(949,132506722181320),(951,1540347076943732758),(956,36272091640008665385730100),(957,1135044010866049139),(960,3449191),(963,463901001410535438),(968,127007485706375),(970,71032915275520298536501362),(971,517946946456313882),(972,9187537018878160076914),(974,981871590654828571),(979,15033565217),(983,1139547610090455154),(984,1121530462667980984),(985,118211393167499),(991,113257281757272),(992,123155906789409),(994,1139547610761625714),(999,117659959279639),(1004,66527433523256),(1008,1139547609419292786),(1009,481918149437284378),(1013,1053962166820683855),(1022,963872581348958266),(1026,69823768099480934096117875),(1041,131955220553809),(1042,76473745627638676774838414),(1046,15033679905),(1049,136354475982937),(1050,1139534962686836850),(1053,3800385095994014294027),(1054,1612345298024603689),(1055,8634112154473709068347),(1056,14295646322),(1059,9335169523759611019379),(1068,1121511768487010418),(1070,108207494967663784778072111),(1071,12322934001327489499206),(1072,75264635300050911911919730),(1073,11142342353119804121105),(1074,9187514500331408662735),(1076,15033663521),(1081,8634112154473641828406),(1084,91277847448039477437923375),(1085,1058466323519627468),(1088,616562451916671906465533198450),(1092,3481959),(1094,9663946783),(1097,1121520564311597170),(1098,432),(1099,3547423),(1101,11142297321521979711530),(1102,1585320400450592800),(1103,10551803340134145040398),(1105,13892698183),(1106,10551947470165694996494),(1108,8338910223695174844530),(1109,9335174026812368273522),(1114,8322285658),(1115,139104396075240),(1119,3514721),(1121,3449143),(1123,1017933924591100018),(1127,127008023109834),(1128,16980385992),(1129,11438098318466759311382),(1130,3481903),(1131,1914056233065955342),(1133,120407194820742),(1134,136904298930380),(1135,9187564045425672847533),(1137,9335174026808475754610),(1140,66526963753040),(1141,3547439),(1142,563012631691485213),(1143,16980336840),(1144,9150593984536427307062),(1145,3416445),(1146,63228026216474),(1148,76473745587107379573063794),(1149,1139547610493419634),(1150,1135041810433212531),(1152,3416411),(1153,1058473471284396146),(1155,1139547611097555175),(1157,4243233054552609906714),(1158,7748434218219788238904),(1165,85214298890262),(1166,1121528812863561910),(1168,13208413754460270542886),(1169,8633787858466026315806),(1171,1139547611097047154),(1172,16174620839),(1173,66526963752992),(1174,123153423196192),(1175,136354474942496),(1177,94905289007702009469853725),(1178,120410080493651),(1179,3449203),(1187,1918659564040838266886),(1188,32340684347767820887670790),(1189,13208332681418425950255),(1190,9298275992726473170974),(1191,3416435),(1192,11142315338119445266446),(1198,1139543212648317098),(1199,3481963),(1200,3416427),(1214,1302574),(1217,127007486189710),(1222,13288718414),(1223,1013428127551529110),(1226,129207314800838),(1233,284752505349182113926925770781),(1234,968390482010407111),(1236,136905573990569),(1240,120410617782426),(1242,15101288648),(1247,1044953869195321459),(1251,132503030800430),(1254,1121520016703504534),(1256,138554640253160),(1258,13356005721448725102666),(1260,136905372786864),(1262,16174678121),(1265,1040455771018895529),(1268,1040449725517127830),(1270,1139539913509298381),(1271,113812742332561),(1273,12987052816778052313120),(1278,75264635254998422695338130),(1281,11437373169657520209951),(1283,1058459725509836934),(1288,62128917250127),(1292,118211593576519),(1294,1121528812863414441),(1295,75264635363109005894017224),(1296,1139547611097522381),(1297,1035948325181448397),(1298,13208413754460270772294),(1300,1121523315976634537),(1302,1121523315976364201),(1304,8560329705974532849870),(1306,1121530463808970968),(1321,136905372827879),(1324,86441553801710807428620317),(1351,1135039063265132746),(1353,9298240006267967471818),(1355,127008090284239),(1356,118761685925911),(1373,16980181149),(1376,132503232192657),(1377,14020088512500852465771),(1393,1085496717980950733),(1396,986406530055225478),(1398,198465338834984),(1402,127008761258150),(1406,9335137998014275797193),(1413,1135039612953878729),(1415,891425031574052344718489354278),(1418,14698479773),(1419,1040450275608092807),(1425,12618090908207934595091),(1427,11585037196439035723823),(1428,136903762043084),(1429,1121523315976560841),(1431,1585329197751590944),(1439,1139547610493149365),(1441,1612416766616059942),(1442,108208048433055081739894822),(1444,136901614297260),(1456,136904298455197),(1464,9298240006267967594703),(1465,13651153627726985224245),(1469,129207784562827),(1470,127007486197961),(1474,10551929453568162258958),(1475,13892698187),(1481,13893189647),(1487,129206509478030),(1488,1135039612953886923),(1490,129206509478086),(1492,9298280541963685626060),(1495,136905372410025),(1500,886441239347285044121161228386),(1508,1139543212782157992),(1512,139104932765880),(1518,9298280541962477576307),(1521,9335137988668561154249),(1525,1139547609419415733),(1528,139104932864217),(1529,139104932864160),(1533,14905478146905801613352),(1542,15101132957),(1549,9187564045425740357849),(1551,138553096478876),(1553,128107668996300),(1582,1666447868322136114),(1588,11437499272096421175334),(1589,127008023109774),(1591,128107534688406),(1594,127008760782983),(1598,1121528813870399654),(1599,11585118260682304167978),(1600,1040450824827379878),(1603,1035947225669755014),(1604,136905372827849),(1605,129207784546474),(1606,927828394320977935),(1613,13577731441903123890273),(1614,113260301246479),(1615,164378196393990),(1623,119861130453138),(1625,1139539913509134509),(1627,136905372278929),(1636,127008760971369),(1638,130304208887976),(1641,13577348635934797389872),(1644,8597223194671640666322),(1645,1139547610761617589),(1647,1139547609419653289),(1648,1139544862318485692),(1650,9187460452737296728210),(1651,13355929156955920621615),(1661,129207314800782),(1665,7600878300365559554063),(1668,9298276032309361516649),(1671,9298240006267967209642),(1680,9150404784419448447030),(1683,12618117945200271351830),(1686,11437499272096421175318),(1698,963872585442344983),(1705,11437373169657520111647),(1718,12765583798204147130397),(1720,11585118260681968443421),(1721,9298240006267967193133),(1722,1058470171944239243),(1724,1842038771873669164),(1727,13893156879),(1734,1751932692720738310),(1735,1121530463808970936),(1737,1085496716705767594),(1742,1751930493697449994),(1745,16175014064),(1746,1058466322848104531),(1747,11437526291494759424041),(1750,299598718729367594470465421318),(1752,136904298823840),(1753,136904298463389),(1757,8195009592078595304595239553302568),(1758,1823983689688825871),(1763,113813010768017),(1765,111829881547431942942285874),(1766,16175136817),(1774,1010267275345448851108805279782),(1776,136904298438801),(1777,1135026959375073312),(1780,1085496717980688557),(1785,9335110971468507898056),(1786,113259361722383),(1796,1824007880823758854),(1798,98967926169768),(1800,108203104088588605979025455),(1824,1499182),(1825,126458200178759),(1831,16980385997),(1838,1531950),(1842,1058466322848161951),(1847,16644489273),(1851,1558295504352665631)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2537134 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45e1f589ed0add 0x1e041fe81cf1329 0x15bc4104119894a 0x7b402483eb0106) (w 0x1ae04e806b0237 0xee20a3c5850801 0x13020d8cb29123a 0x19042ca854d0a3a)) (q (w 0x123c248808f0c12 0x205c40a81191bc6 0x1e2438f85c50af2 0x25f41f5856f081a) (w 0x6c4408806b0236 0x7b4024809d0106 0xfbc2f1406b85b2 0x1e9a047c5af077a))) (q (q (w 0x12b43fc409d80ae 0x2084049845e8233 0x14ac08b83fd0232 0x7b4024806b013a) (w 0x13a43454093902a 0x117c312870d0f4e 0x46c26088428237 0x14742c285df0a9a)) (q (w 0x17420081bf0c3e 0x1e9c4348cb7011a 0x64c04e809306aa 0x7b402482d900d6) (w 0x6bc17982ee80bb 0x23746d8897d00ae 0x7b416c808f0c76 0x189202bc04900ba)))) (q (q (q (w 0x1ae3ff84290346 0x23e0c980250701 0x17843fc84710f2d 0x45c1fe82d716c2) (w 0x17404780570a56 0x27f2047c1ed0092 0xe2c30e8841000e 0x2d8460f840309ea)) (q (w 0x15bc1aa8e65030e 0x20c0d888dd1b62 0xfac02e8057011e 0x15e0f6804905b2) (w 0x3834195862719c1 0x8342ec8317138e 0x7941af405d92ba 0x1f2a047cb2917ba))) (q (q (w 0x24e40a880f0576 0x1a0c02e808f1022 0xa742958ae3112a 0x12402b81ed0ff2) (w 0xf2c122405d905a 0x1fe440a87cb1026 0x17408c805700ba 0x3ec3d2405d92fa)) (q (w 0x1f2c04988110476 0x15c3fc8815101e 0x7b4024805d12fa 0xbd202ec97d105a) (w 0x227407b80ff0cf2 0x2ca45718de2811f 0x23c408817d091e 0x20ec1728c6905f6))))) (q (q (q (q (w 0x2054407829d0396 0x103438f87f9102e 0x7b402b88950d9e 0x174024852b02e6) (w 0x2054721868a8093 0x117c01286250e1a 0x26c2024c0570092 0x1cc42468b290316)) (q (w 0x110428e894b06c2 0xd54252878101aa 0x143d2408f85b2 0x17f447684130f6e) (w 0x90c410808f1026 0x2054071880f1022 0xd5402b87f9102e 0xb6402e81ed0092))) (q (q (w 0x15c02e8049099a 0x1b3c3fc84a90093 0x15c2528937112a 0x25f43e5405d83da) (w 0x204402481d3013b 0xb0c024405d80ba 0x129449b88950d9e 0x1fe414e81ed00ae)) (q (w 0x23c053405d80ba 0x1f2c1328340811f 0x29e4be804900ae 0x29c259808f102d) (w 0x17602b81ed00ba 0x23e409847111e9 0x162053c3fb1b66 0x15c05386250e1a)))) (q (q (q (w 0x1740c983fb08be 0x117c04381ed0092 0x15c024805d0326 0xa4c3e5404983da) (w 0x204202bc97d0092 0x524411405988ee 0x12440a805d8bfa 0x3440244087903e)) (q (w 0x207c14e8059010e 0xefc40240a78ff2 0x63440f88d106b2 0x1242068789010e) (w 0xa7440f8059014e 0x182c21940878ff2 0x34614e8476814f 0x21c22f87f9103e))) (q (q (w 0xcac2388196810f 0x2bf46708abb11de 0x17dc2f984210c12 0x24dc3fc81730a3a) (w 0x182c36b40e3894a 0xa7416c80e31042 0x11ac3fc840d0efa 0x21c02b840d0e3e)) (q (w 0x204a07dc815103e 0x38c4108285077e 0xa74024857905b2 0x1643fc840d0f12) (w 0xa7440f808700ae 0x38e07d80598ff2 0xb9204cc0990831 0x36ea07dc0ff0392)))))) (q (q (q (q (q (w 0x3ec33b881f1b4e 0xcac18b8167041e 0x17cc216860919c2 0x1b3c34189370bee) (w 0x14bc2bc8895094a 0x5cc28e829d08be 0x21c07187f900ae 0x125405340878092)) (q (w 0x117c2bc88151042 0x14bc3fc8087103e 0x16407180570092 0x13421f81fc80b3) (w 0x2042014c5270052 0x1f2c02b8029125a 0xb6402480590526 0x13440a74057903e))) (q (q (w 0x1640248057010f 0x6ec15b82d0814f 0x1ae42b084470756 0x25f429383890636) (w 0xdea071c2930f96 0xe2407186b9088e 0xa402b80e3829e 0xa4c3e580a712fa)) (q (w 0x15e02c82d90092 0x225423c86cf05e1 0x7042a68902814f 0x39bc29380a70fb2) (w 0x117c40f8815092a 0x16416c804900ae 0x1640248087014f 0x21c07180a6810f)))) (q (q (q (w 0xb6402c8057004a 0x268c0f440578092 0x12413380599022 0xb82043c0570ff2) (w 0xa7404380a78796 0x4ec40840878ff2 0x203c4f6844f10f6 0xbec5f5848f0cc2)) (q (w 0x75421281bf010e 0x162043c04900ae 0x12402b853504d2 0xa7405387f9053a) (w 0x198440740598ff2 0x1914053c48f10f6 0x14d42f9860909b2 0x14743fc829d00ae))) (q (q (w 0x21c02c82fb0536 0xd543fc87cb1036 0x2f4177405985b2 0x2f64f6844e810f) (w 0x38e5948cdf06bd 0x15c48380591029 0x9a413340598092 0x1c7c1fe80dc8233)) (q (w 0x208a08dc81b081a 0x26a4043815b10f6 0x14742f98609014e 0x46440884d90236) (w 0x1034252871f126e 0xb643fc881b053a 0x21e02b804912fa 0x29e2b38a311451))))) (q (q (q (q (w 0x922043c08700b1 0x23d40eb8135026e 0x2cbc40780bd1022 0x1034252871f126e) (w 0x1fe440d8813053a 0x15c024857905b2 0x150c0fd8164817b 0x25f208cc5670a8a)) (q (w 0x1660438059017a 0x1084304839f05a5 0x110c2fb85f31022 0x204c14e84a5126e) (w 0x147402b80490ff2 0x2ca439380e2817b 0x21c05e805881c7 0x12402b8907102a))) (q (q (w 0x21e4be882c80b3 0x204a02cc11500b1 0x2f602487f90886 0x24dc2f981610bd9) (w 0x5dc3204115894a 0x237408c81bf0c4e 0x5dc1d5411989c6 0x46608c81b9084a)) (q (w 0x16208dc8dd02fd 0x46c468413589a2 0x182408a411b89c6 0x237407189a91022) (w 0xb6402c81190a3a 0x138c0248057026a 0x12402b80590236 0x24c3fc405985b2)))) (q (q (q (w 0x205442f880e8127 0xd8402c8b711036 0xea42a586250df2 0x170c1ed858d04de) (w 0x38e02480591a1e 0x38c16281050b75 0x156c024805900ae 0x17dc08f893481c7)) (q (w 0x129449b829d0a6e 0x108466c8646822b 0x17cc2fb82fb0c12 0x1b3c28e829d1a5a) (w 0x4662528937112a 0x164c10681150ff1 0x162c08a411b878e 0x164a08ac51d041a))) (q (q (w 0x4d600f83c7045e 0x24a09bcb29050d 0x147408d897d105a 0x38c09b88110b86) (w 0x24e02b804900b2 0x203c42f846d1421 0xa742fb88151036 0x8bc2c983a90ff2)) (q (w 0x24c1aa8135029a 0x189425286f9126e 0x4dc40885c30a3a 0x12402b805901c6) (w 0x14fc3bd409385b2 0xcbc03885ce8237 0x1c62af86fb0ed6 0x12402b8a530125))))))) (q (q (q (q (q (q (w 0x58c003844c826b 0xa3413584f703c2 0x11842e783a31252 0x161437d876b1b46) (w 0x157c09b8071026a 0x16402b82d90126 0x1fe2038c0e30092 0xf040718593022a)) (q (w 0x1c603883e500e2 0x1204049c97d0959 0x1c4312870d0166 0x15c024844f1022) (w 0x2ca454c81188167 0xa7428e85f70842 0x12ba071c4a5126e 0x1c404940b38166))) (q (q (w 0x2082059c0b30ff2 0x20443e5881500ce 0x25f403880590902 0x2cc1d881158f4e) (w 0x12bc04987f88167 0x2ce03880b30127 0x205408cc2031bc5 0x204a09ac0590092)) (q (w 0x24dc07d8137847e 0x117c44a84a50d9e 0x5363fc813b853a 0x1242978579026a) (w 0x2cc0a684af02c3 0x1c4024852f0af2 0x12422e81148167 0x1d4a08ac0570166)))) (q (q (q (w 0x1c402b8049027a 0x25f408a80b30b8a 0x1644104115810e 0x123c11a82ee82c7) (w 0x157c40a88130e5a 0x15c02482d902c6 0x294a0b1c0b300e2 0x179404682eb028e)) (q (w 0x51e2af882d0f4e 0x51c2dd85350179 0x4540b1802508be 0x12416c80710166) (w 0x1eda038c05900ae 0xa740298037028a 0x1fe440a8821013a 0xf1c129800b00b2))) (q (q (w 0x113c408801f0092 0x15c02483c70b6e 0x14e09a80710442 0x17dc04c88db1b49) (w 0x129404589370f96 0x22e14e83fd0a3a 0x5843fc84831022 0x934257804900a6)) (q (w 0x14e038804900ae 0x22c4be83190f81 0x124029845f0ff2 0xe9c18981288117) (w 0x3f439b81531406 0x1b3c14e87cb193a 0x125c5084099912a 0x117c045880f102a))))) (q (q (q (q (w 0x15c126881b00a6 0x852045c0710092 0x39dc359871b0382 0x67c14087cb009e) (w 0x1fe4409897d0852 0x884045805308be 0x2ce045816100e2 0x534059808b0125)) (q (w 0x14c024852f0af2 0xa243d3408b8116 0x1c4029808b11be 0x23a029c04900ae) (w 0x20443fc82d716c2 0x15c02983870e7a 0x4ec4be40718092 0x15e403887f9082a))) (q (q (w 0x15c02983870a5e 0xac436e40718092 0xda4408809901fa 0x1be403b8d710f6e) (w 0x189444b86cf0d06 0x203c3e5829d112a 0x14bc3fc88211036 0x14c02c80570092)) (q (w 0x3fc0eb407180e2 0x2a03bc813026e 0x17c0718b171aea 0x26fc2b289b480bf) (w 0x19dc39985210be6 0x237402f881101f6 0x59c092820d099e 0x17843db8197062e)))) (q (q (q (w 0x14bc2bc82d916c2 0x16441080530092 0x1a0c36787f9053a 0x15c2528937112a) (w 0x1a0c4be84d700bf 0x1fe4410829d112a 0x1c402b805300b2 0x306c02c877a80e3)) (q (w 0x1c402b80490abe 0x3843e5405980a6 0x117c02b80530992 0xa7403b405380b2) (w 0x25f2038c4a5126e 0x14bc2bc807100be 0x16402987f908be 0xd7a029c04900ae))) (q (q (w 0x1340ee88810742 0x10ec215800b0556 0x149c5958b7107be 0x149c5b88118809b) (w 0x12402b88ab102a 0x56a02cc05305b2 0x2054206871f1046 0x1641ba80291022)) (q (w 0xb64024805306b6 0xf043ca81808053 0x1fc5b880a70f32 0x22ac014814f0712) (w 0xb6402480570a4e 0x5441af402980a6 0xf6a02cc00903ba 0x6f41ae805f8b86)))))) (q (q (q (q (q (w 0xce445482b70896 0x2dc4595804d00b2 0xa2026c5271156 0x28a038c97d105a) (w 0xa4038814f12fa 0x2a3a038c04900a6 0x6e402f4077879a 0xf041af8565080e)) (q (w 0x22ac1c48077076e 0x6f4389405f8a4e 0x22a422582b706ba 0x89a03bc5270672) (w 0x149c03b80070012 0x94026807100be 0x12402b88ab0052 0x34a004c05305b2))) (q (q (w 0x2431b874b013e 0x12402b80530a4e 0x1f2c11586dc8013 0x1212014c895112e) (w 0x12659484d5134a 0x126024835911dd 0x1edc1d481450995 0x2064342803713aa)) (q (w 0xde40a8821013a 0x2ba4024800b1036 0x258404d87f9053a 0x7c1e88009016a) (w 0x12401488108093 0x1a1462e80368053 0x2d44b0800b1036 0x129449b829d003e)))) (q (q (q (w 0x18440f78674806f 0x1b740a98a031b1a 0x2064342883f02da 0x225c16c8821013a) (w 0x2d44b088950d9e 0x3401b404d853a 0x20443fc8029009a 0xa006c0090092)) (q (w 0x205c40a88190456 0x12ba001c64b0012 0x20b43e58113001a 0xa6268800d92fa) (w 0x5a201bc0ed1235 0x1a0c410809d1ae2 0x1fe414e800d112a 0x1bac50f40298052))) (q (q (w 0x17cc6e586091022 0x204c40c86850086 0x129449b88170f96 0xa4006897d0012) (w 0x612024c7f9053a 0xd9435d404d8956 0x207c51281c70c1a 0x16742108455009a)) (q (w 0x1b042fb86090b3e 0x2064342883f0fd6 0xb6440b881b101e 0x129449b829d0f02) (w 0x1fe4014800d0012 0x10c1be400d8092 0xa64be8009082a 0x217443c85cb19cd))))) (q (q (q (q (w 0x205c40d88190d0a 0x225447587f905b2 0x2d44b084a50f02 0x272006c00d0012) (w 0x5aa000c00d0002 0x2a5c635848f009e 0x4bc00881408093 0x54c07e8b850dba)) (q (w 0x124008c811013a 0x225c206871f0a5e 0x205406e88950d9e 0x13640d840d0e3e) (w 0x225c297873d0021 0x1eda029c8950d9e 0x225c04e83690d8a 0x203c31286f9112a))) (q (q (w 0x4440d804d00a6 0x1fe4006852f0002 0x644a86cf112e 0x36cc0214011905a) (w 0x64c026c7cb032a 0x25f4000801100a7 0xc740f488208003 0xa7400a890b0242)) (q (w 0x1fe440d88190f96 0x2400088950d06 0x5610186968023 0x1c7c006881501ba) (w 0x11c202bc81b081a 0x242c02b84d109ce 0x1fe400480011032 0x1e9420f80da80bf)))) (q (q (q (w 0x36cc40f40719036 0xb9c02b81a91586 0x1e2440d88191042 0x444a8683081a) (w 0x1fe414e80110012 0x6d419b405780be 0x382411686db0e8a 0x17c26e881280bf)) (q (w 0x3ec06887b70c96 0xa74485872502ba 0x14bc3fc881b1032 0x1b3c206875f001a) (w 0x117c0048001112a 0xd8c345400d80ae 0x18541d6810f03ea 0x117c40788231936))) (q (q (w 0x1c46e3881b0b36 0x1c34206875f0e3e 0x205202fc3a90c4a 0x2b0c40f805f1b66) (w 0x85c2cd82e70b02 0x20640088821053a 0x10343c487f91036 0x2d44b088950d06)) (q (w 0x15c0c980090002 0xb341e94001801a 0x2416c87af06ce 0x115c30b400d8002) (w 0x207a008c6630d2e 0x1fe416c881708fe 0x17402bc81b08ca 0x2aea02ec81f102a)))))))) (q (q (q (q (q (q (q (w 0x13e027805f9306 0x17a038c08700b9 0x2bc474405f811a 0x23ac22f805f0f4a) (w 0x1efc40a8819112a 0x117c40a84950f96 0xcf403e881280bf 0x189437e870d1ada)) (q (w 0x339c2e5863280ef 0xb6c28e86090ae2 0x1df4486847b0c0a 0x85c05a8961081a) (w 0x1cc0c7407d8522 0xb7440789510ae2 0x108419e807701fe 0x1843db815d00fa))) (q (q (w 0x117c40a849500be 0x1894386889511d6 0x1c440f8819042e 0x402b80430ff2) (w 0x15e40d800900ba 0x17640a836d0f49 0x1edc09080490d39 0x225c02e802d009e)) (q (w 0x205420688950e3e 0x2400685290ff2 0x20b440d809d00ae 0x2e1c2c1402d92fa) (w 0x206402e8217011a 0x22fc4b0851d1036 0x1fe41aa8625016a 0xb402b800d05b2)))) (q (q (q (w 0xbda024c4af0012 0x644031808d07d2 0x64c16c802306aa 0x15b43f1811f11d6) (w 0x1f141958b270522 0x2d44b08ce70b32 0x1a0c40c800d0a3a 0x240168049112a)) (q (w 0x12600080570ff2 0xebc24780d71025 0x206c40a880f1422 0x206410b83270092) (w 0x3428e8529005a 0x1fe4000800900ae 0x16041d483fe805b 0x153c2cd85170142))) (q (q (w 0x1d7c40b8821103e 0x12943c0889511d6 0x85c40d80b512c2 0x24016840d1032) (w 0x207a024c4650ff2 0x12429788210666 0x1e244b0881b1032 0x119420680b50ebe)) (q (w 0x2401687f90002 0x13e06a80668093 0xb6402783531021 0x208440c881b0002) (w 0x240168529102a 0x124c1a74057813a 0x104440880fd02be 0x206c024862f0002))))) (q (q (q (q (w 0x15c40a88211032 0x206c06e8009005a 0x274206871f102a 0x4202bc09d09fa) (w 0x9e435080118eee 0x1a0c0a18c7f04f6 0x440b88950e22 0x166c40a80490c5e)) (q (w 0x85c40d802d1042 0x2440c87f900ae 0x31fc394801080bb 0x225438886830a46) (w 0x402e852f042e 0x206c024862f0ff2 0xb441080091032 0x1de2008c057102a))) (q (q (w 0xe3c331806508aa 0x31fc24b84090d16 0x1c7c3af86830e1a 0x117c20688950c4a) (w 0x166c02b82170022 0x206c40c8821102a 0x2401687f90002 0x1272008c0490c5e)) (q (w 0x36006852917e2 0x44000800908ca 0x1261508462805b 0x15e73781110932) (w 0x1e2440c81031035 0x204a02ec009081a 0x1f2c02e85dd09a6 0xb44be80110ff2)))) (q (q (q (w 0x15b421086ee805b 0x17e233802c80bb 0x18600880090769 0x203c27382631169) (w 0x206440f827500c2 0x192c016850d0ff2 0xcca030c0110012 0x2084032ce6f08e6)) (q (w 0x1e243af8001103e 0x206440d80b512c2 0xb640048061081a 0x32016c02d0ff2) (w 0x2401680110002 0x2d842f08654801b 0x10343c4805f0022 0x206400688210b36))) (q (q (w 0x36004802d1036 0x25f400680530021 0x12643b7807c805b 0x207c73780c308ea) (w 0x206440d87f905b2 0x3422f86250e1a 0x2fcc0008009005a 0x14e00681930022)) (q (w 0x1d7c16c8065103d 0x258440d840d0f12 0x178432f405f816a 0x208402f8db31042) (w 0x440d881900a6 0x340c980110ff2 0x205a000c009005a 0x7040e587d91992)))))) (q (q (q (q (q (w 0x14b47378c690946 0x1b3c40f87f905b2 0x360048465112a 0x20640ef80ab101d) (w 0x844f740119026 0xc9420440218bca 0x19bc251845f01e2 0xb6440a800d1cde)) (q (w 0x36312870d103e 0x31a4250810b0f6d 0x225436782d91a5a 0x204414c8010805b) (w 0x1b3c40f8817097a 0xb64737802d112a 0x10c3e58465001a 0x43fc80091032))) (q (q (w 0x30c24c838c8023 0xb400884271022 0x1894386800d1cde 0x206440f87cb08ca) (w 0x10c00482d90ff2 0x460468020801b 0x202002c005034e 0xb2c16685090bb6)) (q (w 0x1572010c7af06ce 0xc04e402d95da 0xb6429480210ff2 0x363a001c00d0012) (w 0x7043138c6905f6 0x14b40ea8545037e 0x1b2029c55f00aa 0xc02985c5027a)))) (q (q (q (w 0x1fe444a86cf0012 0x6ca001c00d0002 0x205c34282170396 0x2d44b087811032) (w 0x192c0048053894a 0x14a401080030ff2 0x86006800905b2 0x17e24786971029)) (q (w 0x157c211852d11f6 0x2416c80030042 0x1daa001c00d0002 0x6fc3138a350736) (w 0x14b42118543086e 0x157c02a800905b2 0x1802010c001001a 0x22543678d2d12fa))) (q (q (w 0x192c00480530ff2 0x90418b40618ff2 0x1ddc3508213066a 0x1a1416383dd107a) (w 0x1a0c40c81c5102e 0x129449b8781112a 0x243fc829d00c2 0x186006862f0c96)) (q (w 0xc00680010272 0x288446e820080cb 0xb6400180650abe 0x23e2001c00d0002) (w 0x218422d82cb065a 0x186c37987af06ce 0x2416c852900c2 0x1860018025001a))))) (q (q (q (q (w 0x1842af83310042 0xe000800d0006 0x1c04277812b0861 0x12ec0db80ed0bba) (w 0x5b42fb8171107a 0x20843e5860f0c22 0x20640e288170d0a 0x1e0444a86cf112e)) (q (w 0x24dc14e80b512c2 0x1fe4006c97d094a 0x339a010c0090006 0x1a1402987250c9a) (w 0x2d44b08819038a 0x1863fc8053853a 0x14c04380090042 0x32010c0090ff2))) (q (q (w 0x24dc01087f90052 0x360048003094a 0x36006800900c1 0x10041b08b431741) (w 0x136c5d440218806 0x204c27f86a30f6e 0x13c408876101fa 0x205441087cb0086)) (q (w 0x34294800105b2 0x240018895112e 0xe1414d40298ff2 0xc00480010ff2) (w 0xa601487cb0086 0x1e4139404f92fa 0x84407883b0a82 0x354062881101ee)))) (q (q (q (w 0x10343c4852905b2 0x258425287810d9e 0x72c4758879016a 0x208444a868318fe) (w 0x206410b86b700c6 0x2400188170ff2 0x14e0068001009e 0x203c3db80050f49)) (q (w 0x17f40ef89330162 0x440a80531026 0x9dc41080290d06 0x1fe440c881710f2) (w 0xc44a88eb009e 0xe8c28d40058012 0x6ac40989b5017e 0x18c4078df503be))) (q (q (w 0x178423887e280c3 0x6945b0805300cb 0x9dc031800500c2 0x205c10b88790d6e) (w 0x225447580011032 0x13c3fc80090006 0x288c5d440058052 0x13e04380048053)) (q (w 0x1e40fa80c5128d 0x44407883b0a82 0x3dc05687a5105a 0x72c63f86b704ee) (w 0x2084027821710f2 0x3400087f9102e 0x1b3c475840d0f12 0x12943c088950d06))))))) (q (q (q (q (q (q (w 0x64c00180b512c2 0x2440c845f004a 0x25f4026400d800a 0x4600680050326) (w 0x10c3ed84bd0fa9 0x4422f88950d9e 0x64c0ca8db3000a 0x182026c00d000a)) (q (w 0x1adc13b8063034a 0x206440b821710f2 0x225447580010ff2 0x4400680090006) (w 0xfec032404d809a 0xc3fc88191b66 0x34008804d0012 0xa2002c0050326))) (q (q (w 0xe5c2ac400d8ec6 0x203c18086cd0c66 0x1d0433d87470732 0x171414e860b1b4e) (w 0x1c7c002852f0002 0x1b3c20687890efa 0x2254341821718fe 0x4600188210ff2)) (q (w 0x10ba014c1490009 0x19ec6bc87390386 0x1e2449580c51022 0x31fc05a89610d9e) (w 0xe6444a8683042e 0x19ca026c40d0e3e 0x12543718357019a 0x1344098de30936)))) (q (q (q (w 0xa4407889d13e6 0x103438f80050022 0x20843fc86250dfa 0x26d423840118006) (w 0x1fe460685e10fc6 0x2400180051616 0x207c00888150002 0x2440c80430f96)) (q (w 0x15c40f401188ca 0x2254367800505b2 0x4422f86250e1a 0xc1402481108023) (w 0x189438688950d9e 0xa0c585876a8053 0x14008855f13b2 0xe00480030002))) (q (q (w 0x1474673859914a5 0x2d44b080030846 0x416c87f91032 0x600880050012) (w 0x208440983cb068d 0x131c41240038ff2 0x2600087e4800b 0x22001c0031029)) (q (w 0x3bc04840119c82 0x1bac46840438f96 0x241a883d08093 0x13e1a88008809b) (w 0x2042029c3550021 0x3c4f684a701ea 0x204c27782330006 0xfac3e583cb102a))))) (q (q (q (q (w 0x14ac1fe8579009a 0x2042007c7f90022 0x6fc18485ab0086 0x18c3db8b9f11c6) (w 0x1a0440988a50332 0x1fe40078625021a 0x1f2c0268053060e 0xc3e54043902a)) (q (w 0x10c007810d00af 0xf1c5be88ee801f 0x113c1de88ce8087 0x2054099881280c3) (w 0x19602987f90f96 0x2652033c00f0086 0x205434b848f0236 0x3c026801107fa))) (q (q (w 0x194007406780ce 0x281c3b4406780ce 0x28b4595889300b2 0x4400780670a4e) (w 0x3e026805302aa 0x139c035879d01bd 0x20445bd83b70752 0xff4026800f0092)) (q (w 0x1eda02cc0110a56 0x13cc033c7a51bc2 0x1e2434180691202 0x103444a8233016a) (w 0x1343e588211026 0xff402c87f90022 0x16600780110a56 0x139c20180630879)))) (q (q (q (w 0x237447d8487073a 0x164026800f1c9e 0x1b602c810c80d7 0x8cc476806900cd) (w 0x204c3fc804d0022 0x16400787cb1042 0x204a02cc06d00d6 0xe1c033c7cb07c6)) (q (w 0xe1c0a78059001e 0x20b4007c00f00b2 0x3e026800f082a 0x8ac02ccb9302f1) (w 0xc9c34088210752 0x67434286250d1e 0x3c40b87cb1032 0x2a035c81b0022))) (q (q (w 0x1340aa801f118e 0xf2c10d406d8a52 0x4400087f91032 0x3c029806d00e3) (w 0x1eda036c7cb00d6 0x23bc41082a7162a 0x1b429680651656 0x23cc40c881b0ff2)) (q (w 0x196026800f016a 0x147426e87111041 0x7c3db800b118e 0x19410d80710242) (w 0x13402981550002 0x67440c881b0ff2 0x15b2032c011001e 0x7c00582b3088e)))))) (q (q (q (q (q (w 0x1943e5406d82aa 0xc4477806680cb 0x19e032804d00d6 0x37842f085030f6d) (w 0x1fe40ce88630f4a 0x134008889511d6 0x3c40d806700d7 0x263c50f406780ca)) (q (w 0x14a4379826d0046 0x1b41da861b09be 0x1cc035881a80e7 0x14c007806500ce) (w 0x20b4007c7cb009a 0x3e007804d082a 0x14ac00781171041 0x45c0014065809a))) (q (q (w 0x134007801107fa 0x17c00e40678a56 0x16202fc04d001e 0x6740ff83cb0752) (w 0x4431286811032 0x18c13b825c80b3 0xcd42cc8bb90bc6 0x225447588170d0a)) (q (w 0x206410b84a50f02 0x44033800f0ff2 0xe02f800300be 0x17e1f583a50add) (w 0x17c2968a2d0031 0x66228855f167e 0x440ce8dcd0ae1 0x157c2968c7d0382)))) (q (q (q (w 0xc00c82c5009a 0x19e0268053001e 0x20046a287fd0261 0xf3c409406b9022) (w 0xc228806700d6 0x15ba001c04d001e 0x13400783eb0106 0x1bcc21a83f280cf)) (q (w 0x7403680670a52 0x3c026805302aa 0x21ec1e3876480cf 0x1ae0078053009a) (w 0xee43a487b30015 0x13402981551652 0x1ac033805680db 0x15e001800f0106))) (q (q (w 0x1c429481090019 0x3c001806700ae 0xbb2006c04d00a6 0x5bc5d4405788a6) (w 0xacc22386050c3a 0x55400f800b024e 0x3402b805300e2 0xc008804d001e)) (q (w 0x2e5d084008007 0x2f72001c0030f95 0xfac43289b5020e 0x100405b828c801b) (w 0x645d0852d13c6 0x157c12685d113b2 0xe52006c3fb001a 0xd146438403016e))))) (q (q (q (q (w 0x12600e86b10092 0x79c606812303a1 0x1ac070881080d7 0x3403281550092) (w 0x134029800f0006 0x3402c40498022 0x134029800f0006 0x2742006c0110092)) (q (w 0x342af85d10032 0x3c001804d00a6 0xe2c1448394801b 0x6fc2d88c890bc6) (w 0x23740368a1d0ea2 0x4402981550106 0x1c200cc00f009a 0x1340338019070a))) (q (q (w 0x66006800f0006 0x157c018876b01a5 0xc026800d0032 0x20b4001c7cb001e) (w 0x13c0268003082a 0xd8424588108007 0xf1411480e7091e 0x203c3e583e10cc2)) (q (w 0x20544118003193a 0x13c00180111036 0x3234072880e801b 0x346f080030022) (w 0x227c3db400d87a2 0xc3fc87cb193a 0x443128681001a 0x1fe415c87ca801b)))) (q (q (q (w 0x4431286810006 0x241a8800c801f 0x64c1fa882d001b 0x36027800d009a) (w 0x1a5a00ccde10f49 0xf24075812f08de 0x203c3fc83e10b8e 0x1260088003102a)) (q (w 0xc06084d117b9 0x3c22084ab001a 0xf4401980e7139a 0x3e02480030022) (w 0x189434080030a0d 0x3c40880110067 0xce0198810801f 0x294a007c00f0f95))) (q (q (w 0x288446e8a1d1792 0x24082855f167e 0xf44007800d0092 0x1f92004c0110066) (w 0x431d81bf0cfa 0x61e8800d049a 0x8142fd802b05f1 0x2d240df8d8f03f2)) (q (w 0x28c400083550cfa 0x9342f280d30956 0x157c00180490012 0x1f2c006800f07a2) (w 0x6546d9882c8003 0x61e880010326 0x2001cd271025 0x261868001809e))))))))) (q (q (q (q (q (q (q (q (w 0x3640d8cd3103d 0x2007c2ad0001 0x89400040118676 0xce34480008057) (w 0x87a024c3290001 0xd24000404d8012 0x14e72e8000809f 0x202cc34d0001)) (q (w 0xc840004065863e 0x1ae15a800080cf 0x2036ccdb0001 0x188c000407190b2) (w 0x1de16a800080e7 0x203cccb30001 0x24151407d9bd2 0x60cd800080ff))) (q (q (w 0xe2041c0090295 0x21cc2fb40098012 0xe607980c70192 0x21cc3fb8d210be1) (w 0xa943a181f0810f 0x364201408b9b3a 0x354a046c51f0016 0x1314379408f9cde)) (q (w 0x24e001881e8123 0x1c6447884290cd9 0x189438688110962 0x1f9452c88128133) (w 0x21546848e108137 0x1ada04ec7f710a2 0x205c3f2871d047a 0x1624423409f80a6)))) (q (q (q (w 0x24840318361080a 0x1f9438e81cb0d6e 0x22241068817103e 0x206c0298067097e) (w 0x211c12386288143 0x1c72050c0a100ce 0x29e029852b16e2 0xbfc1528085128d)) (q (w 0x9e42ff868d0722 0x182c0c4806f1242 0x204c35b81cb1136 0x205c40f87e51042) (w 0x222446a840d0efa 0x1c741f5881b097e 0x3f400140ab8f96 0x189438687cb103e))) (q (q (w 0x29c05587e508be 0x14c01581bf03d6 0x1a3c40b402b841a 0x222440c881b013a) (w 0x834029802b097e 0x20c0bc402b8142 0x18c451853a8107 0x1f9435b854f0396)) (q (w 0x12fc4448817103e 0xfda04ec71d1036 0x166400640838106 0x1f9404182550b1e) (w 0x1a043e58579102e 0x36206875f0c4a 0xac029852b013a 0x1f9402588188057))))) (q (q (q (q (w 0x12fc4448817103e 0xae029802b1036 0x230c40b84bd103d 0x1f9422f8053094a) (w 0x122015c02b0097 0x1c1c40a405b80b6 0x29643db8de10143 0x2e7c25388131022)) (q (w 0x20c0318c9d19f6 0x1894340802b0af2 0x14c3f288170f96 0xecc076836a8057) (w 0x206442e870f0aa6 0x9f40e587a50056 0x192c3e588170fca 0x206c02984bf1112))) (q (q (w 0xa5417e82de8057 0x15c413d8279036e 0x29e0e584a51186 0x29c1068d730099) (w 0xea420e8dbd0d5e 0x2dc45cf88131526 0x20c0318c9d00de 0x1a042bc852b102e)) (q (w 0x1f2c3f280a78c4a 0xa54381834a8157 0xa944a48679096e 0xdac01c80f901fa) (w 0x16a42a885530432 0x217434281cb0d1e 0x222440b88211032 0x25843f280ad897e)))) (q (q (q (w 0x2ac3e580b5129e 0xae029802b1036 0x2fea055c4b51059 0x1adc2b880b91b7a) (w 0x2be0e584bf11aa 0xa54057820d00b5 0x354c1728291053e 0x230c29588170396)) (q (w 0x1f9422f80fd094a 0x16e40d87cb00a6 0x154c172836f0591 0x21740e5868f0b52) (w 0x3f440b88211032 0x1f9422f8053015f 0x129446184bf1112 0x206c055805b0f96))) (q (q (w 0x19c423402b8056 0xac295895d0b5a 0xa5430681c48163 0xdac01c80f91292) (w 0x72c2aa85a90766 0x207c3f2881910ba 0x12fc44487cb102e 0xfda059c4a5126e)) (q (w 0x2c405940b781da 0x27a058c0530c96 0x45c4ae8035041a 0x2c3c6ce8742806b) (w 0xecc0f5836b0432 0x72c02a894b037e 0x205c3f288190d0a 0x222432585c50f96)))))) (q (q (q (q (q (w 0x2c43178035097e 0xd6015852b00a6 0x15631286810105 0x9c1b089dd0a75) (w 0x72c25f888901ce 0xa2c3d2402780c6 0x1a473782e3004e 0x230c0e5857900aa)) (q (w 0x2042013c053094a 0x6fc64e8027011e 0x230c295802b00fa 0x15e402a81cb094a) (w 0x1f943e5881700a6 0xa5417f82de804f 0x19dc0e381b68107 0x3e410c82110a3e))) (q (q (w 0xfdc35b80550072 0x20c49b84bf1112 0x23e25288c30396 0x7d410c86791bb9) (w 0x1e1c35b803901f2 0x14e4252893707ee 0xe625f88890396 0x327404fc8a30e1d)) (q (w 0x207c0e5808f00c6 0x251a047c053102e 0xc9c04b85a1007a 0x1e1a01ec6b7066a) (w 0xf44a480131b9a 0x17cc041854d053e 0x72c70881c71296 0x1f6c3eb87dd1246)))) (q (q (q (w 0x222404787d5129a 0x129449b88c3097e 0xb0434d401380a6 0x16a203fc0cf00fe) (w 0x10403f81cd002e 0x189434083f702f2 0x5e25289370be6 0x5c03181a51a05)) (q (w 0x21cc3fa8d210fe2 0x1fbc3e380870fee 0x9c25289370026 0x5e01a802b00a6) (w 0x3f44088b2902f9 0x72c16f82e505f6 0x9e02984a51186 0xe4c1b881f71aa5))) (q (q (w 0x72c4a58539161e 0x23f41b08b448083 0x204459484890916 0x14c0e580e701fa) (w 0x1534154881080ff 0x12fc444853b0462 0xd846bf8c9c8107 0x1ba402085ef0106)) (q (w 0x17146de86790e8a 0x1ec03780750c5e 0x9c14f857900aa 0x222403f82e305f6) (w 0x72c25288c3097e 0x32dc3d6407f80a6 0x6fc05b808780d2 0x1f401a805300fe))))) (q (q (q (q (w 0x14ac01580170e96 0x147c01c407d8f96 0x2224010403980aa 0x18c0e58021897e) (w 0x252401e407f80a6 0xb9406582bf107a 0xe4c04584ef05c6 0x20bc28f8e110b52)) (q (w 0x1ec037807f1052 0x17140e5803900ea 0x230c25f88890c5e 0x82a01ec053094a) (w 0x94400080bb000e 0x2c2f1824f199a 0x209c3d681bf0512 0x18c03d8069010e))) (q (q (w 0x6029803d016e 0x1adc0fa82110059 0x843ea40078f0e 0x16642f3402180c6) (w 0x1f3456083f10afa 0x2dcc0038021191a 0x38444a5854d0726 0x1f5c3ee89230396)) (q (w 0x257c49b80010faa 0x1f425f84a51112 0x18bc01a85c500a6 0x63f2802b002e) (w 0x1adc0f9823704fd 0x230c46940078f0e 0x72c22f80fd094a 0x13200bc7e500a6)))) (q (q (q (w 0x7cc11b803f0d4a 0x3f43c386b702f6 0x2632010c57908be 0x1042f7808306c2) (w 0x36f433c87450dd2 0x18c03a807b00de 0x5c317874b0042 0xb9417d829f052a)) (q (w 0x1a0444488c305c6 0x72c31284bf094a 0x1f9407e85c500a6 0xac295800108be) (w 0x2a40034017902e 0x203a003c5c5111a 0x1c031807b013e 0x72c17182e5052a))) (q (q (w 0x230c22f87e501fa 0x5c40b8053094a 0x63e580010056 0x5e02982550139) (w 0x5c2b8820d0019 0x15e402a81cb0a56 0x15ca006c81700a6 0xbec32082e301ce)) (q (w 0x189c0dd85db1652 0x190c6118644802f 0x20446a982fb17a2 0x129446181cb002e) (w 0x16cc40b862700a6 0x36000800d00da 0x70c2b8827b1035 0x34053881a802f))))))) (q (q (q (q (q (q (w 0x363f287cb00a6 0x192c00883d30165 0x24dc4af80ac8043 0x8440d84bf094a) (w 0x14c00687e50f96 0x72c2b8400d8002 0xfc64f804c8043 0x1042f588208057)) (q (w 0x19e419586e90e8e 0x9c148829f0092 0x8342c78c8b0b32 0x10343c4852b0042) (w 0x129446184bf1112 0x154037807b00ea 0x9e31780530af2 0x32742f286d51afd))) (q (q (w 0x9c13b802d80a6 0x22240e5800d0b8a 0x15e440b8055097e 0x10746d6402780a6) (w 0x194440982390972 0x207c64e860b19f6 0x12fc46a840d0f12 0x1d403184a51186)) (q (w 0x15e4410805500de 0x16641d480530042 0x84106858f0b2e 0x72c016403580a6) (w 0xd413b84bf1112 0x415e800d004e 0x15e440b80550a56 0x3cc023402780a6)))) (q (q (q (w 0x9e01387ca805b 0x176410682770041 0x14c40b802712ba 0x9e3f2800d0a56) (w 0x1ba43a3865d0081 0xb403a807b0cf2 0xec31781cb0b8a 0x23440c40358f96)) (q (w 0x171401c8063193a 0x18bc3e584bf1112 0x205c013800d0026 0xd4059401380a6) (w 0x12fc44480210f0e 0x8632584a51186 0xe403d8da3020d 0x1714029862f0f96))) (q (q (w 0x192c01080b304ee 0x9c00688170026 0x13f2006c7e500a6 0x1c0318c9d08d2) (w 0x72c25288c31aa6 0x117c15e8053102e 0x400681930fca 0x16c00640078f96)) (q (w 0x4e00680ab000e 0x230c25f8889015d 0x343f2845f094a 0x206c3e580530026) (w 0xf4c0254021800e 0x1c00980210022 0x1f2c01b8001001a 0x31ac40740018fca))))) (q (q (q (q (w 0x1ec03186dd1022 0x1da003c895112e 0x8341b5804903d6 0x225436782e50522) (w 0x5c5fd825a801b 0xb8c6de82bf001a 0x23ac367802d05ca 0xbf423a400d912a)) (q (w 0x1d40378947052a 0x4e02981c302ea 0x92c22b83910439 0x3345918475067a) (w 0x167c2ce80130196 0x1c3400682590816 0x5d408f80530c4a 0x18c63588111036))) (q (q (w 0x360298001000e 0x2062009c07b101d 0x360298013001a 0x204411884950cfd) (w 0x100c1ec8361059e 0x18c325881f0f22 0x5d429680530846 0x225c36e8050802f)) (q (w 0x4c0318017112a 0x360008053001a 0x4e6358c7507b1 0x3405b401780a6) (w 0x14a006c7e50f96 0x203c010c7cb07ae 0xb621c8810804f 0x204c21488a30461)))) (q (q (q (w 0x3f41fb80630086 0x400680611022 0x40401ac0270f96 0x9c000800d07da) (w 0x18943868002806f 0x3440f80fd0086 0x204401a80270002 0xe3f287cb006e)) (q (w 0x3602983d7101d 0x97c13082370055 0x147421085f705ba 0x5e4408801713d2) (w 0x39c07980fd01f2 0xfdc34088eb126e 0x14c3128895094a 0x5c016402b8af2))) (q (q (w 0x9a00bc02b0a5a 0xae031800118d6 0xabc3db8de11029 0x1a43d288130136) (w 0xb602986250d02 0xb4312870d0125 0x33ec015881107d6 0x14bc029800702ea)) (q (w 0x4013801700c6 0xb8c0fb85d48057 0x160412c825506d6 0x100440c83a90b36) (w 0x1d7c44a86cf00c6 0x14c05a8961081a 0xac00381751036 0x9c4108053002e)))))) (q (q (q (q (q (w 0xdca003c0010006 0x26438c8391010a 0x1eda00bc811025a 0x1e942148209035a) (w 0x100423483a91026 0x4c4978810805b 0x14b421180530a5a 0x5a01ac09500a6)) (q (w 0x1bc40880fd07d6 0x1a401a802d00ea 0x108c29783f700c6 0x204407e8003000e) (w 0x9c015852d0026 0x1f943e580530002 0x441e94001809e 0x20b405180008007))) (q (q (w 0x20b400040078002 0x129418181a08023 0x1f9407e80250326 0x44000800708be) (w 0x602c87cb009e 0x1c42c383e70091 0x1dc185865b001e 0xc8c30d86a70fc2)) (q (w 0x3b40048894800f 0x203c01087e4801f 0x186c3d84011905a 0x3600687e48027) (w 0x189419f870d051d 0x39bc40f80010932 0x6543f287cf1b66 0x340c9802508be)))) (q (q (q (w 0x16402787cb0022 0x45f88006801b 0x207c25182e8800f 0x243c180051cde) (w 0x1f9440b881501da 0x13c22487cb0036 0x1600680530002 0x60c23e8ba519c9)) (q (w 0x13c2248023088a 0x46000875700a6 0x15b4032849f09e1 0x46000804f0022) (w 0x18e2002c0051035 0x17d401187831432 0x3b40ab80090a9e 0x6c3f28817103e))) (q (q (w 0x13c02984490f96 0x4473780050002 0x16006804f1036 0x1f2c40d87151029) (w 0x7641dd40099022 0x1e46f9837715ea 0x14c29388350dee 0x1bc2008c001009e)) (q (w 0x1e401981bf0706 0x149c008807316f6 0x1400440118002 0x207c0e5811c8013) (w 0x5e3f2881b102e 0x144088009000e 0x34008804f00a6 0x1f140338d92800b))))) (q (q (q (q (w 0x1e00085ad0dbe 0x22dc074802318dd 0x4400385ad0786 0x204405087ca800f) (w 0x11427381ae8013 0x17c00486b10786 0x4400285ad000e 0x3b414b4005801a)) (q (w 0xdfc02787cb0fca 0x3c40b4007801a 0x13c02987cb0fca 0x19428440098002) (w 0x460038008801f 0x7ec3f08c8107a9 0x3402780130616 0x172009c0010006))) (q (q (w 0x127446e848f001e 0x443e788110026 0x3e0028001009e 0x13c3e5815f0fc9) (w 0x3c3e788330027 0xed4006804f0022 0xfe2007c005001a 0xbc24780890e46)) (q (w 0x78c18582070fc2 0xde426880810986 0x24401984d911de 0x1bcc0358caf003e) (w 0x204402980030f5e 0x1429480a50f9e 0x4006804f001e 0x14c00780170022)))) (q (q (q (w 0xe02780111022 0x5640388baf037d 0x249c30d8d8f1022 0x3e2478001001a) (w 0x1f2c0078be30ed5 0x443e7801d0abe 0xe0068003009e 0x3402787cf0025)) (q (w 0xed400180111066 0x2ac004800d000a 0x3b40ed813e8007 0x1f2c3f288151042) (w 0x31ac54b8063091e 0xc006804f0e7a 0x3400a8814800b 0x3c01889b4801f))) (q (q (w 0x6440a400f801a 0x26c38a80690f6e 0x14c3e5881b07ee 0x3c44a8897009e) (w 0x13c00288110f9e 0xfdc031800a800b 0x11442af87cf0f96 0x13c029800500ae)) (q (w 0x240018001001a 0x204424c80288003 0x1f94000881f000e 0x1f92000c009009e) (w 0x207c24c804f0052 0x422f882d082a 0x9dc03188d68007 0x12f420784690d96)))))))) (q (w 0xc40b80170396 0x1f9422f819300a6 0x105440f800d009e 0x2c8001105a) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h76 h95 h96 h97 h104 h110
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3925 u32 32) u76 76) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2537134 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4056,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1007 82),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z2959 u123 123) u125 125)⟩,⟨Z329,Z1211,Z2205,Z3337⟩,⟨Z551,(R u12 Z1402 12),(R u63 Z2394 63),Z3704⟩,⟨(R u95 Z753 95),Z1790,(R (R Z2724 u55 55) u61 61),Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4078 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1053,Z2064,Z2997⟩,⟨Z349,Z1254,(R u12 Z2241 12),Z3491⟩,⟨Z621,(R u95 Z1475 95),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3759⟩,⟨(R u12 Z788 12),(R u98 Z1839 98),Z2762,Z3901⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4132,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1094 18),Z2102,(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z405 u104 104),(R u18 Z1293 18),(R Z2302 u61 61),Z3559⟩,⟨Z648,Z1536,Z2630,Z3792⟩,⟨Z917,Z1886,(R Z2804 u114 114),Z3956⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1155 u31 31) u55 55),(R u110 (R u98 Z2154 98) 110),(R u63 Z3265 63)⟩,⟨Z491,(R (R Z1364 u31 31) u59 59),(R u110 Z2368 110),Z3632⟩,⟨(R Z695 u46 46),Z1746,Z2679,Z3829⟩,⟨(R Z964 u81 81),(R u98 Z1937 98),(R (R Z2907 u119 119) u128 128),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4062,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1011 82),Z2014,Z2965⟩,⟨Z333,Z1224,(R (R Z2219 u111 111) u123 123),Z3432⟩,⟨Z558,Z1429,(R u63 Z2401 63),Z3719⟩,⟨Z761,(R Z1795 u97 97),Z2736,Z3873⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4109,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1064,Z2076,(R Z3015 u114 114)⟩,⟨Z353,Z1265,Z2254,Z3500⟩,⟨Z628,(R Z1498 u125 125),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3763⟩,⟨Z807,Z1852,(R Z2778 u50 50),Z3908⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4139,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1113 82),(R Z2111 u97 97),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u1 Z421 1),(R u18 Z1306 18),Z2320,Z3575⟩,⟨Z653,(R u127 (R u95 Z1592 95) 127),(R (R Z2645 u119 119) u123 123),Z3801⟩,⟨Z934,Z1893,Z2871,Z3965⟩⟩,⟨⟨Z308,(R u95 Z1160 95),(R u98 Z2163 98),(R u63 Z3270 63)⟩,⟨(R u12 Z513 12),Z1369,(R u110 Z2374 110),Z3651⟩,⟨(R u110 Z713 110),Z1763,Z2683,Z3833⟩,⟨(R Z969 u81 81),(R u98 Z1950 98),Z2912,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4068 u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1027,Z2019,Z2972⟩,⟨Z340,Z1235,Z2224,Z3460⟩,⟨(R Z562 u76 76),Z1453,(R Z2456 u46 46),Z3733⟩,⟨(R Z772 u111 111),(R u34 Z1801 34),(R Z2749 u119 119),Z3881⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4114,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R Z1072 u81 81),(R Z2086 u33 33),Z3086⟩,⟨Z363,Z1274,Z2266,Z3536⟩,⟨Z633,Z1508,Z2598,Z3771⟩,⟨(R (R Z826 u76 76) u96 96),Z1867,Z2783,Z3914⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4157,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1121 82),Z2117,(R Z3199 u61 61)⟩,⟨(R u65 Z440 65),(R u82 Z1323 82),(R u110 Z2358 110),Z3589⟩,⟨Z665,(R u127 (R u95 Z1598 95) 127),Z2653,Z3808⟩,⟨(R Z940 u17 17),(R Z1900 u97 97),Z2878,Z3971⟩⟩,⟨⟨Z315,(R u95 Z1169 95),Z2179,Z3319⟩,⟨(R u12 Z522 12),(R u95 Z1378 95),(R u110 Z2378 110),Z3680⟩,⟨Z725,(R Z1768 u33 33),Z2693,Z3840⟩,⟨(R u18 Z974 18),Z1971,(R (R Z2933 u59 59) u61 61),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z4074 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1039,Z2026,(R Z2991 u50 50)⟩,⟨Z344,Z1245,(R u12 Z2233 12),Z3465⟩,⟨(R u12 Z575 12),(R (R Z1470 u31 31) u61 61),(R u110 Z2474 110),Z3739⟩,⟨Z781,(R u34 Z1813 34),Z2753,Z3885⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4124,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1081 18),Z2093,(R Z3096 u59 59)⟩,⟨(R Z401 u104 104),(R Z1285 u81 81),Z2276,Z3542⟩,⟨Z639,Z1532,(R (R Z2616 u55 55) u59 59),Z3786⟩,⟨(R u82 Z906 82),(R Z1877 u33 33),Z2793,Z3949⟩⟩,⟨⟨⟨Z276,Z4167,Z276,Z276⟩,Z1141,(R u34 Z2137 34),(R u110 Z3223 110)⟩,⟨(R u65 Z449 65),Z1341,(R u110 Z2363 110),Z3598⟩,⟨Z669,(R u98 Z1735 98),(R Z2670 u50 50),Z3816⟩,⟨Z953,(R u34 Z1911 34),(R Z2883 u55 55),Z3977⟩⟩,⟨⟨Z319,Z1186,(R Z2195 u59 59),Z3327⟩,⟨Z529,(R Z1391 u123 123),(R u63 Z2385 63),Z3686⟩,⟨(R Z747 u31 31),Z1779,Z2700,Z3848⟩,⟨(R u82 Z997 82),(R Z1984 u55 55),Z2946,(R (R Z4050 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4059,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1008 82),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z2960 u123 123) u125 125)⟩,⟨Z330,Z1212,Z2211,Z3339⟩,⟨Z554,Z1403,(R u63 Z2396 63),Z3706⟩,⟨Z755,Z1791,(R (R Z2726 u55 55) u61 61),Z3864⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4104,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1057,Z2065,Z2998⟩,⟨Z350,(R Z1256 u17 17),(R u12 Z2242 12),Z3493⟩,⟨Z622,Z1478,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3760⟩,⟨(R u12 Z790 12),(R u98 Z1840 98),Z2767,Z3902⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4135,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1103 82),Z2103,(R (R Z3119 u123 123) u128 128)⟩,⟨Z406,(R u18 Z1297 18),(R u110 Z2307 110),Z3560⟩,⟨Z650,Z1545,(R (R Z2641 u119 119) u123 123),Z3793⟩,⟨Z922,Z1887,(R Z2805 u114 114),Z3957⟩⟩,⟨⟨Z300,Z1156,(R u98 Z2157 98),(R u63 Z3266 63)⟩,⟨Z492,(R (R Z1366 u31 31) u59 59),(R u110 Z2369 110),Z3635⟩,⟨(R u110 Z701 110),Z1751,Z2680,Z3830⟩,⟨(R Z965 u81 81),(R u98 Z1938 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4063,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1012 82),Z2015,Z2966⟩,⟨Z334,Z1227,(R (R Z2221 u111 111) u123 123),Z3445⟩,⟨(R Z559 u76 76),(R (R Z1441 u76 76) u96 96),(R u63 Z2402 63),Z3721⟩,⟨(R u95 Z762 95),(R Z1796 u97 97),Z2745,Z3874⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4110,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1065,Z2077,(R Z3016 u114 114)⟩,⟨Z359,Z1267,Z2255,Z3505⟩,⟨Z630,Z1500,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3764⟩,⟨Z812,Z1854,(R Z2779 u50 50),Z3909⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4140,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1114 82),(R Z2112 u97 97),Z3177⟩,⟨(R u1 Z423 1),(R u82 Z1316 82),(R (R Z2328 u111 111) u125 125),Z3577⟩,⟨Z657,(R u127 (R u95 Z1594 95) 127),(R (R Z2646 u119 119) u123 123),Z3803⟩,⟨Z935,Z1894,Z2872,(R (R Z3966 u32 32) u96 96)⟩⟩,⟨⟨Z309,Z1161,Z2170,(R u63 Z3272 63)⟩,⟨(R u12 Z517 12),Z1370,(R u110 Z2375 110),Z3661⟩,⟨(R u110 Z717 110),Z1764,Z2690,Z3835⟩,⟨Z970,Z1958,Z2921,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z4069 u32 32) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1032,Z2020,Z2977⟩,⟨Z341,Z1236,Z2228,Z3462⟩,⟨(R Z563 u76 76),Z1455,(R Z2458 u46 46),Z3735⟩,⟨Z777,(R u34 Z1802 34),(R (R Z2750 u119 119) u125 125),Z3882⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4115,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R Z1074 u81 81),(R Z2088 u33 33),(R Z3092 u59 59)⟩,⟨Z373,Z1277,(R Z2271 u76 76),Z3538⟩,⟨Z634,Z1509,Z2604,Z3773⟩,⟨(R (R Z828 u76 76) u96 96),Z1868,Z2787,Z3940⟩⟩,⟨⟨⟨Z244,Z4158,Z244,Z244⟩,Z1129,(R u34 Z2119 34),(R (R Z3200 u46 46) u61 61)⟩,⟨(R u65 Z443 65),(R u82 Z1325 82),(R u110 Z2359 110),Z3591⟩,⟨Z666,(R u127 (R u95 Z1599 95) 127),Z2654,Z3809⟩,⟨(R Z941 u17 17),(R Z1903 u97 97),(R Z2880 u55 55),Z3972⟩⟩,⟨⟨Z316,(R u95 Z1172 95),Z2185,Z3321⟩,⟨Z524,(R u95 Z1379 95),(R u110 Z2379 110),Z3682⟩,⟨Z729,(R Z1769 u33 33),(R Z2696 u114 114),Z3842⟩,⟨(R u18 Z981 18),(R Z1979 u55 55),(R (R Z2934 u59 59) u61 61),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z4075 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1043,Z2028,Z2992⟩,⟨Z345,Z1247,Z2235,Z3467⟩,⟨(R u12 Z584 12),(R (R Z1471 u31 31) u61 61),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3741⟩,⟨(R u12 Z782 12),(R u98 Z1827 98),Z2755,Z3886⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4128,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1083 18),Z2094,Z3111⟩,⟨(R Z402 u104 104),(R Z1286 u81 81),(R (R Z2297 u46 46) u61 61),Z3543⟩,⟨Z645,Z1533,(R (R Z2619 u55 55) u59 59),Z3787⟩,⟨(R u82 Z907 82),Z1880,Z2794,Z3951⟩⟩,⟨⟨Z277,(R (R Z1151 u31 31) u55 55),(R u98 Z2145 98),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z450 65),Z1343,(R u110 Z2364 110),Z3603⟩,⟨Z671,(R u98 Z1736 98),(R Z2671 u50 50),Z3817⟩,⟨Z961,(R u34 Z1917 34),(R Z2884 u55 55),Z3979⟩⟩,⟨⟨Z320,Z1189,(R Z2196 u59 59),Z3328⟩,⟨Z530,Z1394,(R u63 Z2388 63),Z3688⟩,⟨(R Z748 u31 31),Z1780,Z2710,Z3854⟩,⟨(R u82 Z998 82),Z1997,Z2947,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4060,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1009 82),(R (R Z2010 u111 111) u119 119),(R (R Z2961 u123 123) u125 125)⟩,⟨Z331,Z1215,(R (R Z2217 u111 111) u123 123),Z3341⟩,⟨Z556,(R u12 Z1404 12),(R u63 Z2398 63),Z3716⟩,⟨(R u95 Z756 95),Z1792,Z2732,Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4105,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1058,Z2070,Z3003⟩,⟨Z351,(R Z1259 u17 17),Z2250,Z3495⟩,⟨Z624,(R u95 Z1484 95),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3761⟩,⟨(R u12 Z795 12),(R u98 Z1841 98),Z2768,(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4136,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1107 82),Z2106,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u1 Z408 1),(R u18 Z1299 18),(R u110 Z2309 110),Z3572⟩,⟨Z651,Z1546,(R (R Z2642 u119 119) u123 123),Z3799⟩,⟨Z924,Z1888,Z2859,Z3959⟩⟩,⟨⟨Z306,(R u95 Z1157 95),(R u110 (R u98 Z2160 98) 110),(R u63 Z3267 63)⟩,⟨(R (R Z509 u66 66) u76 76),(R (R Z1367 u31 31) u59 59),(R u110 Z2370 110),Z3639⟩,⟨(R u110 Z706 110),Z1752,Z2681,Z3831⟩,⟨(R Z966 u81 81),(R u110 (R u98 Z1948 98) 110),(R (R (R Z2910 u104 104) u119 119) u128 128),(R (R Z4035 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4064,Z88,Z88⟩,Z1023,Z2016,Z2969⟩,⟨Z335,(R Z1229 u96 96),(R (R Z2222 u111 111) u123 123),Z3456⟩,⟨(R Z560 u76 76),Z1447,Z2435,Z3722⟩,⟨(R u95 Z764 95),Z1799,(R (R Z2747 u119 119) u125 125),Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4112,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1069,Z2080,(R Z3017 u114 114)⟩,⟨Z361,Z1268,Z2257,Z3517⟩,⟨Z631,Z1506,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3765⟩,⟨Z818,Z1855,Z2781,Z3912⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4153,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1115 82),(R Z2114 u97 97),Z3195⟩,⟨(R u1 Z424 1),(R u82 Z1319 82),(R u110 Z2356 110),Z3578⟩,⟨Z659,(R u127 (R u95 Z1595 95) 127),Z2647,Z3805⟩,⟨Z936,Z1898,Z2875,Z3969⟩⟩,⟨⟨Z310,(R u95 Z1163 95),Z2172,Z3317⟩,⟨(R u12 Z518 12),(R u95 Z1372 95),(R u110 Z2376 110),Z3665⟩,⟨Z718,Z1765,Z2691,Z3837⟩,⟨(R u18 Z971 18),Z1962,Z2922,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z4070 u32 32) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1037,Z2021,Z2978⟩,⟨Z342,Z1239,Z2229,Z3463⟩,⟨(R u12 Z569 12),Z1464,(R Z2459 u46 46),Z3737⟩,⟨(R u12 Z778 12),(R u34 Z1810 34),(R Z2751 u125 125),Z3883⟩⟩,⟨⟨⟨Z194,Z4120,Z194,Z194⟩,Z1076,(R Z2089 u33 33),(R Z3093 u59 59)⟩,⟨Z384,Z1280,(R Z2273 u76 76),Z3539⟩,⟨Z637,Z1510,Z2610,Z3774⟩,⟨(R u18 Z890 18),Z1872,Z2788,Z3945⟩⟩,⟨⟨⟨Z262,Z4161,Z262,Z262⟩,Z1132,(R u34 Z2125 34),(R (R Z3201 u46 46) u61 61)⟩,⟨(R u65 Z446 65),(R u82 Z1328 82),(R u110 Z2361 110),Z3595⟩,⟨Z667,(R (R u95 Z1600 95) u96 96),Z2656,Z3810⟩,⟨Z950,Z1905,(R Z2881 u55 55),Z3975⟩⟩,⟨⟨Z317,(R Z1178 u119 119),(R Z2191 u59 59),Z3323⟩,⟨Z525,Z1381,(R u110 Z2380 110),Z3683⟩,⟨Z735,Z1777,(R Z2697 u114 114),Z3845⟩,⟨(R u18 Z983 18),(R Z1982 u55 55),(R (R Z2935 u59 59) u61 61),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z4076 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1044 u17 17),Z2029,Z2994⟩,⟨Z346,Z1248,(R u12 Z2236 12),Z3488⟩,⟨(R u12 Z590 12),(R (R Z1473 u31 31) u61 61),Z2488,Z3756⟩,⟨(R u12 Z784 12),(R u98 Z1828 98),Z2756,Z3896⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4129,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1087 18),Z2096,Z3112⟩,⟨(R Z403 u104 104),Z1288,(R (R Z2299 u46 46) u61 61),Z3547⟩,⟨Z646,Z1534,(R (R Z2620 u55 55) u59 59),Z3789⟩,⟨(R u82 Z910 82),Z1881,Z2795,Z3952⟩⟩,⟨⟨Z287,(R (R Z1153 u31 31) u55 55),(R u110 (R u98 Z2148 98) 110),(R u63 Z3235 63)⟩,⟨(R u65 Z452 65),Z1355,(R u110 Z2365 110),Z3613⟩,⟨Z674,(R u98 Z1739 98),(R Z2673 u50 50),Z3823⟩,⟨Z962,(R u34 Z1918 34),Z2898,Z3980⟩⟩,⟨⟨Z322,Z1192,Z2198,Z3333⟩,⟨Z531,(R u12 Z1397 12),(R u63 Z2390 63),Z3697⟩,⟨(R Z749 u31 31),Z1781,(R (R Z2721 u55 55) u61 61),Z3858⟩,⟨(R u82 Z999 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z2948,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4061,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1010 82),Z2013,(R (R Z2964 u123 123) u125 125)⟩,⟨Z332,Z1218,(R Z2218 u111 111),Z3384⟩,⟨Z557,Z1424,(R u63 Z2399 63),Z3718⟩,⟨(R u95 Z758 95),(R Z1794 u97 97),Z2733,Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4108,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1059,Z2074,Z3004⟩,⟨Z352,(R Z1260 u17 17),Z2252,Z3496⟩,⟨Z626,(R u95 Z1485 95),Z2525,Z3762⟩,⟨Z805,(R Z1850 u104 104),(R Z2776 u50 50),Z3906⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4137,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1109 82),Z2109,(R Z3121 u123 123)⟩,⟨(R u1 Z420 1),(R u18 Z1303 18),(R u110 Z2311 110),Z3574⟩,⟨Z652,(R Z1547 u96 96),(R Z2643 u119 119),Z3800⟩,⟨Z926,Z1892,Z2870,Z3964⟩⟩,⟨⟨Z307,Z1158,(R u110 (R u98 Z2161 98) 110),(R u63 Z3269 63)⟩,⟨Z512,(R u95 Z1368 95),(R u110 Z2371 110),Z3641⟩,⟨(R u110 Z712 110),Z1754,Z2682,Z3832⟩,⟨(R Z967 u81 81),(R u110 (R u98 Z1949 98) 110),(R (R Z2911 u104 104) u128 128),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4067 u32 32) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1025,Z2018,Z2971⟩,⟨Z336,(R Z1230 u96 96),Z2223,Z3458⟩,⟨(R Z561 u76 76),Z1452,Z2453,Z3724⟩,⟨(R u95 Z767 95),(R u34 Z1800 34),(R (R Z2748 u119 119) u125 125),Z3880⟩⟩,⟨⟨⟨Z139,Z4113,Z139,Z139⟩,(R Z1070 u81 81),Z2083,Z3071⟩,⟨Z362,Z1271,Z2261,Z3524⟩,⟨Z632,Z1507,Z2594,Z3769⟩,⟨(R (R Z824 u76 76) u96 96),Z1866,Z2782,Z3913⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4154,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1120 82),(R Z2115 u97 97),(R (R Z3198 u46 46) u61 61)⟩,⟨(R u1 Z426 1),(R u82 Z1322 82),(R u110 Z2357 110),Z3579⟩,⟨Z663,(R u127 (R u95 Z1597 95) 127),Z2652,Z3806⟩,⟨Z937,(R Z1899 u97 97),Z2876,Z3970⟩⟩,⟨⟨Z314,(R u95 Z1166 95),Z2174,Z3318⟩,⟨(R u12 Z519 12),(R u95 Z1373 95),(R u110 Z2377 110),Z3670⟩,⟨Z724,Z1766,Z2692,Z3839⟩,⟨(R u18 Z972 18),Z1965,Z2932,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4073 u32 32) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1038,Z2025,(R Z2989 u50 50)⟩,⟨Z343,Z1242,(R u12 Z2230 12),Z3464⟩,⟨(R u12 Z571 12),(R (R Z1469 u31 31) u61 61),Z2460,Z3738⟩,⟨Z779,(R u34 Z1811 34),(R (R Z2752 u119 119) u125 125),Z3884⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4122,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1077 18),Z2091,(R Z3094 u59 59)⟩,⟨Z387,(R Z1282 u81 81),(R Z2275 u76 76),Z3540⟩,⟨Z638,(R Z1526 u32 32),(R (R Z2615 u55 55) u59 59),Z3784⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1875 u33 33),Z2789,(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨⟨Z275,Z4163,Z275,Z275⟩,Z1135,(R u34 Z2131 34),(R u110 Z3220 110)⟩,⟨(R u65 Z447 65),(R u82 Z1329 82),(R u110 Z2362 110),Z3596⟩,⟨Z668,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2665,Z3813⟩,⟨Z952,(R u34 Z1906 34),(R Z2882 u55 55),Z3976⟩⟩,⟨⟨Z318,Z1182,(R Z2193 u59 59),Z3325⟩,⟨Z528,(R u95 Z1384 95),(R u110 Z2381 110),Z3684⟩,⟨Z746,Z1778,(R Z2699 u114 114),Z3847⟩,⟨(R u18 Z985 18),(R Z1983 u55 55),(R (R Z2938 u59 59) u61 61),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z4077 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1048 u17 17),Z2031,Z2995⟩,⟨Z347,Z1251,Z2240,Z3489⟩,⟨Z618,(R u95 Z1474 95),Z2499,Z3758⟩,⟨Z786,(R u98 Z1829 98),Z2757,Z3897⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4131,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1089 18),Z2100,Z3113⟩,⟨(R Z404 u104 104),(R u18 Z1290 18),(R (R Z2300 u46 46) u61 61),Z3553⟩,⟨Z647,Z1535,Z2623,Z3791⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1882,(R Z2802 u114 114),Z3955⟩⟩,⟨⟨Z288,(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z455,(R (R Z1363 u31 31) u59 59),(R u110 Z2367 110),Z3620⟩,⟨(R Z694 u46 46),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2678,Z3826⟩,⟨Z963,(R u110 (R u98 Z1936 98) 110),(R (R (R Z2906 u104 104) u119 119) u128 128),(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨Z328,(R Z1208 u32 32),Z2200,Z3335⟩,⟨Z532,Z1398,(R u63 Z2392 63),Z3703⟩,⟨(R Z750 u31 31),Z1789,(R (R Z2722 u55 55) u61 61),Z3860⟩,⟨(R u82 Z1000 82),(R (R Z2006 u104 104) u111 111),Z2958,Z4055⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
