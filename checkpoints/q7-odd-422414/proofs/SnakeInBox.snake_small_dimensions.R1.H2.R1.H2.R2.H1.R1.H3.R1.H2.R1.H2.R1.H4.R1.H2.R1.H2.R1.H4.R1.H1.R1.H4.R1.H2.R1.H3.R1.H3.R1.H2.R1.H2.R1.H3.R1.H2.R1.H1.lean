import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2522499 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 113262180548666) (lf 155655) (lf 155655)) (lf 11745435815) (lf 1504246261309063182) (lf 68726792364093)) (node (node (lf 43432789811215) (lf 138553901154406) (lf 43432789811215) (lf 43432789811215)) (lf 26941189349391) (lf 1794139) (lf 3506491)) (node (lf 99516339658901) (lf 1507506) (lf 958565) (lf 3539313)) (node (lf 10738720922) (lf 1745097) (lf 1657386792527724592) (lf 119857237147676))) (node (node (node (lf 11208302727) (lf 15704342595) (lf 11208302727) (lf 11208302727)) (lf 12416524455) (lf 62127843385361) (lf 3514795)) (node (lf 96217938911371) (lf 3288719377) (lf 51133398229021) (lf 3293509)) (node (lf 17044376608787) (lf 136901614280857) (lf 62129454243881) (lf 3391869)) (node (lf 53328528777241) (lf 5973352521) (lf 16443662515) (lf 123155906297886))) (node (node (node (lf 1812062219) (lf 14630559834) (lf 1812062219) (lf 1812062219)) (lf 90068884532266470469812234) (lf 123709085524113) (lf 3408159)) (node (lf 82209907429036952849055752) (lf 1080961229026328720) (lf 139103322218709) (lf 3473755)) (node (lf 102814874558603) (lf 1548349) (lf 1630362445917470794) (lf 9664503824)) (node (lf 725166411895472272) (lf 99739700883462732043010058) (lf 9150688575524852891828) (lf 14631067738))) (node (node (node (lf 7453250302387237781643) (lf 15435874405) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288702989) (lf 6241853525) (lf 3195179)) (node (lf 1543675923) (lf 3557187605) (lf 123709890896033) (lf 3309929)) (node (lf 85837127663781805736230924) (lf 1135011022429913260) (lf 110016824881924623227781164) (lf 119856968712216)) (node (lf 434221) (lf 7315529805) (lf 136905574121656) (lf 16912449571)))) (node (node (node (node (lf 1204359) (lf 15369453626) (lf 1204359) (lf 1204359)) (lf 127005338427527) (lf 14027448463) (lf 1711436585126035516)) (node (node (lf 25840603750407) (lf 138554169589866) (lf 25840603750407) (lf 25840603750407)) (lf 1360112928808026126) (lf 1558296054712582170) (lf 3350935)) (node (lf 17044108140563) (lf 1515577) (lf 2007269) (lf 3342709)) (node (lf 1318945) (lf 1876181) (lf 132506990739664) (lf 128653330300956))) (node (node (node (lf 1368199) (lf 16912449603) (lf 1368199) (lf 1368199)) (lf 15637815465) (lf 132505178595533) (lf 3457297)) (node (lf 113810124955783) (lf 3288670225) (lf 68725987057741) (lf 3342667)) (node (lf 50031738724379) (lf 33539064422427) (lf 132506789404873) (lf 3539325)) (node (lf 6509830169) (lf 7047028745) (lf 2007157) (lf 128653464518686))) (node (node (node (lf 5033385995) (lf 131956025983066) (lf 5033385995) (lf 5033385995)) (lf 102815948431499) (lf 8265082710607389065360) (lf 3522847)) (node (lf 114909770817679) (lf 63225878437907) (lf 139103322218653) (lf 3318163)) (node (lf 102815008776331) (lf 8389107771) (lf 15906726115) (lf 131951059927056)) (node (lf 319523) (lf 129206509478091) (lf 942183) (lf 1335397))) (node (node (node (lf 95117487743115) (lf 16107044965) (lf 95117487743115) (lf 95117487743115)) (lf 11879686315) (lf 1810645) (lf 3408175)) (node (lf 3422773267) (lf 7852204085) (lf 123709823778976) (lf 3457387)) (node (lf 8117288054694580748428) (lf 175925887434800) (lf 139104396091597) (lf 126454038577176)) (node (lf 1482915) (lf 14027432139) (lf 2072819) (lf 113261375242286)))) (node (node (node (node (lf 1335443) (lf 133053390143546) (lf 1335443) (lf 1335443)) (lf 3288670247) (lf 62127843434573) (lf 3162371)) (node (node (lf 96216999387275) (lf 136355683172466) (lf 96216999387275) (lf 96216999387275)) (lf 96218744414351) (lf 1794251) (lf 3473729)) (node (lf 48929945346057) (lf 8120639529) (lf 1612345848116297766) (lf 3277175)) (node (lf 53328528793629) (lf 1892553) (lf 132506722107568) (lf 138548935098396))) (node (node (node (lf 110511187370119) (lf 15369617486) (lf 110511187370119) (lf 110511187370119)) (lf 8560118009301034123400) (lf 114912858284177) (lf 3162391)) (node (lf 7600770206283894702214) (lf 97318524526737) (lf 123709890978005) (lf 3490127)) (node (lf 50029859659787) (lf 1414163272302936090) (lf 136905372803273) (lf 86871082516496)) (node (lf 123705863954589) (lf 15638077641) (lf 112434528969722038816768052) (lf 138549069316126))) (node (node (node (lf 11476770955) (lf 15033213024) (lf 11476770955) (lf 11476770955)) (lf 8633913991695816810658) (lf 1990869) (lf 3260709)) (node (lf 114910844690577) (lf 16308936883) (lf 9298167940976811344028) (lf 3490145)) (node (lf 8043618172539944263826) (lf 4094009373) (lf 1062978719843958954) (lf 85772107743256)) (node (lf 1368227) (lf 1053962173263995018) (lf 8121131097) (lf 15704342563))) (node (node (node (lf 112711552835723) (lf 16643981413) (lf 112711552835723) (lf 112711552835723)) (lf 12685025453) (lf 14832803989) (lf 3211569)) (node (lf 1220755) (lf 12148170901) (lf 106994141352965631956762658) (lf 3309933)) (node (lf 8117414157133615890572) (lf 614467) (lf 9298240007368016167116) (lf 136349643374616)) (node (lf 1482925) (lf 15906513101) (lf 1990891) (lf 15369355310)))) (node (node (node (node (lf 1543626759) (lf 14630469699) (lf 1543626759) (lf 1543626759)) (lf 7046832169) (lf 53331750412305) (lf 3293443)) (node (lf 113809185431687) (lf 96218677297294) (lf 53332555817037) (lf 3178821)) (node (lf 101165808427156) (lf 16711622837) (lf 127558852821158) (lf 3449251)) (node (lf 53328528793617) (lf 15503843463) (lf 7852679219) (lf 102265185058846))) (node (node (node (lf 900812294652502150) (lf 133054732320846) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831894059) (lf 132506252353741) (lf 3391773)) (node (lf 44531361898509) (lf 132503030849681) (lf 139103053766869) (lf 3211609)) (node (lf 87421711769739) (lf 12550824107) (lf 9150666052578913616040) (lf 9664225296)) (node (lf 88521223381137) (lf 58829979639883) (lf 136905641320629) (lf 1335363))) (node (node (node (lf 13624270987) (lf 131956428636256) (lf 13624270987) (lf 13624270987)) (lf 4094009387) (lf 1794195) (lf 3211559)) (node (lf 7674638256168252850316) (lf 8929061900174174208146) (lf 53332287299617) (lf 3195235)) (node (lf 1286173) (lf 103916399665309) (lf 68727060930637) (lf 95667712540696)) (node (lf 368675) (lf 6241755211) (lf 8120901689) (lf 16241279011))) (node (node (node (lf 112711552966797) (lf 128658296356966) (lf 112711552966797) (lf 112711552966797)) (lf 15906349229) (lf 66526963769417) (lf 3326259)) (node (lf 29138736029715) (lf 16443187381) (lf 1876069) (lf 3408241)) (node (lf 1288047087694561294) (lf 696387) (lf 9298240007367613317292) (lf 95667980976156)) (node (lf 1368103) (lf 15906480269) (lf 1925307) (lf 133052584837166))))) (node (node (node (node (node (lf 548871) (lf 119859250413626) (lf 548871) (lf 548871)) (lf 15503532199) (lf 183623811194894) (lf 1711436585663037532)) (node (node (lf 43433863553039) (lf 131957099724906) (lf 43433863553039) (lf 43433863553039)) (lf 1360113478899417126) (lf 190221686366282) (lf 3522875)) (node (lf 117108525703317) (lf 12349489318) (lf 1876195) (lf 3391859)) (node (lf 87971601793166) (lf 1876169) (lf 1657386792259289136) (lf 123155772080156))) (node (node (node (lf 1122439) (lf 16107044931) (lf 1122439) (lf 1122439)) (lf 11342766217) (lf 62128917192721) (lf 3547567)) (node (lf 113810124955787) (lf 7583703087) (lf 68725718605853) (lf 3342661)) (node (lf 17044376608779) (lf 136901614182553) (lf 108807456308923179341512744) (lf 3416479)) (node (lf 2214830097) (lf 7047094345) (lf 16443662515) (lf 10604027934))) (node (node (node (lf 2885804043) (lf 15369715802) (lf 2885804043) (lf 2885804043)) (lf 102816082665643) (lf 132505178546321) (lf 3440927)) (node (lf 88520417992845) (lf 1080961229026295952) (lf 123709890928797) (lf 3490139)) (node (lf 120407060603019) (lf 4094124085) (lf 1630362445917470762) (lf 15369109520)) (node (lf 1008894837821505688) (lf 99740291179273090748661770) (lf 9298262528114529304756) (lf 15033172003))) (node (node (node (lf 1155085) (lf 15436914790) (lf 1155085) (lf 1155085)) (lf 7315267629) (lf 7852466261) (lf 3309867)) (node (lf 3422724115) (lf 7852171315) (lf 15101296848) (lf 3342697)) (node (lf 121506572230805) (lf 4094107697) (lf 139104396091627) (lf 123155503644696)) (node (lf 10773348927599370633250) (lf 5436448781) (lf 16712106168) (lf 16912769148)))) (node (node (node (node (lf 1335431) (lf 126456320278586) (lf 1335431) (lf 1335431)) (lf 15503515783) (lf 114363102478478) (lf 16980549853)) (node (node (lf 43432789794823) (lf 133057014022256) (lf 43432789794823) (lf 43432789794823)) (lf 97318524510375) (lf 190221619118106) (lf 3375425)) (node (lf 17044108140551) (lf 3825639449) (lf 1892455) (lf 3162487)) (node (lf 18144022470681) (lf 125358554317000) (lf 132506990739632) (lf 131951865233436))) (node (node (node (lf 13745036271623) (lf 119860592590926) (lf 13745036271623) (lf 13745036271623)) (lf 12416524425) (lf 114912858316945) (lf 3490065)) (node (lf 113811198697607) (lf 7583703081) (lf 53332555702301) (lf 3359055)) (node (lf 32437673615379) (lf 32439015923739) (lf 132506789404841) (lf 3383707)) (node (lf 6509830161) (lf 1712329) (lf 68727329415253) (lf 131951999451166))) (node (node (node (lf 5033517067) (lf 133055537627226) (lf 5033517067) (lf 5033517067)) (lf 102816082649227) (lf 8855378520966094717072) (lf 3178789)) (node (lf 97316510998665) (lf 11289920812058490978322) (lf 139103053717661) (lf 3375457)) (node (lf 120407194820747) (lf 68723570860077) (lf 130307900334251) (lf 133050571571216)) (node (lf 352291) (lf 113813212455051) (lf 205616728391782) (lf 1876131))) (node (node (node (lf 112709673787531) (lf 16108003440) (lf 112709673787531) (lf 112709673787531)) (lf 12684992683) (lf 2007253) (lf 3457327)) (node (lf 10109040946669330530323) (lf 7852236853) (lf 15101198496) (lf 3506539)) (node (lf 8117414157133615939732) (lf 175925887434784) (lf 139104396091565) (lf 128653061865496)) (node (lf 1417385) (lf 14832738507) (lf 2072811) (lf 119858445107246)))) (node (node (node (node (lf 89070240874630) (lf 136351925076026) (lf 89070240874630) (lf 89070240874630)) (lf 3825541159) (lf 53331750412361) (lf 3187075)) (node (node (lf 113809185431691) (lf 138554706460786) (lf 113809185431691) (lf 113809185431691)) (lf 96768768688294) (lf 1794203) (lf 3506497)) (node (lf 48932092846103) (lf 8120639513) (lf 15638257891) (lf 3309943)) (node (lf 18144022437905) (lf 1646727) (lf 1085497268139327664) (lf 10603487262))) (node (node (node (lf 92919001391241) (lf 126457662455886) (lf 92919001391241) (lf 92919001391241)) (lf 1400875) (lf 132506252353743) (lf 3211543)) (node (lf 7600842263877932630150) (lf 132503030849709) (lf 123709890977997) (lf 3539279)) (node (lf 50031738740763) (lf 1414162721943142426) (lf 136905372803241) (lf 10939924496)) (node (lf 88521357598865) (lf 14027399305) (lf 112434676557187076642734132) (lf 11678277678))) (node (node (node (lf 13624254603) (lf 15369764960) (lf 13624254603) (lf 13624254603)) (lf 8633859947400709554314) (lf 1745043) (lf 3309861)) (node (lf 6493974569610265067656) (lf 12550824083) (lf 9298167940976811278492) (lf 3514795)) (node (lf 8043618172539944263818) (lf 8389107757) (lf 1941613) (lf 86871619387416)) (node (lf 1400995) (lf 1053962173398212746) (lf 8121131065) (lf 15704809578))) (node (node (node (lf 95118293082253) (lf 16644874360) (lf 95118293082253) (lf 95118293082253)) (lf 11879686285) (lf 16443416725) (lf 3162419)) (node (lf 12013756563) (lf 16443154611) (lf 133606435250403) (lf 3342701)) (node (lf 1302559) (lf 811075) (lf 9298240007368016167084) (lf 138548666662936)) (node (lf 1876141) (lf 14027432077) (lf 1990875) (lf 126455514972206)))) (node (node (node (node (lf 2617368583) (lf 15033172035) (lf 2617368583) (lf 2617368583)) (lf 3825541129) (lf 62127843434513) (lf 3326211)) (node (lf 96217938927759) (lf 1450033) (lf 68725987057755) (lf 3195205)) (node (lf 101165338624136) (lf 12416524441) (lf 1908841) (lf 3187075)) (node (lf 6509830175) (lf 1892487) (lf 7718330419) (lf 10603749406))) (node (node (node (lf 1138699) (lf 136353267253326) (lf 1138699) (lf 1138699)) (lf 58827026554891) (lf 123709085556881) (lf 3490077)) (node (lf 44533509398541) (lf 132503030833297) (lf 121510733455517) (lf 3277145)) (node (lf 102815008792731) (lf 12550824091) (lf 1925227) (lf 113259361976336)) (node (lf 123705863938201) (lf 50033081278475) (lf 139104933028053) (lf 13825064995))) (node (node (node (lf 11476885643) (lf 133055940280416) (lf 11476885643) (lf 11476885643)) (lf 3020251149) (lf 1990803) (lf 3309863)) (node (lf 7674638256168252850312) (lf 1482805) (lf 1585320401323098144) (lf 3359079)) (node (lf 51131384569883) (lf 103916399599773) (lf 68726792233005) (lf 102264782405656)) (node (lf 434211) (lf 7315497035) (lf 13872496542763149099064) (lf 16241680498))) (node (node (node (lf 1171471) (lf 131956831289446) (lf 1171471) (lf 1171471)) (lf 15906218125) (lf 53332287234073) (lf 3211577)) (node (lf 29139004497941) (lf 12685058197) (lf 827491) (lf 3457393)) (node (lf 88521357615247) (lf 630857) (lf 1974385) (lf 102265050841116)) (node (lf 56628003266567) (lf 8707854109071898132620) (lf 1794235) (lf 136351119769646))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123157785346106) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11745419399) (lf 183623744045070) (lf 1711436585663037500)) (node (node (lf 25840603750411) (lf 133056611369066) (lf 25840603750411) (lf 25840603750411)) (lf 1360113478899417102) (lf 190221686366234) (lf 3277117)) (node (lf 954862087250813074) (lf 1507494) (lf 1908965) (lf 3228021)) (node (lf 10738720910) (lf 1745101) (lf 132507057856721) (lf 15369207836))) (node (node (node (lf 11208351879) (lf 16241279043) (lf 11208351879) (lf 11208351879)) (lf 15637749927) (lf 101553901283135817486237712) (lf 3383707)) (node (lf 113811198697611) (lf 62125695688721) (lf 68725987057749) (lf 3162443)) (node (lf 32437673631771) (lf 1116994424494424216) (lf 108807751456828358694338600) (lf 3473789)) (node (lf 6509830173) (lf 7047159881) (lf 1990835) (lf 15369224222))) (node (node (node (lf 5033287691) (lf 126458467762266) (lf 5033287691) (lf 5033287691)) (lf 96218878664843) (lf 132506252353681) (lf 3473695)) (node (lf 114908697059465) (lf 1080961228892078224) (lf 139103322218701) (lf 3539291)) (node (lf 102815008776339) (lf 4094124077) (lf 1630362445917274154) (lf 126453501706256)) (node (lf 1008894837821472912) (lf 99740291233316286277107722) (lf 991347) (lf 15033720928))) (node (node (node (lf 9887797121270329483274) (lf 15704342629) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 4094009357) (lf 5973385237) (lf 3326251)) (node (lf 1812127763) (lf 4094107701) (lf 123709823778976) (lf 3359083)) (node (lf 121506572181645) (lf 4094042145) (lf 132507057873101) (lf 10201374744)) (node (lf 1384611) (lf 7315628109) (lf 136905574121656) (lf 102266258800686)))) (node (node (node (node (lf 1204363) (lf 128655343566906) (lf 1204363) (lf 1204363)) (lf 8486285992611741450374) (lf 1712209) (lf 16980549821)) (node (node (lf 43433863667727) (lf 136355548954736) (lf 43433863667727) (lf 43433863667727)) (lf 97318524510351) (lf 1810651) (lf 3408193)) (node (lf 1252013892092182534) (lf 8120639541) (lf 7047274595) (lf 3211639)) (node (lf 18144022470673) (lf 1695945) (lf 1085497268139327664) (lf 133051376877596))) (node (node (node (lf 84122371432583) (lf 123159127523406) (lf 84122371432583) (lf 84122371432583)) (lf 15637881001) (lf 123709085573321) (lf 3522833)) (node (lf 113811198828687) (lf 7583703057) (lf 68725987057693) (lf 3408207)) (node (lf 50029859659795) (lf 1414163272303001642) (lf 136904835915977) (lf 83572547584016)) (node (lf 88521357631641) (lf 1908937) (lf 68727329415221) (lf 133051511095326))) (node (node (node (lf 9597722763) (lf 136354072559706) (lf 9597722763) (lf 9597722763)) (lf 129205167055019) (lf 8855446076609772716176) (lf 3195173)) (node (lf 114910844559501) (lf 12550840499) (lf 139103053652125) (lf 3408225)) (node (lf 120409073901723) (lf 68723570860061) (lf 15906726059) (lf 136349106503696)) (node (lf 417827) (lf 120410416439435) (lf 2039929) (lf 15435874339))) (node (node (node (lf 95118293049483) (lf 16241279077) (lf 95118293049483) (lf 95118293049483)) (lf 11611234445) (lf 1745045) (lf 3506479)) (node (lf 10403094675) (lf 12416622771) (lf 123709823778976) (lf 3539307)) (node (lf 8117414157133615939724) (lf 175925887369248) (lf 132507057627309) (lf 131951596797976)) (node (lf 1482921) (lf 15906480331) (lf 2072795) (lf 123156980039726)))) (node (node (node (node (lf 1105927) (lf 138550948364346) (lf 1105927) (lf 1105927)) (lf 7046766631) (lf 62127843434569) (lf 3195139)) (node (node (lf 87420906365063) (lf 138555109113976) (lf 87420906365063) (lf 87420906365063)) (lf 96768768688270) (lf 1810525) (lf 3522881)) (node (lf 48932092846089) (lf 11511308765289616048152) (lf 128108608643239) (lf 3342711)) (node (lf 2214846489) (lf 1892559) (lf 1990771) (lf 10940039198))) (node (node (node (lf 110511187435657) (lf 128656685744206) (lf 110511187435657) (lf 110511187435657)) (lf 58827026571307) (lf 123709085573265) (lf 3277079)) (node (lf 7600842271574514024582) (lf 97318524493969) (lf 139103322218715) (lf 3211601)) (node (lf 85232590957988797898440714) (lf 12685107379) (lf 8855486620552901755048) (lf 95667175669776)) (node (lf 123705863954585) (lf 15638012041) (lf 139104933028083) (lf 12482723875))) (node (node (node (lf 10403045515) (lf 126458870415456) (lf 10403045515) (lf 10403045515)) (lf 8633913990596238000266) (lf 16309198995) (lf 3326245)) (node (lf 7674566190327676371080) (lf 16308986035) (lf 9298154428528259072156) (lf 3539297)) (node (lf 8043618171440365453450) (lf 8389107741) (lf 68727060930667) (lf 10200834072)) (node (lf 1466531) (lf 1679437) (lf 8121032793) (lf 16107044899))) (node (node (node (lf 112710479126669) (lf 16912449637) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 66526963769429) (lf 3277107)) (node (lf 1269907) (lf 12685090997) (lf 1089997568963535010) (lf 3285391)) (node (lf 1288047087694594070) (lf 598083) (lf 8855504637150434525356) (lf 86871887822876)) (node (lf 1876149) (lf 15906611405) (lf 1990843) (lf 128654538260526)))) (node (node (node (node (lf 2617434119) (lf 1876035) (lf 2617434119) (lf 2617434119)) (lf 7046897705) (lf 62128917192781) (lf 3350935)) (node (lf 113810124972175) (lf 3288719405) (lf 53332555816989) (lf 3227973)) (node (lf 101165808427144) (lf 16711622825) (lf 66528037642343) (lf 3219847)) (node (lf 18143888220177) (lf 126457663258758) (lf 1666395641519816754) (lf 113260301500446))) (node (node (node (lf 1006739467) (lf 138552290541646) (lf 1006739467) (lf 1006739467)) (lf 58827831861259) (lf 132505178579089) (lf 3522845)) (node (lf 82209907429036952849072140) (lf 132503030800529) (lf 139103053766861) (lf 3359067)) (node (lf 120407194837147) (lf 12550758555) (lf 59930564976683) (lf 119856431841296)) (node (lf 123705863938193) (lf 58829174300683) (lf 139104933028021) (lf 13825761358))) (node (node (node (lf 13624369291) (lf 136354475212896) (lf 13624369291) (lf 13624369291)) (lf 7315234859) (lf 133055538430098) (lf 3326247)) (node (lf 7674638256168252833928) (lf 3825639475) (lf 1585320401323032608) (lf 3178857)) (node (lf 85837127663781805736280084) (lf 139100905971869) (lf 110016382146554406048989228) (lf 10201096216)) (node (lf 368681) (lf 5167996941) (lf 136905641238713) (lf 16643981347))) (node (node (node (lf 43431850270727) (lf 133056342933606) (lf 43431850270727) (lf 43431850270727)) (lf 8707709976289488486540) (lf 66526963769369) (lf 3359035)) (node (lf 86321931657363) (lf 12416606375) (lf 860261) (lf 3482023)) (node (lf 87971601793166) (lf 11953940565911115726914) (lf 1657386792527921232) (lf 10469531676)) (node (lf 10846892702916925472774) (lf 1695823) (lf 1135040162709586106) (lf 138550143057966))))) (node (node (node (node (node (lf 1138823) (lf 12483076154) (lf 1138823) (lf 1138823)) (lf 15503581351) (lf 14027448523) (lf 1711436585662906428)) (node (node (lf 43432789794827) (lf 136355146301546) (lf 43432789794827) (lf 43432789794827)) (lf 1360113478899384334) (lf 1558296054712582170) (lf 3326269)) (node (lf 954862087519248530) (lf 1458342) (lf 1941733) (lf 3309941)) (node (lf 10671571086) (lf 1876173) (lf 132506789224625) (lf 126454307012636))) (node (node (node (lf 1171591) (lf 16643981379) (lf 1171591) (lf 1171591)) (lf 12416589993) (lf 123709085573325) (lf 3326221)) (node (lf 96217938911367) (lf 7583703085) (lf 53332555767837) (lf 3195211)) (node (lf 50029859676187) (lf 1531963) (lf 136905372803303) (lf 3506557)) (node (lf 2214797329) (lf 5973286921) (lf 16309313715) (lf 126454441230366))) (node (node (node (lf 2885902347) (lf 128657491050586) (lf 2885902347) (lf 2885902347)) (lf 129204361732267) (lf 8855446076609906966728) (lf 3490079)) (node (lf 97317584773263) (lf 1466419) (lf 123709890863261) (lf 3244381)) (node (lf 120407194820755) (lf 4094124061) (lf 1630361895557480490) (lf 128652524994576)) (node (lf 1008894837687255184) (lf 120410416455883) (lf 991335) (lf 1876003))) (node (node (node (lf 86321394720907) (lf 15705350250) (lf 86321394720907) (lf 86321394720907)) (lf 7315365933) (lf 7852433429) (lf 3359023)) (node (lf 3422740499) (lf 3825639445) (lf 15101296800) (lf 3391851)) (node (lf 6936696433977169445004) (lf 3825606689) (lf 132507057873069) (lf 15369175064)) (node (lf 1417379) (lf 7315496973) (lf 16712007864) (lf 11677491246)))) (node (node (node (node (lf 1335435) (lf 131953878499386) (lf 1335435) (lf 1335435)) (lf 1384489) (lf 53331750412365) (lf 1139544861982818492)) (node (node (lf 87420906365067) (lf 138554572243056) (lf 87420906365067) (lf 87420906365067)) (lf 97318524477583) (lf 14832853147) (lf 3440961)) (node (lf 1253401) (lf 3825541145) (lf 7047274535) (lf 3252619)) (node (lf 2214846493) (lf 15503843529) (lf 132506990543024) (lf 136349911810076))) (node (node (node (lf 110510650499207) (lf 13825253454) (lf 110510650499207) (lf 110510650499207)) (lf 15637749897) (lf 132505178595529) (lf 3424531)) (node (lf 6420178585566483398790) (lf 91882494582086001678942224) (lf 105181121517887267174711324) (lf 3457359)) (node (lf 32437673615371) (lf 1414163272303001626) (lf 136904835915945) (lf 85771570872336)) (node (lf 88521357631633) (lf 1646729) (lf 68727597867061) (lf 136350046027806))) (node (node (node (lf 10403029131) (lf 138553095848026) (lf 10403029131) (lf 10403029131)) (lf 129204361715851) (lf 1794261) (lf 3227941)) (node (lf 114910844559497) (lf 12148170899) (lf 9298167940976811344076) (lf 3473761)) (node (lf 8043492070650799079562) (lf 8389107765) (lf 15772442795) (lf 138548129792016)) (node (lf 811043) (lf 129206509461643) (lf 8121131113) (lf 15436374118))) (node (node (node (lf 112710479093899) (lf 16242221170) (lf 112710479093899) (lf 112710479093899)) (lf 15906218155) (lf 16443482325) (lf 3522863)) (node (lf 12013707411) (lf 12685058227) (lf 1859683) (lf 3244397)) (node (lf 8117414155484147122316) (lf 175925618933792) (lf 139104127393965) (lf 133051108442136)) (node (lf 1876137) (lf 14832771277) (lf 2072763) (lf 11677769774)))) (node (node (node (node (lf 1543577607) (lf 13825065027) (lf 1543577607) (lf 1543577607)) (lf 3825606697) (lf 62128917192783) (lf 3260675)) (node (lf 96216999387271) (lf 96768768655502) (lf 53332555817045) (lf 3547567)) (node (lf 87971199090824) (lf 12416622745) (lf 15638257831) (lf 3424633)) (node (lf 2214846481) (lf 1695879) (lf 7852679267) (lf 95668115193886))) (node (node (node (lf 900812294115631238) (lf 131955220676686) (lf 900812294115631238) (lf 900812294115631238)) (lf 32438747488267) (lf 132505178595473) (lf 3277083)) (node (lf 1187857) (lf 132503030849705) (lf 123709890977949) (lf 3178841)) (node (lf 87421711769747) (lf 12685107371) (lf 9150634525732254580904) (lf 102264245534736)) (node (lf 123705863954577) (lf 1663051) (lf 136905641320661) (lf 12483584058))) (node (node (node (lf 11476787339) (lf 128657893703776) (lf 11476787339) (lf 11476787339)) (lf 1417261) (lf 1990875) (lf 3162407)) (node (lf 7674638247921714299016) (lf 16308920467) (lf 53332555800657) (lf 3162467)) (node (lf 8043618172539877081226) (lf 95509714816837451367415836) (lf 62129722712141) (lf 10939990040)) (node (lf 1859747) (lf 5436448843) (lf 8121032761) (lf 16107462768))) (node (node (node (lf 112711552868493) (lf 16913309820) (lf 112711552868493) (lf 112711552868493)) (lf 12684992653) (lf 53332287332377) (lf 3309875)) (node (lf 1466515) (lf 12416622741) (lf 1089999767986790562) (lf 3375473)) (node (lf 1288047087694594062) (lf 630851) (lf 9298226494919463764140) (lf 10940022812)) (node (lf 1026919682631073954) (lf 14832738445) (lf 1925339) (lf 131953073193006)))) (node (node (node (node (lf 9597689991) (lf 15435874371) (lf 9597689991) (lf 9597689991)) (lf 11879653543) (lf 62128917192777) (lf 3482023)) (node (lf 113811198713999) (lf 3288719401) (lf 68725718605909) (lf 3260741)) (node (lf 1269787) (lf 16711622809) (lf 62129454243913) (lf 3375485)) (node (lf 2214830105) (lf 1646665) (lf 2007283) (lf 119857371365406))) (node (node (node (lf 1812045835) (lf 123159932829786) (lf 1812045835) (lf 1812045835)) (lf 90067113590792198824411146) (lf 132506252353737) (lf 3359007)) (node (lf 82209907429036952849072136) (lf 797232803100295312) (lf 121510733389981) (lf 3391835)) (node (lf 102814874558611) (lf 846779546229620890) (lf 58830516477995) (lf 123154966773776)) (node (lf 123705863905425) (lf 58829979607051) (lf 136905641074869) (lf 14630469667))) (node (node (node (lf 13624500363) (lf 138553498501216) (lf 13624500363) (lf 13624500363)) (lf 4094042157) (lf 1744981) (lf 3162411)) (node (lf 1204243) (lf 4094074931) (lf 1585320401054597152) (lf 3211625)) (node (lf 85837127663781805736280076) (lf 139100905906333) (lf 110016824868412175078228012) (lf 113259898847256)) (node (lf 434217) (lf 6241787981) (lf 16712106216) (lf 16644333688))) (node (node (node (lf 25840603766799) (lf 136354877866086) (lf 25840603766799) (lf 25840603766799)) (lf 1433647) (lf 12691900403601361141784) (lf 3391803)) (node (lf 99516339626131) (lf 12349489318) (lf 893029) (lf 3506545)) (node (lf 87971601793166) (lf 1679561) (lf 1657386792527921200) (lf 113260167282716)) (node (lf 10847144904496058220550) (lf 183623811194954) (lf 2072701) (lf 12482797626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cd244bc4ff0abd 0xffa44cc2ad0546 0x171c43d489b882e 0x102a44fc88d113b) (w 0x22642c148a18756 0x1b6e39586da9147 0x1a2c452c72b0c7d 0x22a6395868a914f)) (q (w 0x5d2455c8a706d9 0x204c0cd88ad8266 0x1da2457c84d0f5e 0x171c42e48b18b8e) (w 0x15c05748b390aa 0x22d63118694815f 0x188434948b786de 0x1c5a45cc64706de))) (q (q (w 0x4cc40247178e32 0x22f639586669177 0x202a45fc19b09bd 0x1b2a460c8450266) (w 0x1cac33e48c3914a 0x21ec21187448cfb 0x1eac2118730918b 0x1a843648652918f)) (q (w 0x232e1be88c983c6 0x2152466c2210601 0x22a433348cf8b8e 0x234e184830091a3) (w 0x1bda46ac5c710f1 0x10c41c548d78e56 0x188c324442b8856 0x1a7438786ee8863)))) (q (q (q (w 0x18aa2afc37d0abe 0xa62315c6ff0da6 0x22f437b4649849a 0x236e151836e91b3) (w 0x2376424849d0f15 0x237e33586fd0c89 0x204a470c3470f15 0x5da471c80b0b8e)) (q (w 0x239e0cd88e58266 0x1e64474c2390509 0x65c39f48eb8f2e 0x6dc0c248ed8336) (w 0x192c38d867291df 0x14da339c1e30596 0xda2478c3ad0a2e 0x8401c48f38692))) (q (q (w 0xe74214838a91eb 0x237c0bb48f78756 0x23ee33e868a91f3 0x66c1a4836b065a) (w 0x187c335828691fb 0x146247fc1790c8a 0x229c0bc4901840e 0x1c8c366490386da)) (q (w 0x10cc27549058e42 0x24260c08796920f 0x1b42485c6250e3d 0x243e349890d8da6) (w 0x244e1b6891189ba 0xa1a357c6fd0d5d 0x199e34586250cce 0x1aac201491586da))))) (q (q (q (q (w 0x246636589178c4a 0x10fc275491b89ba 0x1ac636986b0923b 0xa1c201866d8cda) (w 0x242e485863e923f 0x1a32490c8c309b9 0x1372491c7210e46 0xdb2492c6210da2)) (q (w 0x249e36886210d26 0x1b2c494c72b0d79 0x24b631086809257 0x1904497c7230cfd) (w 0x24b649686c29263 0x1c7a3e0c7c10025 0x1f8c00949339252 0x1f163e28012926b))) (q (q (w 0xe2a3dbc7b70025 0x19aa260c4c50982 0x340a844c58c3e 0x109c1c5415182a6) (w 0xe2c3e5801282a7 0x1f2e163832e8cd7 0x1c0231fc8d70c7d 0x1a5449bc5830c46)) (q (w 0x24e6311866e8d2b 0xe2a49dc207060d 0x1c8c39044bd897a 0x188631086468e43) (w 0x78c33d871d0c99 0x24f618f83008c8f 0x24fe0a480a30305 0x7da4a0c69906f9)))) (q (q (q (w 0x19523f1c8770fc6 0x232230ec1e30c3a 0x60a173c37d05ce 0x5140c046558142) (w 0x250e2da85e29193 0x251614388bd0d95 0x251e0e881d5060d 0x5340a481450f81)) (q (w 0x252e12682929293 0x5244a6c0a1030d 0x254648b868a929f 0x1aaa4a9c0ad030d) (w 0x255e36589558e56 0x138a4acc7230d7d 0x14c4260838b0872 0x256e2f185e70b76))) (q (q (w 0x25764408527111d 0x19124afc5b50bbd 0x258e20189618d5e 0xfac259815100c1) (w 0x259e103829892cb 0x25a61a483470f21 0x25ae40583470f0d 0x25b63c683471021)) (q (w 0x25be3bc83550ff9 0xc524b8c8b902f1 0x1ecc00946478c8e 0x251e4a3801292e7) (w 0x3b42388163020d 0x1ef63de801282c7 0xa52178c2f1020d 0x25de05289758496)))))) (q (q (q (q (q (w 0x25e6266835f02dd 0xe2c47b856d0b11 0x8360e8820c92f7 0x163c2c583b10a6d) (w 0xbcc2d082d892fb 0x1e9c09287868b43 0x14242f0497f9016 0xb4c18049818a0a)) (q (w 0x261630f86fa9307 0x128c41f49878b06 0x15e24c4c78310be 0x11322bcc50707e2) (w 0x1b924c5c381070a 0x8e419846e58e56 0xa841b7498d869a 0x2646333836e931f))) (q (q (w 0xdaa4c9c1ad0301 0x4dc0c049959246 0x26662838576932f 0x266e1b588fb065d) (w 0x192c4cec71b0c21 0x8ec4cfc1e3000a 0x1c8c3814235846a 0x268614d858e8e07)) (q (w 0xdb24d1c2390511 0x124d2c28511a2 0x1be2308c6130c22 0x51c3e246138e42) (w 0x26a61348254934f 0x19fc4d5c7230cd1 0x23ee47d83308cff 0x26b640982390ff5)))) (q (q (q (w 0x1a0a4d7c42f0715 0x140c27a46238c46 0x19f438f44f583ae 0x1aae46b86aa8d07) (w 0x187e37d861f0d21 0x12e425e46fb86de 0x12f637e86e88973 0x1b9a46bc21f0529)) (q (w 0x236414249b18e46 0x1b9e4d586e691b3 0xf0434c871b0d49 0x10cc27143c186fa) (w 0x1fdc15087488d4b 0x26ce13f82a31357 0x18224d5c8991355 0x101c27149b58aaa))) (q (q (w 0x101e1c6838b08d2 0x8324dbc5550b01 0xe341c548cd919a 0x26ee259838a9373) (w 0xb124dec0ad0815 0x8a429b42c583e2 0x5524dfc5890b1e 0x7ac19249c181ea)) (q (w 0x2716234838a9387 0x177c2f382f90b85 0x26ee25889ba938f 0xb0616181eb0581) (w 0xb0e28d85a90bbd 0xc244e4c51b0bcd 0x178c11685349397 0x10b40a949cd8bbe))))) (q (q (q (q (w 0x19be49b866e82a7 0xc1a49bc2210419 0x1d5c00948cd919a 0x189438f86088eaf) (w 0x144ce86988c4b 0x11a4273469986fa 0x7960f28012933b 0x271a4e7c43f0715)) (q (w 0x60a4e8c5df0a12 0xb5418349d3811e 0x13ac1f784e693ab 0x2766311832e93af) (w 0x276e04781b70305 0x134a493c92709b5 0x137a268c4d1070a 0x1b4c37f44d38846))) (q (q (w 0x177c11685e293bb 0xfbc1fb80d693bf 0xa6c14a89aa93c3 0x2796391864093c7) (w 0xcc24f3c93102ed 0xd541b549e99262 0x139c0de844a93d7 0x27b61c2838109c6)) (q (w 0x1af22bbc3f50aed 0x15542a046258c4a 0x8c1d7803893df 0x16424f9c22b13e3) (w 0x279435f49f58a4e 0x273e21c89ce8d7f 0x27961dc8127090d 0x16442c482750aed)))) (q (q (q (w 0x1ba437e86c093ef 0xee4374c5470906 0x17dc2f8845c93f3 0x27f646184de93f7) (w 0x20420c89ff82ee 0x280e09281749403 0x2816396818d0ea1 0xa62503c49b090d)) (q (w 0x15420548d791ae 0x24ac26d4a0980ba 0x1a243544a0b890a 0xf0e00283c30c36) (w 0x1b42506c1b30309 0x107c2be46d193ba 0x4f40c149dd8a3e 0x23c0d9817c941f))) (q (q (w 0x137c4ab83fe82fb 0x27f64fe81749423 0x1fca509c4170af9 0x285e3fd8a158b8e) (w 0x2866101852b0a31 0xdf250dc41309bd 0x248c30446a38d46 0xd240d4836b143b)) (q (w 0x1b2c20684dc943f 0x16142ef4a218816 0x288e45a89ea8b0b 0xd343bc4a258daa) (w 0x289651284da944f 0x15f2514c34d065d 0x28ae20b889b0d56 0x1602516c31d0bcd))))))) (q (q (q (q (q (q (w 0x24ac26e4a2f882e 0xfd41f884e29463 0x28d611383049467 0x14bc28c82210bcd) (w 0x28e61018518946f 0x180a34ec69d06f9 0x174451dc57d0c26 0x149c2ef4a3d8baa)) (q (w 0x290623585de947f 0xcca521c6cb09b9 0xb406a43338266 0x291e4b78606948b) (w 0x292627184c712dd 0xfbc27381b112dd 0x89429a4a499492 0x293609984869497))) (q (q (w 0x4a350c6a106f9 0x4e40c28137012a 0x24243cb87790e6a 0x6240cd81a50356) (w 0x255c26e47b38f66 0x10640cc80810802 0x294648c84de949f 0x1af2361c6d30d85)) (q (w 0x47c24248a99152 0x2956341860694a7 0x291a52bc5270b11 0x121435e872b0e3e) (w 0x1af63fe8779024e 0x5da395c08102ed 0x23d2523c08112c6 0x3bc17848f58446)))) (q (q (q (w 0xb660ea82d885e3 0x170a2e0c5090b81 0x75c27b45c38a12 0x9460e9825089ef) (w 0x94a12ac1d304a9 0x1414478425383a6 0x15d6283857491e3 0x14e229ac5050a69)) (q (w 0x141c2b845398a0a 0x15ce28385728ae3 0x168229bc5050a6d 0x74c4d445a183aa) (w 0x148e27e85229353 0x9021e2c3710789 0x13f429242418396 0x16ce28085b28a4b))) (q (q (w 0xb2a2d8c5010b61 0x7240fe42cb839a 0x158627f856083fb 0x8fa2aec4ff0ab9) (w 0x7240ff423f8396 0x13c60e784f083ff 0x19ca4bcc07912f1 0x130c4f64673839a)) (q (w 0xf0e1b883c293db 0x8d24b2c4c712c9 0x26044ad42358396 0x25ee0f9897a92b7) (w 0x1230cc6190009 0x1854002461b8c36 0x1630b80048c2b 0x78a075c62f01d5))))) (q (q (q (q (w 0x19340f146178c96 0x192e32781e28c5f 0x78a326c65103c5 0x1a6c1be41e38ca6) (w 0xdf634f837c8c9f 0x172a328c7110b95 0x1c4c2e546538e1a 0x1a7e38a85ca8d37)) (q (w 0x18e22e5c70b0b95 0x1c6407546398e46 0x18a637e862881d7 0x18b231dc6d30c75) (w 0x1a5c31e462d8d2e 0x1a5e38d86d68c7b 0x195a318c71b0c61 0x1c6c32f46578e36))) (q (q (w 0x172e38d85ca8cbf 0x1982369c71d0db1 0x1c7435346618e3a 0x185638e86148d4f) (w 0x193a317c71d0c5d 0x1c3c382464f8e3a 0x192e387864a8daf 0x1234ec70f0d39)) (q (w 0x1bd432640058dea 0xdf637a837c8c9b 0x1a8230cc6c90c31 0x1a2431346a18d92) (w 0x1976344865c8c4f 0x19e2332c6890cc9 0x1a2434346798d12 0x186e344861a8d0f)))) (q (q (q (w 0x4a0e8c1d10025 0x75c00941e983d2 0x74e0e9801283af 0x4a0eac1d50025) (w 0x1ee400941e783ce 0x1b263e480128d13 0x4a36cc7950025 0x1f6c00946f58f9e)) (q (w 0x1c163eb80128dfb 0x4a385c7770025 0x1f4c009470d8fbe 0x4e39980128e1f) (w 0x7da005c00b03ed 0x440fb400f801e 0x13ec1b984f08023 0x13c628184f683ef))) (q (q (w 0x259227bc22511e1 0x66450043f787ee 0x1c4e4ac86ac8e23 0x9d40f585370b21) (w 0x4a451447159332 0x1fc4228838a8e33 0x1c7634186048e37 0xc1a391c0210419)) (q (w 0x2c0ea4733804a 0xd1c1b54777801e 0x122429e86088f2b 0x24a439084898662) (w 0xdb4345868d0cfa 0x1f9414d834d0252 0x1de43fe85f50b1e 0x12541fa84c70982)))))) (q (q (q (q (q (w 0x27340c4843909c6 0x1fd438d87f113ae 0x1ee63f58a170be2 0x181a3e4c3f50b1d) (w 0x1f3e24a84c7144e 0x16023e9c0091199 0xd243ebc36d0c3e 0x167c3dc47db9132)) (q (w 0x1f7e35f81768f73 0x1ee2478c1f90609 0x4ec0b547b98be6 0x25864b0817692cb) (w 0x9d44cc4a01880a 0x122a50bc5890b22 0x22642c04a278d7e 0x1872514c40d086a))) (q (q (w 0x24cc2434a5986a6 0xd3425181290c12 0x29762db8a3e94b7 0xdb252fc29b06d9) (w 0x2792530c3490c3e 0x26142c04a638946 0x1cd444c87250836 0x17fc52481b70c12)) (q (w 0x25541ff4a4993ae 0x22642c08a658dee 0x1822533c40d0876 0x2794494871f06aa) (w 0x12542aa8a490f2e 0x2792524c4c70ef2 0x1de44b784a30c4a 0x28741b646258bfe)))) (q (q (q (w 0x1896312879692df 0x242e304890b02ed 0xee4534c3950fd1 0x29b608f816c94d7) (w 0xcc2537c2170ce5 0x2c4b949e793ce 0x1002538c00f0022 0x29ce040896192c2)) (q (w 0x258253ac00902a9 0x23ca53bc0810836 0x163c3e7829b0ba6 0x24a43fb88b50e3e) (w 0x296c24385550d8a 0xfd424a87fb14d6 0x131c3bc812907de 0x17c43fa871b0f72))) (q (q (w 0x17d43f285e90ffa 0x4cc0c98a768f9f 0x15541dc8a6694f3 0x10e421387f70fd2) (w 0x1ff42f887f50e36 0x29ac3fa4a678bd2 0x1f3c53384e294d7 0x29ee16b83008f9f)) (q (w 0x234a53ec52713ed 0xa6c4b748d3858e 0x149c2c485910aa6 0x1fdc2aa8a5a92df) (w 0x1fc42638a7d0ef2 0x29ac27187fd0fea 0x17d43f287cf14ce 0x1c6c3dc85f10bd2))))) (q (q (q (q (w 0x1ee62f987ea8e37 0x1c84303471b8e36 0x299e45a836a8f9f 0x1fea535c9330909) (w 0x2a063fc8a7f8b8a 0x22a42424a838e36 0x154c2c74a8593d6 0x2a262e487f2950f)) (q (w 0x29ac3034a8b947e 0x1012546c34d0252 0x229c1b54a8f8d5e 0x29942be4a9182ea) (w 0x18960db862494cb 0x742549c7f11389 0xb1c1804a95804a 0x2a6635086e0952f))) (q (q (w 0x2a6e2ae86a10de1 0x61254ec0950309 0x128c5464a9f836a 0x52c0a38972951b) (w 0x2a8e39086049543 0x1c62552c5550af9 0x12142cc86c50c46 0x189235ec7e50d7a)) (q (w 0x1fdc22589ed0aaa 0xe2c54984e30fd2 0x17e435e46258fe2 0x1fd43cb84a3024e) (w 0x27b431281b70ef2 0x138c38d87f90896 0x2a4c3f8838b09ce 0x16a42f146258bfe)))) (q (q (q (w 0x28fa553c3090d7b 0x18942e487f308d6 0x1fc41c5871b0ff2 0x24a424546259506) (w 0x49c1a3836b0d16 0x27b40db87790f2e 0x139c27181890896 0xee42f787e51526)) (q (w 0xc243f485eb0fea 0x18943fe85bb0bc6 0x2a2c54187f10716 0x1fe431287fd0b76) (w 0x2a0c3f8838b0e36 0x160c28d8a408c4b 0xd241b68691130a 0x12124f6c1891132))) (q (q (w 0x2aa62518a8b8252 0x178a4f6c9ed0fed 0x22d41b7830908d6 0x155444c8a290e02) (w 0x27b43f285f90fea 0x1fdc21a840d0312 0x1a5634a836e93db 0x177c184851b1132)) (q (w 0x27b43fe85bb0bc6 0x189435284350fee 0x138c20684e70312 0x2a0c3f8838b1526) (w 0x27b62cc86048c4b 0x1fac3f8844f0715 0x128c24246258c4a 0x3dc3e94a29824e)))))))) (q (q (q (q (q (q (q (w 0x412541c45d0fa7 0x2a4e0b8816d01da 0x29c2555c5c50ff1 0x7e428c4a718fe2) (w 0x132c266838a955b 0x133645a86b28997 0xdaa557c2bb14e1 0x17a45554ab18352)) (q (w 0x180a555c7fb0ffa 0x1bbc2ae4ab38aaa 0x2ade2f487fc956b 0x28f42aa85f10fe9) (w 0x29fc3fc87fb1556 0x162a51ec7f7082e 0x120a555c58f0762 0x180c38f8ab99252))) (q (q (w 0x17c43fa83b9156e 0xdba55dc7f90aa6 0x103426c858f0536 0x1b0445a86af07fe) (w 0x1fd41dc84830d8a 0x17642e88abb0be2 0x28f43fd8a7f0ff2 0x2aee1688300947b)) (q (w 0x17c43fa83b90905 0x136c36589290ff2 0x28f653f8a3d0f66 0x1fe451e849b156d) (w 0x6430d4a3d94fe 0x29fe20183ff008a 0x12be34e86c7095d 0x100c1ff80450789)))) (q (q (q (w 0x17142f987f8808b 0x1a7651e87eb0ff6 0x1b8a363c3490c09 0x243c26d4a3d8c3a) (w 0x299c36a4ab786d6 0xcc1184a678692 0x2af61d685188463 0x15f255fc0f30601)) (q (w 0x18922acc4110ab2 0x2b06271843f0872 0x1fec2e383910fe5 0x1a743f68a810e36) (w 0xdfc2948a168d3b 0x2b0e184836a9503 0x12ee25f84bb0715 0x178225fc52d138d))) (q (q (w 0xdac30383090b52 0x1b5436688b50e42 0x25be4b7840d09ba 0x25ba562c3ad138d) (w 0x624484496f8a4e 0x2b1e2fb87ea9213 0x271a54cca990a49 0x149c50b8ac9870a)) (q (w 0x32456484489597 0x2b2c1d58181030e 0x149c28c80291542 0x13c434e83fd0fe2) (w 0x1f6e0d787da9543 0x1374564c9050c11 0x602565c4ad069a 0x2b2c3bc813d0fb6))))) (q (q (q (q (w 0x2a843fb84170aaa 0x1f943fe87f50fda 0x1fac3fc8a890bf6 0x1fb43d98ac70f2e) (w 0xc1417682d88fb7 0x2b2e1058aa1860e 0x1f6e3ed85ed0fd5 0x2b360c3807b0805)) (q (w 0x16241138aaf0891 0x14c41c54aaf8b16 0x2b4623789c6959f 0x271a569c527147e) (w 0x162256ac3810a62 0x2a9c1b54ad78aca 0x29c2553c3490c0e 0x113c4e34ad9844e))) (q (q (w 0x5e256ec52715b7 0x1b1a56fc0bf0222 0x1c8434e85e30b52 0xd241b546c78df2) (w 0x22d4363830915c3 0x86454c46c78e02 0x1b1c2be8581074a 0x129425485fb0fca)) (q (w 0x1f9c3f784dd09be 0x1ff420b850b0b9a 0x146c56d42198d3a 0x86436789850afa) (w 0x2b743fb84170336 0x1fdc2aa869d0fe2 0x1a743fe87f115ba 0x1b1e1a4836c8433)))) (q (q (q (w 0x1fe454482190fe9 0x2b1c3ed87ed0fd6 0x178210cc7eb0bda 0x271a3edc5bd0632) (w 0x1b1a3f7c3810762 0x15f438088b51132 0xe1421d89c70a36 0x17ec3f787e50c4a)) (q (w 0x103456387f50aaa 0x2b0427181890fee 0x86434e87f109ce 0x1fe254cc7fd0fd6) (w 0x189425f87f30b92 0x1fac54c84b10966 0x8663f8869d0432 0x8fe30b865f047d))) (q (q (w 0x8663f585ed0431 0xc1a54cca531599 0xb0c2be4ac785a6 0x1c8436789850c06) (w 0xc642f142c38d9a 0x29c256ec5bf15b7 0x2abc2a48567146e 0x271c2f385bf070a)) (q (w 0x2b8e3f88527147e 0x2a664aa89291531 0x61407a805512e5 0x1b2c26e81891212) (w 0x126c3cb839b1532 0x24a424249098432 0x1374572c6cb1533 0x2424099819b15cf)))))) (q (q (q (q (q (w 0xe4457187f7082e 0x1ff424d869d07fa 0x17e43f287ed0432 0x177a484c7f91512) (w 0x14bc5164ae38b76 0x24262f5890895d3 0x14cc2c582270bcd 0xcc08e4aeb8ac6)) (q (w 0xe041c2862495db 0xe7400489fa95df 0x27ee1d68aef0a4e 0x1e5c3f28133148d) (w 0x10ec0d887350bf2 0x128c2718779081a 0x2bc64eb8189092a 0xfa61f483eb09c5))) (q (q (w 0xcc4579c92d0909 0x6dc3bc8797024e 0x106c2718735098e 0x160a57ac219081a) (w 0x15c05a4a6194c2 0x6fc27189f113c2 0xa6c44c843b036e 0x8cc1a48af514c2)) (q (w 0x2bc42fc85510fca 0x1ff4297839b0a26 0x1fdc4eb81890a36 0x28cc1f483fd13f6) (w 0x271c10c83ad0c4a 0x242434e8aef0fe2 0x14d40f685c28a27 0x27ec28989e1939a)))) (q (q (q (w 0xff43f889c7075a 0x17ac4848aef0d3a 0x165c37289ee8a27 0x15542be8a3b0dee) (w 0x1fcc29387f7082e 0x1fe434e851b0b92 0x86424d87f50772 0x249620689249213)) (q (w 0x9d430185910e4e 0x13722b8c5530ae2 0x1fdc20b85550586 0x1d640d48571155e) (w 0x16fc574831f14e2 0x1fcc1c083850b52 0x17244e385df0bce 0x1fe434e83fd0fe2))) (q (q (w 0x242410c849b0fea 0xb0e28987ed0ffa 0x15c61ae835f14e1 0x1fd41dc85531455) (w 0x145c18249098fee 0x183c515c5dd13f7 0x12743bc85711212 0x14bc293851b092a)) (q (w 0x15c63fc85c90fe6 0x242635689590905 0x149c3fb85711136 0xee43fc85c90fe6) (w 0x1fb410c85130fea 0xffa2b8c69d0586 0x25e2557c589081a 0xe2c22e80f501e2))))) (q (q (q (q (w 0x16f45748a710722 0x17242ef87f30b76 0x1fe43f8849d0ef2 0xb0c3f682190902) (w 0x2aba578c5710d3a 0x2ba4538856f1212 0x177c2dd838b0b7a 0x2ae4365456f8fe2)) (q (w 0x2abe20b890989ba 0x1d640d4856f0fee 0xee42f38391063e 0x1fb410c85130fea) (w 0x2bc42b8869d0586 0x2992161c7f91512 0x155452484e3081a 0x189428d85270fee))) (q (q (w 0xee43f884bf138e 0x1a7410c85130fea 0x2a243fe82c315de 0x1bdc45144bf8ff2) (w 0x103421d83ff12aa 0x1fdc31284c109c6 0x1fc428d85270a5a 0x86428987f50772)) (q (w 0x15be34e84bf0586 0x22642b8c8b70d65 0x103421d87f707fe 0x275c2718ac10312) (w 0xc241c886250982 0xee43f8856f0bce 0xb0c10c85130fea 0x1fe454484bf0d3a)))) (q (q (q (w 0xb0e1a489268433 0x86225fc9cf15ad 0x16e456d45138be2 0x163c15d87348adf) (w 0x181a451c40d0832 0xaec2c948b7932a 0x25ba524c56d132b 0x2ae437b4ac18692)) (q (w 0xee420b85550afa 0x6a426e4ab98936 0x15b436687591146 0x178c1c58959063e) (w 0x1fc42cf84510906 0x14cc298856f14e2 0x1a7410c8ab90fee 0x146c24d87f50772))) (q (q (w 0xd242fa87e49147 0x1d640d488b714e3 0x179c2d48309063e 0x126c34e82190bbe) (w 0x8642f487fd1146 0x1baa289c5130fda 0x243426f48a3921a 0x86428987b89573)) (q (w 0x16442b38ad88a27 0x29e439a47b98b12 0x6ec0de87970eb2 0x1fd426a83b90362) (w 0x17c427584e30fca 0x120438d837f0bea 0x86438d8aef0756 0x1acc2014a798a26))))))) (q (q (q (q (q (q (w 0x29e653c87ea95af 0x29e653c85f30431 0x179c2dc87b9142d 0x1fdc4e785310bbe) (w 0xdfc57787f114f2 0x1a7428982190e36 0x60a10cc2190bd2 0x1e5c3bc809d035e)) (q (w 0x144e08f81330252 0x13c234ec3951511 0x1a743fc47798bd6 0x1ee62df85e28d3b) (w 0xabe157862f0ce1 0x19c61c085bb1399 0x25ca53cc46b0715 0x832544c0990126))) (q (q (w 0xe2a56cc5330a4e 0x1a743f44af18b76 0xc7c2f3469d8432 0x2bde368858095eb) (w 0x187257cc0570815 0x19ca57dc2a70556 0x29c43044afd85ba 0x1fd42aa86cd0e42)) (q (w 0x1a8438385b095ff 0x2bfe2f88afe8e0f 0x29c42898a6b0c11 0x1ecc26e84230e6a) (w 0x17d43f282190fd2 0x1fd42aa85f30fd6 0x1ff43fb8aff0be2 0xbac23187068a27)))) (q (q (q (w 0x1ece1e7840a85d7 0xbae30482eb0c05 0x17a434e85130fd9 0xfb42c445138d3a) (w 0x1fde21489ae8feb 0xe2c2178531142d 0x19044ac8484935f 0x664535c13311ca)) (q (w 0x24c05187350f2e 0x17cc20587eb00f6 0x25cc3f289af0796 0x1fc422d85f508a2) (w 0x1fa41cb87fb0be2 0x11444d747358432 0x1fc42f887350852 0x1fb43fd82190fd2))) (q (q (w 0x1642289c5130d3a 0x17a42894735844e 0xe5450a45138d3a 0x1c523cbc2190fd2) (w 0xd24303471587da 0x1fd63fa8a168fcb 0x144a38ac715137d 0xfac4e245138f2e)) (q (w 0x1fcc10c8a688f2f 0x8f42a347f38b92 0x1fac2f9869c847b 0x1fb428987fd0936) (w 0x144c2f4869c8a27 0x1a7636885828a27 0x138a3f5c42309a6 0x144c57787ed82a6))))) (q (q (q (q (w 0x1ff63f882190fd2 0x1ff4263838d0c49 0x189610c87e90a26 0x138a3fec92d0661) (w 0x1fa4577815309aa 0xdfc31287f10432 0x144c3f987f90e36 0x18963f987f90be6)) (q (w 0x54c271838d0981 0x1fc410c87e915de 0xe2a10cc5130c4a 0x1f7c531451388de) (w 0x1f7e2f989c68c4b 0x1fc62118af709a5 0xb0a3f9c69d09bd 0x119417342c38936))) (q (q (w 0x57410b826107c6 0x12b4512426182be 0x126c48886c685cf 0x24b650e86c688cb) (w 0x176a4b9c61f136d 0xc4c55b45238a46 0x234414245db88fa 0x4ac097861a937f)) (q (w 0x28561a7836a938b 0xba43034a25861a 0x185a534c34f06d6 0x1b1a538c29d053e) (w 0x11fa577c34911f6 0x4c430c4af78216 0x130c1c54aff825a 0x2c0e2718b01898e)))) (q (q (q (w 0x2c161a1830b06d5 0x2c1e14e829f03c5 0x27c44f9822f0bcd 0x2c2e24e8a0a9613) (w 0x1192586c097052d 0xa52587c1ab0542 0x26a414c4b118566 0x6c40c149a9852e)) (q (w 0x3fc09f816a9627 0x5b4076817081ff 0x2c56013818481db 0x5da58bc1291319) (w 0x2b442ef4b19824e 0x27864f089c695a3 0xa1a58dc5530b01 0x8e446c466f8cde))) (q (q (w 0x23ec1b648d9936e 0x2c7e02d89a8963b 0x1b1a4cfc259133d 0xc12590c2ad12e6) (w 0x74414c4b23840e 0x6a43b04b2583a6 0x2ca611c8856964f 0x2cae1a381a306d9)) (q (w 0x20124d3c14b134d 0x2ca62fd85f71652 0xc02596c3910715 0x8340f6822105b2) (w 0x197c30b4b2f9542 0x2cce1f7844c9663 0xa0a59ac39510c5 0xf2c20548d191a2)))))) (q (q (q (q (q (w 0x2cbc0128aa0966f 0x2cee15086c69673 0x285e21783ad142d 0x54a59ec5270a31) (w 0x162259fc4eb0986 0x2343984b418a62 0x1fc39d4b438106 0x160a5a1cb430f3a)) (q (w 0x4ec0c04b458836 0x2d264c2857e968f 0x1bea5a5c4ad09b5 0x105c20046fb8546) (w 0x3c00586fc969b 0x2c3db4b4f90de 0x6125a8c809001e 0x1c4c2004b53814e))) (q (q (w 0x74c0e882928e27 0x2a525aac00f0016 0x2a5614a829300aa 0x2d525a8c01116a1) (w 0x11a422e4b558022 0x3c36c448f891e 0x10025abc7a50016 0x445ab46ab8d56)) (q (w 0xfc44cc4b578f4a 0x14625acc58b0b22 0x8841494b5b89e6 0x6cc54e4b5d844e) (w 0x2c7e58f829896bf 0xc1a018c031022d 0x91c4d44b6181e6 0x108c41b4b638532)))) (q (q (q (w 0x12743c84b658832 0x5143e24b678936 0x1dea5b4c8050292 0x10025b5c805093a) (w 0xee41ff4b6d92aa 0x2dc61dc840096df 0x29c04d80a10025 0x2dd6053818696e7)) (q (w 0x2a3e2418a8f0d81 0x251a5bbc205060d 0x61a5bcc08f012a 0x2cc0c34b7b804e) (w 0x1e04256884e96fb 0x275c26a4b6796ce 0x195c36e4b7f89ce 0xcf619e82989703))) (q (q (w 0x2e0e1bf838109a9 0x139a4c4cb671311 0x15543d44b679706 0x9c1048296970b) (w 0x17d42788518970f 0x11041c54b898bf2 0xacc5ab4b8b8876 0x17c427a4b8d856e)) (q (w 0x292c2f344f58aa2 0x2e3e2f185c30702 0xbfa5c8c3850891 0x26436c428b8516) (w 0x105c26e4b938126 0xa5c02b8254972b 0x8840f58b5d172f 0xaf45ab4b99844e))))) (q (q (q (q (w 0xd408b4b9b8576 0xe044e78a80973b 0x2e7e293858a9503 0x28b2579c12915e5) (w 0x14cc39a4a2d8a66 0x2e864e784e28e6b 0x2d5c56dc5bd15b5 0xbd42f04ba3945a)) (q (w 0x2e9e2e487a6974b 0x2e962de8ba50c1d 0x121a5d4c3b90f3d 0x110c1c54bab8772) (w 0x1174004839c975b 0x7fc0ef82ca975f 0x3a430c865b0cee 0xa1419683310036))) (q (q (w 0x1a2c45e867d0506 0xcc20efc23906d2 0x22f433e82850082 0xda40ef868b0083) (w 0x8e402041df8472 0x2ec611c85428083 0x55a5d9c49b0f3d 0x27c2054bb580ba)) (q (w 0xd7c3074bb7886a 0xec429c4bb98996 0x2d865b081809777 0xbcc2d180f705b1) (w 0xe041c2844a977b 0x2b444e384e3177f 0x2f0e1dc88889783 0xa4a5e2c2f305fd)))) (q (q (q (w 0x10342714bc780ae 0x2f1e5e382969793 0x17145e5c5f10f59 0x5240a28946979b) (w 0xdfc50b4bcf830e 0x2f460d28464942f 0x195c327800303fd 0x85429286dd0dbe)) (q (w 0x6ac3d0400389fa 0x137a476c8ed0e62 0x6944894bd3882e 0x3d42474913868e) (w 0x15de2838576891f 0x2a22525c5051495 0x2745c94a89813e 0x292621e8a489727))) (q (q (w 0x1dda07fc35901fd 0xe0c56a47778022 0x19c61c4867095ab 0x1c1a565c0091595) (w 0x7cc5dc47078a02 0x1f7e2f687de9773 0x2b922edc1a90bb5 0x9bc2ba4bd58252)) (q (w 0x2d464048b508aeb 0x22da5ebc2051541 0x15242784bd986aa 0x2f6e13388ca8a93) (w 0x136a53ac00714e9 0x10643a74bdd921a 0x9bc12a4bdf907a 0x26625f0c293178e))))))))) (q (q (q (q (q (q (q (q (w 0xee452d4be386fe 0x1414283858a97cb 0xbbe177830097cf 0x26d25f1cbe30a6d) (w 0x2fae3668be98e42 0x2a525f6c2d7060d 0x153c2784a9580b6 0x146455e85388a9f)) (q (w 0x2fc655f818097df 0xe14234844b09c5 0x1f405f4bf38702 0x28f651e852480fb) (w 0x2fd6182820503a1 0x2fde39f841b1059 0x1b625fcc09b11dd 0xc025fdc0ab014a))) (q (q (w 0x2ffe2f08bfd85e6 0x254a600c0111649 0x122a601cbf5157e 0xee42a34c058772) (w 0x30261238292980f 0x35a605c3b50071 0x18ac05f4c0d813e 0x303e25187868c57)) (q (w 0x2c007801103ad 0xb343bb4c118a06 0x305600881d09827 0x20e22e1c46b0b85) (w 0x213260bc74b0836 0x1a1260cc78f0946 0x11bc4f0464d8c9a 0x48c090861a8d0b)))) (q (q (q (w 0x2fae5f58b948243 0x26da60dc10b0c35 0xa52309c9b50c26 0xb3419f4c1d8572) (w 0x4fc19f4c1f86b2 0x308e57d86a29843 0xc12612c5f909e1 0xec42f34c27804a)) (q (w 0x30ae0a08c1e9853 0x304a5f1cbe316b1 0x30b618083050406 0x1eb4617c5f10f51) (w 0xc6418e8c109863 0x3c00887569867 0x30d63b3800b0ece 0x30de008800b03a5))) (q (q (w 0x44007800b0f79 0x4943c04c399062 0x30f60bb88e51877 0x30fe41683b9107d) (w 0xa4a61dc1331875 0x20c41c4c418466 0x4400587c49887 0x4cc3ba4c45801e)) (q (w 0x237c4724c478252 0x3c0094c49850a 0x31164298c449897 0x3c008800b0de9) (w 0x445a74c4d90c6 0xa143368400969f 0x313e03f8c488cdb 0xdb2628c08d0809))))) (q (q (q (q (w 0x8542924c538546 0x2344164c558a1e 0x316604688fe98af 0x316e150807f12e1) (w 0xb2c2d886790e11 0x31401b45b185c6 0x14142ef40c58766 0x287447946798a12)) (q (w 0x23ce0f889c28e13 0xc1a4e1c7fd090d 0xc340ef47cb8f96 0x28762e285c70686) (w 0x5da62ec49502d9 0x31860998c5f80fe 0x1a82627c239189d 0xd3c52c4c63894a))) (q (q (w 0x3196021824094b3 0x319e25484a50d45 0x31961418c65050d 0x318a50dc4791435) (w 0x6c0ff4c638952 0x137a634c283050a 0x15f620f857d074a 0x12a425284170781)) (q (w 0x26d44db857d0936 0x1a4c3908985121a 0x15541b6868d0d22 0x31ae1db8a4c8783) (w 0x31b630b865718d1 0x60a637c07b1349 0xf942af4c718136 0x31ce12782948abf)))) (q (q (q (w 0x13724bac09112e9 0x29414a4c758936 0x31e630d8c6698ef 0xa5a551caa30d19) (w 0x274a63dc0ab040a 0x17645ee4c7d8272 0x1c9e30388b70e4e 0x1c9c2e985d1156d)) (q (w 0x2ade1e6840a8e4f 0x4bc3084bdd8126 0x178629385e098ff 0x2d6255ac64b1569) (w 0x163a5accb9f04de 0x11142c84c81888a 0x139c2618b8a9907 0xab45a24c8589d6))) (q (q (w 0x322614d8294990f 0x31d2645ca5d139d 0x2e2c2754c8d8846 0x641d08698991f) (w 0xf8c01e846701c2 0x5d426d84dd0c0e 0x1c7c0af815d02ee 0x19f431d8621121a)) (q (w 0x494256832f0d02 0x1074611403d869a 0x1cac35f89e487c7 0x18ee24e8a8a88cf) (w 0x244a34cc125065d 0x2ccc2054c91893a 0x4ac63f4b339142 0x324e2b4838a98ff)))))) (q (q (q (q (q (w 0xa1a64ac5bb0fed 0x21430c4c978536 0x158c2c74c998112 0x6dc22284e89937) (w 0x327e26084e6993b 0x270a650c8df0509 0x318c5834ca38772 0x329e1dc8a4c994b)) (q (w 0x11fa328c37d0ca1 0x1512654c64f0d72 0x8e42aa80410782 0xa8c1b6868b0dca) (w 0x15b456740418692 0x2eb21e0c58f0b22 0x2eb61e08acf887a 0x2a6c655c2390659))) (q (q (w 0x118c38381e105c6 0x1c84304860707c2 0x1a2c34683a10cfa 0xd241b684650586) (w 0x3a457e42e38936 0x362231c331065a 0x146c4804afd80e6 0x32be5568282995b)) (q (w 0x32c62f182f3171d 0x1a2c33e8a97065d 0x28e254bc13306da 0xee43364a39845a) (w 0x14a422185909967 0x32d62eb857e8a53 0x32de18f852d0bcd 0x239265cc3091645)))) (q (q (q (w 0x8041824cbb811a 0x32be11c8cae997b 0x13aa65fc1bf09cd 0xcc2660c4c3139e) (w 0x19fe11c88e90cfe 0x330e15080830509 0x331644a849b1099 0x331e0bc88df0511)) (q (w 0x2692664c2970431 0x19341ab4ccb8542 0x235e05288d68c9b 0x181a666c05102dd) (w 0xd543bf4ccf8936 0x334e1ea838a99a3 0x2e7a66ac5a90f9d 0xa6266bc27904e2))) (q (q (w 0x105c3a44cd98156 0x32ca5b2cb650e76 0xaf42c84cb38106 0xa5266dc4370a66) (w 0x337e1218cdd8562 0xa5a670c08d02f1 0x1dba671c2b50402 0x30da672c7710b8a)) (q (w 0xc842f14c37801e 0x46a674c5bd19cf 0x163a191c0330646 0x187c2bf4ceb8ad6) (w 0x43430a86328c3f 0xaec15e877699db 0x2d3e4378b4e99df 0x33c615080831349))))) (q (q (q (q (w 0x160a517c2a3145d 0x33ce34889851392 0x1bd267ac1d105fd 0x2e9c3d64cf78b92) (w 0x33ee2e4885499f3 0x33f651786d11729 0x284a67fc3b91401 0x2e52509cb950da2)) (q (w 0x281a680c4170d3a 0x126c39e4d038772 0xfbc2244d058e9e 0x2ece5d987b09a0f) (w 0x34263c58355111d 0x342e3c581271091 0x243e5ca890f11b5 0x129e25584a70d45))) (q (q (w 0x25ba686c4311631 0x10645874d0f86aa 0x20ac094877e9a23 0x345610183049a27) (w 0x7e468bc3090609 0xcc268cc28706de 0x149c2f342818502 0x184410d86169a37)) (q (w 0x2bf615d8afc8437 0x1d3268ec07302d9 0x34863a58d1f8b8a 0x312e00580111895) (w 0x5a257ec43715f9 0x16ec2f14d2380ea 0x34761af8d1c9a4b 0x3b61fd80ed1769)))) (q (q (q (w 0x33d2693c2a1189d 0x26b44434cf583aa 0x34ae003839c9a53 0x2bb2696c5c51071) (w 0x18cc0864aed8636 0x34be24d87268c67 0x34c60e581c90511 0x90255dc3171575)) (q (w 0xb6c5834d338772 0x34de17486049a6b 0x217269cc06701a9 0x3b40b64d3b8b8a) (w 0x6940d5872e81db 0xc842dc85e29a7b 0x20d42aa88369a7f 0x2c008870a9a83))) (q (q (w 0x171c3d34d43801e 0x4e40be4d458f5e 0x2c008870482fb 0x20644654d47801e) (w 0x1c8a6a4c8410f7e 0x126c42342238446 0x9dc0b447239112 0x8e4199427786c2)) (q (w 0x352e2b48a568667 0x122a6a6c6311281 0x30da1dfc131077e 0x34343624d4f84d2) (w 0x1e74630873a9aa3 0x204c11c88869aa7 0x12744908b189aab 0x1ebc092898c9aaf))))))) (q (q (q (q (q (q (w 0x263640988950f1e 0x32e06780cb07f5 0x33e40782391105 0x1d1c3a788d90e91) (w 0x354453148d98e6e 0x200404687989aa3 0x356e2e488789ab3 0x1d4a6aec71f1369)) (q (w 0x1f026afc19b0352 0x3586008800f0016 0x35826a3c86b1a8d 0x18b456f4d619086) (w 0x1d0c6254adf8862 0x2254256878e9897 0x359613d80d69ac7 0x1e4441e808d1631))) (q (q (w 0x20ac041873c9acf 0x35a415282869ad3 0x20f26b4c8490e7a 0x6843c54d6b9a82) (w 0x350430441a18eda 0x1afc5d54d6d907a 0x11c408246bf82ee 0x213a238c16702da)) (q (w 0x133a6b7c8150266 0x1a406b4d7187de 0x17142e3887c80d3 0x26364c688869ae7) (w 0x1d2a6bac5c91121 0x20aa6bbc8390832 0x1e3a6a9c8011aa6 0x1f744388895007a)))) (q (q (q (w 0x212201ec813104e 0x222a6bcc80f11ca 0x8e44444d7b8b8a 0x82c4a34d7d902a) (w 0xa45974d7f9542 0x360e3e98d819542 0x21fa6c2c7d3165d 0x22326bacd731aea)) (q (w 0x17144464d7b9af6 0x34b6696883a9b0f 0x222c6c4c5c910f5 0x36362e488389b17) (w 0x10645b64d8f9066 0x17244404b6d8d96 0x3c0058c149b23 0x3564099882a982b))) (q (q (w 0x364e0bc8175011a 0x17025b5cb6b1005 0x49c4014d9588d6 0x245c37b4d978ef6) (w 0x366e014820c9b33 0x1faa6cec423136d 0x8a428c47eb854a 0x23e41424d9f8406)) (q (w 0x350e3c28d4291f3 0x21226d0c5c710c5 0x309c67a4da3936a 0x6040c28139184f) (w 0x52c0c14da594f6 0x82c1824183811e 0x2de40c24da799ea 0x21142e3884c9b53))))) (q (q (q (q (w 0x15407a89469b57 0x36be0a381809b5b 0x34c06c83b30071 0xe5407a8b7c81a7) (w 0x6126d8cacb1afe 0x20ea6d6c1811b5a 0x1d2a6d9c74d0106 0x28c0c34c439886)) (q (w 0x8be1178c0a9b6b 0x2fea00fc01f0189 0x19e43ef40c5815a 0x2a061c18a808fbf) (w 0x12fa5fdc1af18f9 0xc645ff44bf870e 0x25f65f3897c97ff 0xbba3f7c3830fdd))) (q (q (w 0x13f451e42ef85ea 0x8fe0e5823e947b 0x2ad254dc4ff1535 0x13fc2af4ab589fe) (w 0x302e0dc8c848abf 0x287262dc19718b5 0x7cc1e04a1d83b6 0x2eb60f98bac8783)) (q (w 0x32c25c7c981171d 0x64c56f49819302 0x1c261a4870895bf 0xb9a5d6c2bb1759) (w 0x6446ab42e7834a 0x31f620c84008323 0x2f3a5c8c3811721 0x30da658c17b0052)))) (q (q (q (w 0x4a45854d5784de 0x1d342e387449617 0x1545f88c269b6f 0x215a613c181030a) (w 0x2fc46d34db98aaa 0x36ee09487909b4f 0x36f640184a30ef5 0x2c620c9c1930e5d)) (q (w 0x212c3c6807f031a 0x1d4a0c6c7ad0e96 0x62c0c94a05940a 0x4a4422418b940a) (w 0x8044a541938f0e 0x36fe16981d49297 0x25f26e0c20717dd 0x171c440497d97c6))) (q (q (w 0x370e5f9845c97c7 0x232e290851f1195 0x102a01ec03d10b9 0x1a626e2c4f5051a) (w 0x26745c54699869a 0x371e4eb8b2c933b 0x19cc32c800103fd 0x2ec2000c1cd0c5e)) (q (w 0x84400084fb09fe 0xcc4144825f05be 0x131411c88e90666 0x1904322892f1362) (w 0x23ac3d440018266 0x1c603883fa839b 0x28143ba819d0e61 0x2e5c149418b8316)))))) (q (q (q (q (q (w 0x2e544958baa833b 0x1e7a108c129093a 0x32ea12fcc471876 0x239216fc08d0002) (w 0x2f1a27dcc8d1186 0x24463948c38402 0xa5413680d291d7 0x24ae151828281a7)) (q (w 0x602502c1ab16e5 0x24dc5b04b97835e 0xb4c466493797e2 0x31ce2fa8d749763) (w 0x13d420582750af1 0x93c1e780a5052a 0x126c2f988448af3 0x1da41a485db1b93))) (q (q (w 0x35d447185c71102 0x28140c245db98e6 0x6cc4644a058312 0x283604d8a0c9b97) (w 0x2a826e6c3491021 0x21126e7c30701ee 0x10416188790bee 0x171c40f88611102)) (q (w 0x1bd26e8c2a311c6 0x1d143d3893717f6 0x6ac0cd85c70f0e 0x8646e88189034a) (w 0x37243934dd198e6 0x372647183490b8e 0x171c3a28a0d0f4d 0x2f8a6e9c1ab0336)))) (q (q (q (w 0x35d46e88dd31b92 0x176e44e85db18e6 0x155439384d91475 0xd2442288790936) (w 0x238c2e385d10baa 0x176c22b85f117c6 0x136644e8c731aea 0x176e0a2813b0e15)) (q (w 0x236a44ec8d106d9 0x24c3d948d1916a 0x1b542eb88d08f67 0x234615184df0fe6) (w 0x17542ec86fb0b05 0x17a46b946fb8546 0xd7400844d989b2 0xd42658d1d02d6))) (q (q (w 0x251a51dc0fd0066 0x175c2c14d1d828e 0x66c3ba4dc986de 0x66c3ce4dd1834a) (w 0x37561d5839c9ba7 0x171c6ebc19b0f4d 0x376e0cd86d89bb3 0x221a6eecdd1027e)) (q (w 0x1046ba8ddf8be2 0x37864388827112a 0x19f43d98d290661 0x105c345874d1076) (w 0x244c1b6840d0846 0xa8c1a3849d0252 0x247a6f1c8130ff6 0x17a46ba491f8a1e))))) (q (q (q (q (w 0x1fec4098de11bcb 0xb1c4664de1911a 0x13646398de09bcf 0x34de69b836a9bc3) (w 0xe2c49483cb1441 0x21cc228838d090a 0x213440987af0266 0xd141a188ca9443)) (q (w 0x232e4c2836d0b06 0x126c6f4c5e91129 0x2940c38deb9442 0x21346ba8c731bc2) (w 0x2b945ca4ded89b2 0x184127888695cb 0x19c24583b70772 0x1c44365874d1252))) (q (q (w 0x1912388c83b09be 0x232e452868b1196 0x308e23d8b051845 0x1dc40dc8dd501b1) (w 0xab43a680671846 0x229434588cb0536 0x21fc43888270fba 0x11fa611c83b082e)) (q (w 0x1a8c35c861b0212 0x22c1ce839f0c9e 0x1c4461188af11ca 0xec43888270fba) (w 0x1e3c24b8499082e 0x20ec0998ae5093a 0x37844a687af1bda 0x21344468c731026)))) (q (q (q (w 0xab446546b989b2 0x1ec04888e50e9a 0x2b9424c84970d72 0x37b441d84170266) (w 0x21c441387dd109a 0x31cc409887f111a 0x13646f0894d0f5e 0x35d235ccd750be6)) (q (w 0x1ae4388c70d08b6 0x2b9441d46b989b2 0xa5414d891290ff 0x84441d89bd081a) (w 0x17409c878f1bc6 0x176409805b00aa 0x221c02e8a2110fd 0x31cc4268d7500aa))) (q (q (w 0x136444686b9023e 0x225202ecd750be2 0x213402e849b1bca 0x17cc6ba405d89b2) (w 0x1c3202ec05d10ff 0x136435c805d01ea 0x265c5fd870c80bb 0x66c3c7874d0f5e)) (q (w 0x1740c481a50356 0xe041ce405d89b2 0x154c2a244d988ba 0x17c57c46b98466) (w 0x232e0488c1c915f 0x2202572c5c71089 0xd243934af98bd2 0x2be46f0c49b1847)))))))) (q (q (q (q (q (q (q (w 0x35d463988e30b8e 0x230e15b88c295f3 0x251a6f1c5f11ae9 0xa4a6f2cd7508b6) (w 0x2b926f6c2b70402 0x28946524af995f2 0x102c22787f6994b 0x37c607b83009bdf)) (q (w 0x2be26f9c0a51bdd 0x52c68e4af990fe 0x6ac0d4872c9a3b 0x37de0c481809beb) (w 0x37e60a481a50bb5 0x6246fdc0550309 0x37440a08ddc9bfb 0x2be46fb8dd89bbb))) (q (q (w 0x37f449b89469bff 0x158c27a4dfd8312 0x37fc6fe8dd89c03 0x26c69e4dfd95f2) (w 0x6245028137030a 0x37f457c8dff1bb2 0x2be60cd87a4940b 0x17d440982e31bd1)) (q (w 0x1d341508d750b2a 0x21c4413805d0af6 0x28143fd884d1bee 0x37f604781869bb3) (w 0x2534502870d1bb2 0x37926ecca050e1a 0x21fc6ec8de5801a 0x2f7621b8bdc90ff)))) (q (q (q (w 0x8cc44a83cf1c01 0x313c47c82e3110e 0x209c2bd807f0542 0x1ebc099819b10e2) (w 0x1d340498dea85c7 0x16543d7819b05c6 0x221a171c813109a 0xf3e4098133180a)) (q (w 0x32ec32089590be2 0x17d440982e31076 0x1ebc0cd805d109a 0x28143fd870d10fe) (w 0xb8e6ba85f31aea 0x1ebc0cd80a51441 0x1cac465874c9443 0x1b144e184310466))) (q (q (w 0x377c0998bab0772 0x213424d8a211076 0x22541a487af0336 0x17450288130bd2) (w 0xb8c6ba85f50be6 0xb8e43f8a050e1a 0x1a041b588d3065d 0x3794171487f8d26)) (q (w 0x234e1638caa85c7 0x26a610280ab1351 0x2c92502c33b060d 0x16dc4e64a21815a) (w 0x377e082816e9bb3 0x45a6f2c45102a5 0x1fbc2254deb88da 0x1c5428287f49bff))))) (q (q (q (q (w 0x1a615d80688e2b 0x380628285070b11 0x199a178c2f10605 0x15fa181c8db0546) (w 0x145c18346678546 0x28e468a4e038b4a 0x310614d8c409a2b 0x2732702c2ad0d29)) (q (w 0x106c59046858d0a 0x38260d1872c9c0f 0x1cba705c48f0301 0x1d42706c19f034e) (w 0xab43094e099c12 0x2fa65f4868c8c27 0x22da707c3551369 0x179c2ef83090b52))) (q (q (w 0x203c70788149c23 0x139a707c77b101a 0x21ac1c54e139602 0x385e07881049c2b) (w 0x45c08e82f7020d 0x17a470189f6820f 0x12146b44e198be2 0xdbc34588bd1252)) (q (w 0xc1c10c830903f2 0x38644f189670602 0x13541c385a5092a 0x8624f1c5e908d2) (w 0x278c1ce4d6992ce 0x116c0aa800700b6 0x6c40db817b1706 0x17d42f484eb0312)))) (q (q (q (w 0x114c0aa417b823e 0x9c33549e396fe 0x130c09b83ab030a 0x278e1f784e113c6) (w 0x382270cc3491385 0x37ec4f14e099c1a 0x5ec27085f50bd2 0x213c6be8cb282f7)) (q (w 0x278e444874f107a 0x222441e8bab109d 0x116c5bd89469967 0x36ec4274dfb82f6) (w 0x7e44d989909b77 0xc0418389f70612 0x1c6c26a83871c06 0x11a42d2839d00f6))) (q (q (w 0x1c2f88187129a 0x6242f48b8313b6 0x368c423471b89c2 0x37ec0bd871a9b47) (w 0x19b238dc17b0302 0x368a336c3b90472 0x25646598dfb890a 0x6c40c04e0d8e42)) (q (w 0x5ee0bd871b1c37 0x2f9238dcbe10b1d 0x1ea43ba87ab0aaa 0x38325f2c79f0f3a) (w 0x30ec61e864112d2 0xfdc26a4e1d97ca 0x1c7c6fd4e1f8466 0xcc4340867d0d86)))))) (q (q (q (q (q (w 0xc1a6fdc4691c3e 0xc1a70fc5a509ee 0x251c710c5a50052 0x29f41ce4e2388b6) (w 0x17c42f48e01000e 0x27dc70f8e2589c2 0x17a45c185f11c02 0x37ea713ce2309c2)) (q (w 0x12544b48e1d00f6 0x2f9461d85f50bd2 0x2f960c48e230be2 0x8642d2893b0739) (w 0x32cc36284311ace 0x2f943d8884f1b76 0x125471180071c4e 0x17a45c1817b0be2))) (q (q (w 0x38843db4be58312 0x17a44fb8e1f1c4a 0x202422d84e10be2 0x24a438f8e0f0bea) (w 0x2004406877b13ca 0x12545f287991006 0x2e0c0bd85f50be2 0x63c39749e58bd2)) (q (w 0x11a45bf4b83832e 0x1cc24f2c5e913ca 0x1e743d487ab1c0e 0x2f96099848496ff) (w 0x6240de8a770e9d 0x359e040874e9967 0x13ac2068b8b0802 0x121c36086af1966)))) (q (q (q (w 0x213c44783b90266 0x21dc3d88889107a 0x20ec2e388329967 0x27dc1d68b009b77) (w 0x1c4c5d54dfb9c02 0x1d0c09983b90102 0x210c41887a510ce 0x37ec20689cf088a)) (q (w 0x1d0a6fdc4c3092a 0x385441888671c0e 0xc4c3844e0f9606 0x1cec41d875f055a) (w 0x26d2384cd41106e 0x1cac3a387490692 0x1b1449484310e3e 0x212270ac13317ca))) (q (q (w 0x3854423873d1c0e 0xeb42ef4e078e12 0x2dfc7078e070b3e 0x62427081bb037a) (w 0x37ec26384c3092a 0x17a42f8817b13ca 0x1e941d58b0096ff 0x112e1d5844a9c0f)) (q (w 0x2eac49483491ab9 0x20c4433886b0266 0x381c2258b8b1086 0x130c24a8b7f09d6) (w 0x5ec4f28dfb098e 0x37ec65985e90be2 0x5ec2f885e9092a 0x238a263c9e50986))))) (q (q (q (q (w 0x273c54089f70a62 0x2dfe4048b010986 0x106c355c6ab136d 0x6f439b82ad0102) (w 0x32cc1d584ea9967 0x2c041dc8b7f101e 0x200c400880d102a 0x279426388090f32)) (q (w 0x17d42f885e902f6 0x1d1c20c846482f7 0x9c1ce44c790ae 0x2e446b849e5830e) (w 0x4e401481d096ff 0x133a659c9e5060e 0x37ee1f78d7188d2 0x24d2703c95516dd))) (q (q (w 0x383e5fd8b1508b6 0x387c53e85310739 0x38044fb8e23000e 0x17c42f4817b16fe) (w 0x2dfe6e9882c94fb 0x2eb26e9c19b10ad 0x14cc2b7800f08d2 0x38044fb8e231c3e)) (q (w 0x37ec53e85f10bd2 0x2c8253ec17b0bd2 0x37ee42c873f17ee 0x2d94521ce071485) (w 0xab42634dfb9bf6 0x131e6fd88830e8e 0x1cf44248b651641 0x131e263883f108e)))) (q (q (q (w 0x37ee41681ab0e75 0x1cfc1a48bf70c25 0x1d22309c85910ae 0x1c7c1a481ab136a) (w 0x38760d5873c9c2b 0x1d1a70ace071c29 0x2d9470e8e150356 0x3572309cdfb0c26)) (q (w 0x105c1a48d5d9c0e 0x1f0438287c50e1e 0x2c543098bfb0f7a 0x177c38446138312) (w 0x2fec7018993098e 0xa40e88cb30272 0x167c267830706fe 0x116c30984690b4a))) (q (q (w 0x29f426885f1092a 0x19ca263c17b0bd2 0xa9c16ec2dd01ce 0xdac456832f042e) (w 0x22d421886230d8e 0x4cc1a48d6d0e52 0x1e7441788371056 0x293449989b48c27)) (q (w 0x215c61f87a10692 0x21fa339c859107e 0x29341a487098d86 0x290c20b87ab0266) (w 0xd2456447bd8772 0x1ef44248b950aaa 0x2e5470686cc8f7b 0x211c44181330692))))))) (q (q (q (q (q (q (w 0x165430987bd0f52 0x184e2f886730bd2 0x66c3d584171ab9 0x66c3cf47bd8692) (w 0x32ce6e987a89593 0x184c5bf8ac90f7a 0x17c424a84c70ce6 0x1ec2263c17b14fa)) (q (w 0x6ac0cd874f1c1e 0x223c20b8a430312 0x217c444883d109e 0x13442f88495098e) (w 0x131e53e85e902f6 0x26d2309c1390301 0x1bdc38f89b706ca 0x203c20b8a431c0e))) (q (q (w 0x2004406881514fa 0x5ec26388051006 0x17d42f885e9092a 0xd964548baa82f7) (w 0x131e3cf818f0f01 0x270a339c1950ea1 0x1ef61dc8129069a 0x1eaa53ec3491b45)) (q (w 0x862653c849194e 0x23544434d5d8566 0x368e11c87bc91ab 0x374e11c834919e1) (w 0x1372701c23919e1 0x10640418b6d96da 0x16e62dc8a3e9c0f 0x37d43b181a70e7d)))) (q (q (q (w 0x221c6948ca29beb 0x1d3c15089e29947 0x20fa4f1c32717be 0x229465d4ac99592) (w 0x1caa706c2190d16 0x1f22707c4191242 0x23410c47c987de 0x4cc3fe8be49c2b)) (q (w 0x387615687448ffb 0x2eaa70fc6791399 0x1eaa499c9b51266 0x9c5224b85970a) (w 0x66c5188a4c948b 0x38865bb8218949b 0x21ca339c18f0ce5 0x36e442c4da19b42))) (q (q (w 0x388e4cb8da89b73 0x389641584171091 0x27ba653cca71105 0x32ec3d04e278772) (w 0x171c3c74e29907e 0x13aa715c96b068e 0x552716c441037e 0x21fa695c9e51a56)) (q (w 0xd1c4e14e2f868e 0x1bec4684e318252 0x20ac31d877e9c67 0x1e0c0c787a09c6b) (w 0x66c4594dd19ba2 0xae414b4e379a8a 0x38ee07e81169c73 0x27e2715c3271c55))))) (q (q (q (q (w 0x49c23349f98472 0x1d4c0cf877488cf 0x334441e46738ce6 0x38f60c7879099a3) (w 0x314a66accd50d19 0x342c3124e3f9246 0x2c32312c8830f56 0xaf45a842098412)) (q (w 0x7142384b0d8576 0x390e09d89929c83 0x220a722cbfb0ead 0x35042a14e47882e) (w 0x391a724c83d106a 0x391e20284030772 0x1ec43d48e270f55 0x36e66dc885e9c97))) (q (q (w 0x74a71fce3f1369 0xe242674e4d8496 0x11bc70f44cf870e 0xa8c6ac828488df) (w 0x39460db84ea9c9f 0x68c39844418882 0x66c3d74e538eea 0xee45474e5590ba)) (q (w 0x2ea65d487a89caf 0x1c4e1dc87130905 0x394a561cac31285 0x11a45d74b839706) (w 0xe445804e5382f6 0xf601e87ae9cb3 0xc1c18482c71335 0x122a4cdc2071646)))) (q (q (q (w 0x212c41c83b9024e 0x397630585de9cb7 0x10342718e53075a 0x397e41c884b16de) (w 0x307415c86b90b1d 0x13745ca840d1116 0x216a35cc3b9093a 0x1d2c10c86b91cbe)) (q (w 0x2c64395807b011a 0x10c435784bd0d96 0x396c36286c11252 0x212c093818f1aea) (w 0x89c5a746b99072 0x397e4dd8e529cb7 0x21bc2718ad515a6 0x183c1ae8b4e9cc3))) (q (q (w 0x277e4ef85851772 0x20c731c2950431 0x4a433f4e6580f6 0x399e3c6881112da) (w 0x138a734c0290609 0x1f2426a4e6b9376 0x2040bc44d59742 0x16041338a3c9cdb)) (q (w 0x17b44494e6f8b06 0x12742568e719096 0x39d61aa86069ce7 0x224a73bc24304f9) (w 0x11a46e34e798bde 0xbe42e14dc789ce 0x5a273dca3f1a36 0xeac2604e7d80ce)))))) (q (q (q (q (q (w 0x39fe43784e709d6 0x60407a80550df9 0x21bc72c4e81830a 0x11dc23d86a29d07) (w 0x3a1e2f788109d0b 0x6bc5074e899126 0x12b424d878d1096 0x105c728885a941f)) (q (w 0x394641c840d182e 0x2d3c4e7856b14ad 0x1f6c51f8a2d0b76 0x3a2e43785271cf6) (w 0x21bc2718b410981 0x256c18c8b4f0ad6 0x34ac0e04b41945a 0x17b422989df0bde))) (q (q (w 0x10fc4e784e10b76 0xc7c5a08433088a 0x3a2c4378e7f12b6 0x23944538ae0887f) (w 0xaa411f854489c3 0x263c1df8601069e 0x25644d8836b06de 0x100435986ad116a)) (q (w 0x20427083b90e26 0x8fc2fc8884847f 0x21b404084e11022 0x34ac6588a04847f) (w 0x8fc3d681b113ca 0xc2418c8b4f04ae 0x139c42585e30312 0x11a4227845308d6)))) (q (q (q (w 0x11144e788390e96 0x28b4437840d0866 0x3a2c21f8ad51126 0x11a44de8a82847f) (w 0x1ec68642a98f2e 0x1e5c514840b0d8a 0x1e3442582a90f5a 0x13ac58189bb0312)) (q (w 0x2b5411f8e6109c6 0x21bc745843f1126 0xaa625a84e2847f 0x10b40a9846b1399) (w 0x10b61ca823f10de 0x10fe43784c10d09 0xe5421684e3071a 0x146c34a442d847e))) (q (q (w 0x1c4e2f185df0612 0x229e1848b230431 0x212c4adc5fb1021 0x277e73c896c937b) (w 0xdaa502c78d06aa 0x191a541cc53114e 0xdbc133821305ca 0x1a2c2bf828706da)) (q (w 0x19144528985098a 0x3a0c3c646478546 0x2d060c4818f09ce 0x13ac4eb899d1bfd) (w 0x8fc216886f1cfe 0xd44187861c93af 0xd46481897105ca 0x186c500804b11f1))))) (q (q (q (q (w 0xd4408581090242 0x191c0c6404b811a 0x6fc2f389bb0a36 0x12c3b78cb7063e) (w 0x21b44378e830f1a 0x20e404687d9104a 0x8fc44582a3085a 0x2d0428585cd0d3e)) (q (w 0x46a1a8c9d70f5a 0xdc5df851705e2 0x32dc18f81bf0bce 0x21b43c6804b0ede) (w 0x10b441c87d9104a 0x1a7c11f888b0546 0x2ba41cd850b0b9a 0x138c4eb87ad1682))) (q (q (w 0x9641b642f186a2 0x22d449c861d18d2 0x1a54380830b061e 0x191e32e82a3190e) (w 0x1a2c084895514fd 0x179c184836f18b6 0x1dbc3a586470a36 0x103417881bb037a)) (q (w 0x2d044eb835109c6 0x209443682a30d3e 0x8fc44585cd0fb2 0x142c21688390f5a) (w 0x24043bc8bc085e3 0x146c65c869486a3 0x222c4378c1706a2 0xbc410c842d047e)))) (q (q (q (w 0x1de607b83068c8f 0x2d3a4ebcbc70dfa 0x191c59182b10632 0xe6c57489d70536) (w 0x191e1788219040e 0x280618c8bc50bc5 0x1dbc53fc31f1645 0xbc410c8647032a)) (q (w 0x292c18242f18f5a 0x10fa323c5e71852 0x191c2718b41875a 0x191e178823f0bce) (w 0x2d0611f82f11681 0x2d042ef860b15a1 0x25441b74b4190de 0x2e2c3a58081055a))) (q (q (w 0x10341d589cd08d6 0x1dbc0ca8b4109c6 0xbc43238309063e 0x21bc3d6842d1072) (w 0x2a82178c23f1116 0x3d4014845d029a 0x11ac0a989e5073a 0x8fc43783ab139a)) (q (w 0xc242b8442d85e2 0x20e42f382ad159a 0xe341d6874b182e 0x10fc2478189036e) (w 0x222c21684e309d6 0x1a52216c2f1047e 0x10fe28d85171a2e 0x1fe41b78c4312a1)))))))))) (q (q (q (q (q (w 0x10fc2f383510612 0x20e4728874b055a 0x371c1ca8189036e 0xbc411f888b10de) (w 0x69c3b7423f885a 0xab4184831f0d2a 0x1fe4621866e85e3 0xbc41828b2303f2)) (q (w 0xbc660b874b055a 0x81c3fc8c43050d 0x310c201435183f2 0x305c34589551072) (w 0x8fc1ca8d74885b 0x14642a4858a887f 0x2d742a78900891f 0x123c445842d0432))) (q (q (w 0x10fc6ba822d044e 0x139a2a4c23f060a 0x6122b8c1b51c16 0x1fe40db891500f6) (w 0x35d40fc820706a2 0x36a221fc43f047e 0xc92323c1b716c2 0x191c18282ed0a92)) (q (w 0x1a2c45e843f060e 0x15c43b7831306de 0x2de221fc23f1122 0x6043a5878d026e) (w 0x6240d3819f030a 0x10fe2b8876f087e 0x23cc176852b16a9 0x2c8c2b88307091e)))) (q (q (q (w 0xa844458219040e 0x8fc6ba886f055a 0x2a74740448f8536 0x123e247874b036e) (w 0x1bf22a4c0091b59 0x60402a8549004e 0xd5473c4571830a 0x15c40d88a048c8f)) (q (w 0x1e3221fc48f087e 0x83c0ff448f8c8e 0xc1c32d88f31826 0x11c0fc8619060a) (w 0x22f40bb8287050a 0x1a2c084810b114a 0x1fc150836f18b6 0x252c2784571832e))) (q (q (w 0x23cc60982271472 0x8641038b23060e 0x21bc3b783130ae2 0x142c44887d9104a) (w 0x10fc3d6823f1aea 0xacc29c8b888ae3 0x275c18b831b169e 0xe441cd82071646)) (q (w 0x63229cc23f1aea 0xdb434588a50bf6 0x123c29c87f90542 0x34840cb85710376) (w 0x123e21f87ad047e 0x1cac29cc62110fd 0x25b41ca81251072 0x65c6ba81bb0f1a))))) (q (q (q (q (w 0x204421f87ad047e 0x17ac479819c8ae3 0x8644498b23040e 0xdbc4c78ae10536) (w 0x65c6ba88a50d16 0xc4c408843f0f5a 0x188611f88910ede 0x2212323c2071b9d)) (q (w 0x22f4474894b8bee 0x31844c7884b0d16 0x191c3fc807f0542 0x10fc3d681971aea) (w 0x22443b783131022 0x15c411f8d210c42 0x371c11f8d21091e 0x123e11f8d7510de))) (q (q (w 0x21bc2b8c1bf1b8d 0x1886247823f1aea 0xa6c1518c831115 0x13dc41c808d1322) (w 0x1eb40ca848f072a 0x7e44488313087e 0x8fc6ba82070ff2 0x20e227bc6210ede)) (q (w 0x27360468647872a 0x1e341b589eb13bd 0x2c6409289bc93bf 0x277c34588a502ee) (w 0x10fc3d681950f1a 0x277e11f88910626 0x277c0de8e8309cd 0x1dbc247823f1aea)))) (q (q (w 0x277e03d86218c42 0x93c6bf82cf060d 0x2fbc5a784f10c92 0x259c14b82b90562) (w 0x18844e6821919c6 0x8fc6ba84f713be 0x8fe247843f0f5a 0xc7c4f98d65169d)) (w 0xe2c23585e30632 0x14c42c7886f049f 0x21fc5910a66 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919515698717910129434638),(1,36271648864107700828045351),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(15,114910240563337),(24,905311496300560519),(30,5111781306086415294320222111416352),(32,2535581007247792759327057645002784),(34,100957481266341228285911116),(37,556718569235076418957003771493206225821721),(46,1117024664419352673),(52,72845455256518530608226440),(56,71334740861516989502693515),(62,673463562802440916150167601159),(87,6420237140058287759494),(98,932341339932188702),(101,71334740848004539675189385),(103,8855491099955487432747),(105,3570137421548684402711922130141318),(117,15532383704339938705427),(118,321263112565330333312722423503567937839244),(127,8117409665079062012051),(131,7822140148965404983432),(144,123615100178952994481725446),(168,981886983952629915),(169,1026944424327389391),(177,121508115734677),(189,133605495619790),(190,716158662683533451),(193,986376289995858059),(197,711654513233231905),(198,708174850526816272957429399599),(200,3579078221848289452046),(201,8486484144393913065499),(206,8633913992795529773222),(208,8855139800492855271457),(230,747786512751789650465547075598),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(239,18943669410322359421730862438394748962),(241,14905419600110310195234),(242,92918531571846),(243,95117554827398),(244,99515601338502),(251,194621209362531),(254,1324083581899038726),(255,1324114368224616454),(260,1040428282691068039),(262,1035923583082487942),(264,279806791223248854758038175773),(268,1425454),(269,16616688727486171559200521059907477510),(273,126455515504777),(279,128103306305670),(280,70124486732194071539032209),(282,2170465435547780508135207559380998),(286,13355924648406880313355),(287,16242188402),(288,10994736881380184383498),(295,2776772209931246329116313726205554926113898610),(296,1053944579064430763),(297,1053937981860438154),(298,1053944578930204810),(303,981871590654828571),(304,212523165492200682788326650029407069528578917757329434),(315,5111711970866114490478215791067284),(320,94902890714776554564698127),(325,828760199850746027),(340,139103322202320),(343,2271877479334687806636249575604240),(352,131953275027600),(353,37782510941183409924735008),(354,1080963428250878096),(357,1378164161628233746),(364,1089973376486105234),(366,34458075464564892649193495),(367,2312459644815663563120083462258719),(369,1117019161760940129),(371,563003285641297949),(373,517249969341432039186687935647780430217282),(375,1548469),(376,616567288099529644714373292136),(385,4169216388078565064718),(401,1121489226216669329),(409,94904624852840169098043423),(414,842269348727054478),(424,747788932263779966500077453360),(434,11843291631065303212058),(446,14794739153262386675778),(479,1558304301049438219),(480,9187564032779745624237),(481,262466865186225991416331452422),(482,12175328519691929477130),(487,856729469220213219242592034847),(497,18777373921608059924081185396179214370),(500,15101173963),(507,557139818393957665187208216715),(515,1026944423991804107),(533,1026937277300465809),(534,97025226176026362420011055),(536,3547423),(543,5050919227133735455763078434635890),(544,123708548309137),(549,1080978823360118928),(561,6368958896100940945220405467365416),(562,37782510941179011878223904),(563,264946977058585738679398146065),(567,9187559539076595622088),(568,465519862336850895076083253388),(580,63145348290970494991996903881989120026),(595,123314123386407213708361757),(599,2515266406971510306941989988876316),(604,1139536064883155144),(605,1026942225773822109),(606,3481963),(607,8892389116998885998797),(608,1139536065151606984),(610,3481903),(611,981871590655082529),(613,1139536064882999453),(614,2744641),(615,1135033015212941530),(616,1135030266232520860),(617,12987016787981636993041),(618,623994625993192167345644503196),(620,8929260079450311245958),(624,37782289436121743336136718),(632,16242262243),(634,1062978720112394410),(637,2535581004225145997741678519263246),(649,1103507267864068296),(657,62481017768964913116192491671568973864),(658,13282196222757367775272),(660,1085494517279621265),(666,1080992019110232232),(667,1117020816129196200),(668,1292566082363850778),(676,10738720915),(679,16242204843),(684,13577366650333038239821),(686,13429734148749316948012),(687,307042076882487431396084695084),(688,13429788193594314162220),(695,16712097973),(696,1040456873348898961),(697,1135039063399415980),(698,1080994218401956011),(699,1135037413930541228),(700,76171182131349388753494155),(702,111234162421339913628229664),(706,1121530463809020113),(720,134702658117778),(728,4427745561524495081490),(729,13724936103172250435636),(732,1121529914053157045),(736,1117027414004367540),(737,138554908754100),(741,213863065600102),(749,6899798441129537486876),(752,1121530463808970936),(776,14351864145614343323654),(777,87971601817739),(778,14499438098204019736582),(779,14315123789751604543522),(780,14942159955973048975366),(781,15089733908562725388294),(782,15089887040847405711394),(783,1445717610041507888),(785,3547451),(786,2676407964343780667517497733288232014229774350),(787,3350797),(788,3481873),(789,111526358554691710335696904),(790,3547409),(791,14499591230488700059682),(792,3186967),(793,1765424249612419078),(796,3416349),(797,1558298803491528733),(798,3547421),(799,3023135),(803,133056410042446),(804,1058448728514674830),(805,14647165183078376472610),(806,2515266397298923014271456770277404),(807,14499591248083033849922),(808,297140067577936480091343749186),(809,215512333041766),(810,788217906391629963),(811,3186983),(814,3350823),(815,3186987),(816,3219755),(818,3350827),(819,1657386792527921199),(821,7822338331537795268742),(822,264946674421302480245042307086),(823,34155991687194967395319822),(824,1139547611030405333),(825,86871888822305),(828,2040037),(830,3383611),(831,32340979549718945017839630),(833,3121467),(834,623997044361407791260415795400),(835,3350845),(836,80273610948675),(842,4169432579003828797472),(843,3187043),(844,11585118260681968443421),(845,222109402808422),(846,1589832797848731696),(847,224308426063974),(848,14942313105852063088706),(849,15052993570294320398402),(850,132506252443855),(851,3219787),(853,309519165923712745178675937294),(855,3481935),(856,3514703),(860,5132048862224165077373223243603997),(862,16711614581),(863,264946977058585738679398121486),(865,3514715),(867,1441220604195110944),(868,80273610948709),(872,3023201),(873,3219811),(875,3252597),(876,711649014735487006),(877,3383655),(882,3383659),(883,2973999),(884,3948044635120968745002),(890,1035908187906162790),(893,4464621021529240887328),(894,1089951383434608754),(897,3416435),(898,1080944184179867760),(899,297140974714950986839901093940),(900,1562782060006080538),(901,702641815480746012),(902,1116972981198831736),(903,1053922586415644778),(904,1117019160687198328),(905,9187577489144211177504),(906,623996742093032377856596467912),(907,3449209),(908,11585118278274758623261),(909,72846414644858892733243558),(910,1418702609883955260),(912,3416445),(913,9298212975316300472413),(915,4612231007314788188192),(917,10551893412126692425745),(921,11946549383),(922,1121528812326559913),(939,684627416971264024),(955,1026919683100868776),(956,1360019),(970,1441184320109936669),(971,125359158288584),(985,1058460275534078091),(987,837749804301860922),(988,136903493353653),(990,309517351981630540618521722909),(992,981864992377716826),(994,1008886590141939808),(996,132505983885488),(997,1414221546486456346),(999,1878069771875614780),(1001,15436464275),(1003,4169450593402606714912),(1005,139104932921525),(1007,136904768708820),(1009,1135006073687965820),(1010,1711436585662906427),(1013,34155991763778151293124625),(1014,1026944424864284879),(1015,1135044011537080521),(1016,34156139337730741036646417),(1017,34155991763778153507848224),(1018,9298244509318241714379),(1019,1085492868750647503),(1022,3394610770117956812831),(1087,1927573629823090714),(1099,13429788191944845393964),(1100,95667176218673),(1101,1504264404458922058),(1102,2213825487468602114080),(1103,136355549855856),(1104,113813011112078),(1105,2974049),(1106,3383583),(1107,15502614574),(1108,2842945),(1109,157783945510944),(1110,10551947470165694996502),(1111,114363102224523),(1112,126454038732824),(1113,136354878718048),(1114,3547457),(1115,4612208486565724749856),(1116,157783677075488),(1117,8264979067335235330075),(1118,3383599),(1119,1585320401054597151),(1120,8486484160886587252763),(1121,132502896582795),(1122,8855473062466563088465),(1123,8855148803293056737310),(1124,102815075917971),(1125,1085463728873414795),(1126,126455783997574),(1127,126458870571104),(1128,36574175444400738629181472),(1129,11585361481450796834863),(1130,136355147202666),(1131,932341341543014539),(1132,41875550224941885146564326238527291406),(1133,1441214006924009504),(1134,8855419025868775497821),(1135,2482463),(1136,1080949679992578107),(1137,136354878406714),(1138,10551947470165694996494),(1139,10551974509357457203214),(1140,11142315338119512449038),(1141,1058442681200550027),(1142,123155906691105),(1143,123705729622158),(1144,1507367),(1145,136351858401432),(1146,109962371203209),(1147,8892366596800853450886),(1148,14508844018487257410519054),(1149,1445688469694529562),(1150,37782510797050629058805791),(1151,14508844000472858901004302),(1152,127558852821167),(1153,2213825479221526577166),(1154,3121505),(1155,132506252337312),(1156,3579082731498519478304),(1157,309517654212945806846964482062),(1158,3514721),(1159,34155733486838174024327200),(1160,1445708812874547232),(1161,3579082725449796026397),(1162,2213825487468333629454),(1163,227054520492046),(1164,194069171658766),(1165,3579082725451138072590),(1166,132506252288160),(1167,31738103154494604124217358),(1168,1292586425543950368),(1169,3121473),(1170,1932159145617358880),(1171,3579082729847909646368),(1172,3383643),(1173,1360149213027319846),(1174,37782916774041237999452192),(1175,3416379),(1176,2580767),(1177,309519165923766794971609792538),(1178,1134987379708313724),(1179,8486285988213157945478),(1180,3547439),(1181,15503605935),(1182,16711565465),(1183,932347937941610635),(1184,14315123807345938333762),(1185,139104933011640),(1186,1589797059895279630),(1187,9799024774),(1188,842260551895662682),(1189,133055604736106),(1190,96217939001483),(1191,102816082550923),(1192,176476985614350),(1193,113811198828698),(1194,3383631),(1195,2892111),(1196,3416411),(1197,133055604736058),(1198,9298280537558256320614),(1199,139104933011688),(1200,24181431311140196295327758),(1201,157785287942158),(1202,66497856896837421320347796),(1203,127005338452110),(1204,138548934582331),(1205,1035930179346415677),(1206,1089973374874959933),(1207,616566985867709923647262523424),(1208,2066251526631850164238),(1209,11843372707404541722672),(1210,842269899086766219),(1211,932347939015483531),(1212,9334975834338937225364),(1213,72846340956976084958945414),(1214,623996742093032377854448730280),(1215,8486340030308973068315),(1216,623997044361407791257462661287),(1217,12550865043),(1218,3481969),(1219,1914091971019407408),(1220,1135030266030686301),(1221,1080987070167130256),(1222,6369300612288459074867893543829551),(1223,1441182670238515217),(1224,2066251534878657216526),(1225,87421711761561),(1226,8892393620597372199057),(1227,87971601817747),(1228,1135037413930401964),(1229,8523183924977911201818),(1230,1026944424125661329),(1231,16616688737389691836617105506075492358),(1232,132506990542897),(1233,11142315338119445266446),(1234,2213825487468602064910),(1235,8265127720761850642528),(1236,8634008573885262413959),(1237,131953073455153),(1238,9150422825756194070571),(1239,623997044324487280414646984908),(1240,3416427),(1241,131951059410991),(1242,14020088508102268911676),(1243,13577366650333239574576),(1244,125358554341580),(1245,1026944424931451080),(1246,133048558108730),(1247,1445681871819456526),(1248,981886983818403978),(1249,27808651491857247890653210),(1250,123615100291544634567647238),(1251,9298280542513307353300),(1252,16711614569),(1253,16710967353),(1255,1085492869623087313),(1256,1135044011537268948),(1257,720663361889640587),(1258,16308986022),(1259,8929016861428248789106),(1260,1950091627960090650),(1261,1013397337668722827),(1262,13577312604388663763017),(1264,623997044361407791260415721672),(1265,5111746641952664380945541043281967),(1266,1035941177415950490),(1267,18136064199188913963876366),(1268,1292566082363932698),(1269,1441220603993653277),(1270,14020088509201847386163),(1271,13356005721448725102666),(1272,11275534473),(1273,12416385161),(1274,1121528813870252208),(1275,76171219020335037466517712),(1276,32342381650910976294740015),(1277,15638257848),(1278,29319698112917294823981078),(1279,29319698112917294823981070),(1280,16711590054),(1281,10551803340134145040406),(1283,12765709902292852490266),(1284,114363102093451),(1285,3579082731499056005146),(1286,96217938993297),(1287,599211039165649095810855215197),(1288,3579064711052628934688),(1289,34156139369260889183739936),(1290,1441220603993825312),(1291,1135039612953682121),(1292,132506655146153),(1293,12987052816778052313120),(1294,36573953943844320935542831),(1295,37782916796576828322414617),(1296,7637740263871517638790),(1297,1950127361886519325),(1298,1441220608355901472),(1299,157786026098714),(1300,1558314196654088221),(1301,136905641238759),(1302,16712081577),(1303,13577312604388260962351),(1304,1562802403186180128),(1305,15906644173),(1306,11879653542),(1307,136904701657257),(1308,127008761127081),(1309,5132014178744612506526785484234889),(1310,297137347494716228791800496162),(1311,136905574195431),(1312,16712007893),(1313,32342344757422828942909472),(1314,7674566194725924208775),(1315,2951834853758357159953),(1316,1085495067303846033),(1317,1080992019110232231),(1318,29319845736435871566487583),(1319,3579082724901046706193),(1320,3579064711052628590606),(1321,190225914232923),(1322,1418702609883824188),(1323,1121528814205984976),(1324,15089999657227509891106),(1325,4612172457219889520669),(1326,1121529914053157077),(1327,175933739204640),(1328,37783101295536165739692064),(1329,104576695564619044209549341),(1330,4169450606598088679498),(1331,1589839391898402848),(1332,14020966716625668972576),(1333,3394610769566388969486),(1334,8117414157133615824923),(1335,282280554205720108030715330578),(1336,14315123789751940145186),(1337,24181431311140196295327761),(1338,981886983818403975),(1339,34155069322960886986653713),(1340,134705476894920),(1341,16308961427),(1342,940906974040123966614305194043),(1343,136904701239449),(1344,9298244509318174744777),(1345,1441278881935360032),(1346,37782326473725078831079450),(1347,132505111232621),(1348,932325396946477102),(1349,1558296054712459293),(1350,563013731203112989),(1351,414381198799355918),(1352,2213861508018545573910),(1353,544757697290793403921059741836),(1354,792729752087707787),(1355,55613945279942773631615007),(1356,227055325896730),(1357,277331515939597768003812868140),(1358,87971601719431),(1359,123705729687694),(1360,133053390569618),(1361,1445724207648178236),(1362,13577366650333239771216),(1363,114859759901061978576609312),(1364,1558314196654317597),(1365,132506990485680),(1366,127558852821031),(1367,34155733486844772637818912),(1368,1441205211099496473),(1369,14020088509751939129436),(1370,277331515939561726010775109666),(1371,986402681496125579),(1372,1932097572362125344),(1373,16308936857),(1374,127008761258150),(1375,12349300883),(1376,616566985867709923647262515232),(1377,11807055754785343373344),(1378,9298280542513038786761),(1379,12550717587),(1380,1008926173902356513),(1381,133056410632327),(1382,1504289697051574351),(1383,1085492868750647441),(1384,9298280542513307353309),(1385,76171514204273961842016477),(1386,1135044011537342665),(1387,237499880955918),(1388,9187564044322335940742),(1389,16980582581),(1390,16711852213),(1391,1072082975572320985181528924174),(1392,1441220604195176480),(1393,139104932921557),(1394,126458467917914),(1395,3579082731498519134234),(1396,16711999657),(1397,1139547611097555113),(1398,92919471218833),(1399,4611951757196500664346),(1400,9335174032309725266120),(1401,1418684466263973917),(1402,16712007833),(1403,851739018086828855079337123847),(1404,125904685375521),(1405,15089945614031377539106),(1406,72845418363038630533013646),(1407,122407096840658888262115334),(1408,1026944424931295389),(1409,1026944424058880157),(1410,1441184319908610073),(1411,14905419600110645796898),(1412,16711352457),(1413,3579078226248215035933),(1414,8892168412026620747834),(1415,37782510941179011878215697),(1416,1085463729074946190),(1417,1013397337870123150),(1418,10738720903),(1419,94905289007702009469853725),(1421,1657454962584191024),(1422,2213875027614258954266),(1423,8633913992245169840270),(1424,37783101309046964621672465),(1425,15503655087),(1426,788210208669253766),(1427,981868288160776225),(1428,1008926719497068587),(1429,1441184319573041169),(1430,127008895566028),(1431,8929260061855977717894),(1432,11031603344631304355874),(1433,72543814313632103021019278),(1434,15369625702),(1435,936862535705018507),(1436,8929260061855977717903),(1437,11806479189566281744401),(1438,1121528813870399654),(1439,8412728729037641613469),(1441,927828394320977935),(1442,13577312602188029493265),(1443,102815075917981),(1444,1914091971288039472),(1445,12987070831177165439005),(1446,12322934001327489499150),(1447,1089970077414260850),(1448,837768498281513018),(1449,96218006151303),(1450,8412526042313250930856),(1451,810742502202261534),(1452,623997044324487282614945054891),(1453,1094503917638443174),(1455,87421443252359),(1457,6862977020473640075402),(1458,1080977169931051089),(1459,9298172442926029996188),(1460,8264857502583775559738),(1461,8265123232005697019962),(1462,240188175867049786649616719886),(1463,1504261105521393743),(1464,12322906976431257542670),(1465,788217355763310608),(1466,96217939001479),(1467,11946811527),(1468,87420973490319),(1469,10671571079),(1470,62266099893248066233385094),(1471,1008919576832491553),(1472,2957607),(1473,86871888756769),(1474,8855491084563197567006),(1475,127005405601927),(1476,127558852501670),(1477,1026944424327389329),(1478,8892141388779454971934),(1479,623997044361407791257462669479),(1480,1008923428546789520),(1481,932325396946477086),(1482,12987016787981905813536),(1483,87421711761553),(1484,1053944579802652841),(1485,8892141388778314014750),(1486,905311496300560529),(1487,1121528814205984944),(1488,1085492869623152852),(1489,9335174030106943537182),(1490,9335174027362191507637),(1491,126454441336862),(1492,8634058098081557733406),(1493,12765628834750780792858),(1494,1121528812594897041),(1495,8929260079450714390728),(1496,1035930730310557830),(1497,9298140884736309698590),(1498,8043694749126906568850),(1499,1013423729169260689),(1500,9335151509361906786461),(1501,1117024664621293736),(1502,16443195571),(1505,9298212923638247186507),(1506,134702523916454),(1507,96768768655499),(1508,15101296721),(1509,129203220398110),(1510,129203220455454),(1511,102815008669830),(1512,37782510941179011878223901),(1513,12987016787981637378080),(1514,1589821252104052765),(1515,1089973376150290567),(1516,4612208486565456117789),(1517,18112759891526742782501747786997104674),(1518,1085487920612253835),(1519,9298086833846011830353),(1520,8744810635517526139046),(1521,138553901154425),(1522,1558296054712459295),(1523,16175112368),(1524,11843372707404541820988),(1525,309519165923789313519502458912),(1526,16308813971),(1527,9150666051479267508390),(1528,101165808476307),(1529,1080987619922919568),(1530,101166815002762),(1531,8265069165717538734161),(1532,123706803478673),(1533,87421711687819),(1534,16443179189),(1535,16712007861),(1536,564555066033151200969620537478),(1537,932346289680801930),(1538,1558304301049831450),(1539,13355924648408021327914),(1540,1058442681200779430),(1541,1026944420635943057),(1542,62871780364736984255660168),(1543,8486204904174586142811),(1544,124806650757288),(1545,1026923531391565992),(1546,1026919682631073959),(1548,9150566931049000927325),(1549,1012654900665982928595003260938),(1550,1085463728873414798),(1551,842272647530389658),(1552,6936818042713054355603),(1553,4612231007314788180000),(1554,16242204859),(1555,12349341855),(1556,136903225057464),(1557,842272647530389643),(1558,1040456870799016108),(1559,133601266843678),(1560,86869069873182),(1561,136904432885932),(1562,810742502202212376),(1563,1026919682631098536),(1564,927840490828922958),(1565,981870484633411611),(1566,86446239585456102966550542),(1567,8265123242997524987979),(1568,96218407903275),(1569,8929151952371149299727),(1570,1008905284121591904),(1571,711654509138894875),(1572,225322920576877649162462814222),(1573,810742502202146832),(1574,1035926881885814886),(1575,264946673646399610962649014289),(1576,1504245711217483807),(1577,1441214007192444960),(1578,1621361843598065703),(1579,8265069139324829949967),(1580,23878056036510077672480790),(1581,252227419736555537),(1582,6936696433977169379421),(1583,10551749296938616569873),(1584,86441553675605619815735313),(1585,122408351372412926619615298),(1586,747805852612901954708832616486),(1587,123315045737123898500644930),(1589,12766061180315008196639),(1590,50180425894263872336332128754988285986),(1591,5276039047450007519264),(1592,788217906391629969),(1593,16644882619),(1594,12987070831177367158816),(1595,932341891634380939),(1596,20771215915288153484462596383238602758),(1597,113811266068615),(1598,12322861933837510909966),(1599,117570471193471488694116358),(1600,1085497267669303441),(1602,1026944420837302417),(1604,96218677100593),(1605,75264598474125008059506897),(1606,106390084321065885076029457),(1607,1026944424326987921),(1608,3579078221850168655901),(1609,9335137999114659856584),(1610,76473745672688417816322255),(1611,1360184397399375886),(1612,122406174417886809864421391),(1613,1139543212648169648),(1614,1085491220019667089),(1615,1139536065151434912),(1616,1292559484488859662),(1617,337598991677406690229001257338119525982234),(1618,3568289393054962089273142158938154826444587040),(1619,7018308004812538888719964559761467),(1620,297135835857880420980431011864),(1621,11585037196439035723823),(1622,127008761045097),(1623,747785909949320968928634470447),(1624,842264950345031835),(1625,1053965468711075873),(1626,13577348635934797013040),(1629,86441553765684210439553055),(1630,12349464745),(1631,123709823328401),(1632,8892357587952934846621),(1633,1360130521329647633),(1634,9298276025712023183453),(1635,14206428078128464511811598),(1636,96768164479022),(1637,2213820981119524413454),(1638,66497856824778177679360139),(1639,14020088509750865256508),(1640,1135020366264647741),(1641,125358554284109),(1642,1445790178949693500),(1643,1121528813870096557),(1644,932341341542989959),(1645,1121528812259319953),(1646,788225053955334286),(1647,842269349196734606),(1648,10551893420373096783894),(1649,96218610016398),(1650,136355683434520),(1651,136905573703833),(1652,139104932503705),(1653,1139543210835968173),(1654,19948530510337430280814598),(1655,8892357563211104788625),(1656,2914855805465093472273),(1657,11843931192791401103408),(1658,101164868780166),(1659,1035908187906162803),(1660,133056343293982),(1661,126458870521952),(1662,34156139337732942140399648),(1663,32342123337914710390685710),(1664,34155991763780352463994912),(1665,104576695564622343550132250),(1666,9298140877039728304144),(1667,8265136755452319170704),(1668,1135039057962598461),(1669,8855419025868774957083),(1671,616566985867709923647262294045),(1672,37782510941178462122401809),(1673,8043708243427744768027),(1674,15503999145),(1675,1359929),(1676,11807276320653012369422),(1677,136905372786872),(1678,120407194820742),(1679,136349106462736),(1681,66498483964537087903039633),(1682,139104932765880),(1683,32342123247850964247633937),(1684,9150639005139001606187),(1686,136355683876942),(1687,4612231007314721079328),(1688,166029410197518),(1689,737839769391406242160554893322),(1690,14905784418068741873698),(1691,114859759342606276786298912),(1692,62870046285209169762017416),(1693,136354475171936),(1694,85771571437601),(1695,136905506594969),(1696,8855491110951476633678),(1697,810742502202245148),(1698,136354878177310),(1699,1080962878159519856),(1700,539769061058762446553242501160),(1701,9335174030110903369933),(1702,10293733599277256081474),(1703,1026919682966642856),(1704,309517351944682983435171766286),(1705,5801308950768048777645503533146144),(1706,9150639005135377129515),(1707,1067478468093370536),(1708,7600896314764337471503),(1709,128658296430698),(1710,132503030833198),(1711,86871619936289),(1712,981883686357368922),(1713,9298275991627162722397),(1715,9297807599670978142223),(1716,127005002678318),(1717,9298240005716868702286),(1718,940910601039015841510602686524),(1719,9298140900131283918875),(1720,1135030266232520908),(1721,16242229369),(1722,16644980966),(1723,8929151952371149709393),(1724,708174246064032542235635736590),(1725,136355684155504),(1726,9298212957725321977899),(1728,1089997566144528530),(1729,133056343523502),(1730,1089997566144528518),(1731,136355548913776),(1732,131956831314032),(1733,133057014972528),(1734,133054732230734),(1735,133056343687246),(1736,138553901154419),(1737,5801308950768048777592174132060182),(1738,136355885498548),(1739,8043618171433854951451),(1740,202865264680974),(1741,126455515512999),(1742,111225787599529899735777297),(1743,127008761061545),(1744,16644882661),(1745,309517351981630540618521763869),(1746,1094475875259506845),(1747,1040432679731060874),(1748,87971601727633),(1749,136354878668890),(1750,10738720902),(1751,120407261962387),(1752,73148535320212317756588170),(1753,9150512881256066572303),(1754,113810125045899),(1755,136354878062608),(1756,9298240005718076661856),(1757,136354878570574),(1758,8043618171438351753274),(1759,102816350814342),(1760,9150666051479267565736),(1761,73148867537270222405910672),(1762,584378731421040985658298343599),(1764,111232981865750740873904160),(1765,842260551761551505),(1766,1089973372794585149),(1767,16241868966),(1768,123155906789409),(1769,37782879822005744863281169),(1770,126457864634502),(1771,1035914782559707169),(1772,75264598469620858676224200),(1773,5829828728713110102049),(1774,6899793937529641377825),(1775,4462655056206179551408873255616652),(1776,4612231007314721071136),(1777,16644923622),(1778,1094500068877803727),(1779,126455515234355),(1780,136355750314104),(1781,117108727029896),(1782,132502896591017),(1783,8892357584653460783246),(1784,1507475),(1785,72846193333481150736621707),(1786,123155504037921),(1787,10671570977),(1788,6899798441129268748321),(1789,1008919575892967457),(1790,87421510361227),(1792,16175112400),(1793,32341680530503392922173457),(1794,4169432579003828666385),(1795,29319845682389375690997777),(1796,85772108693537),(1798,97022716900882642953830431),(1799,29319845682366284873023505),(1800,9187523452546557902880),(1801,1026944423521681565),(1802,95662813470735),(1803,116560313385109),(1804,37782326473734976247775258),(1805,123705729720474),(1806,1035907086716551217),(1807,1121530463741853896),(1808,11946483758),(1809,87971601817745),(1810,8855419053355559501905),(1811,109412398870107956041179215),(1812,5801323809674264364125649811922976),(1813,1117019161894559803),(1814,123708548259985),(1815,1927573078255312922),(1816,3394610777814538207261),(1817,4464621025927287398432),(1818,104580127104908852632076347),(1819,1117019166458757153),(1820,1085463728604979342),(1821,720662262310920328),(1822,1134992876326101023),(1823,37783101309053561758670880),(1824,37222197420689303460929253647274082444),(1825,102815008792729),(1826,48060594291948071934803992),(1827,100954161428872561898938382),(1828,896344759624742151614636867626),(1829,7342856270845887489854323978526750),(1830,842269349062525062),(1831,747778050270980265728945807402),(1833,1035949424961503432),(1834,1117015863494377505),(1835,481935743771074574),(1836,1040456873349456029),(1837,8929057396574412701810),(1838,139104932921565),(1839,8486529218331325087944),(1841,96768432914478),(1842,792726998207307791),(1843,4908803684930631708612032006053902),(1844,1507463),(1845,1026944424797143240),(1846,10551893412126692392977),(1847,500915584819723041118006952914951292125218),(1848,133049229394010),(1849,1089933788496764957),(1850,1711436585662906397),(1851,71333560175304735186067596),(1852,133053457334386),(1853,1135044011537342695),(1854,66496823744058005491163275),(1856,1089959081425289330),(1858,123314123386405014953541657),(1859,139104462192698),(1860,133049229393978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522499,get4 s2522499 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522499 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178c47a82f31279 0x2d3c247c3191402 0x10fc1fc856d01ae 0x164429985310b1e) (w 0x10fe0b781c287f3 0x178a27bc2cf0601 0x273618c862197fa 0x10fa4efc5c30bc5)) (q (w 0x154234846d063e 0x277c2298b790dfa 0x2d3c1e0856b04f2 0xfe40618027139a) (w 0x8fc2c785910a66 0x1834305816e887f 0x6442ef89c70f1a 0x212c1d680f501e2))) (q (q (w 0x105c22c8453073a 0x1eb441c86fd040e 0x26c04f809113ae 0x21bc03d80c3004e) (w 0x35a061c23f10b6 0xc7c4f98b4f04da 0x273637e8df10632 0x123c1dac3b50bcd)) (q (w 0x1445a780d70632 0xa5c01489cd048a 0x222c0618ce3052a 0xa8c10c80c3887e) (w 0x70a21fc43f1116 0x36d2247c0d700e6 0xe5c37e89cd9412 0x13742068d7713af)))) (q (q (q (w 0x216c24289290d96 0x16024efc0b7047e 0x1b2c37b84dd07ca 0x3940864a05883a) (w 0x5e41438177003a 0x179419185349633 0xe341c5846b08da 0x1fc046874b1072)) (q (w 0x281445288bd1632 0x172c1be850b07aa 0x11fc35b86bb0c62 0x21b4437810f063e) (w 0x216c3d6819b104a 0xc8e2e6857b047e 0x11b62f785c31c3d 0xe5c13f88cd059a))) (q (q (w 0x23441c838d072a 0x4240ba45cb8f5a 0xf544a0861118fe 0x204470f846b0716) (w 0x21bc1ca838d0b96 0x66c3ec882510da 0x2243b7823f10b6 0x1eb40468839010a)) (q (w 0x17ac44245cb914a 0x15ec2e546319126 0x99c4e4857e8b97 0xc24185830f03c6) (w 0x281446d8c530d42 0x2094436868b0dee 0x1ade11f885b0fb2 0x1a4462a841d130d))))) (q (q (q (q (w 0x18441b786dd1282 0x4240858113008e 0x5e41438177050a 0x1adc45288bd0b96) (w 0x21b42e683230ede 0x1eb40cd87d9104a 0x191a191c23f10b6 0x1b7637d85cb882e)) (q (w 0x66c1918d751122 0xc8e11f885b0f5a 0x2c6448b83d71a99 0xe5441c808d080a) (w 0x1a2c45288bd12aa 0x224423e85d906de 0x66c412886d1aea 0x1bee11f885b0f5a))) (q (q (w 0x1aec2358cd306f9 0x179c23f85e30a62 0x261e2e6810f063e 0x179c2f1853114f1) (w 0x120c1eb84dc94f3 0x103c48b43d78932 0xe2c1c68839011a 0x24341eb884b089e)) (q (w 0xdbc34586931252 0x21bc1ea8a790612 0x2c6611f885b0336 0x17fc41c804b095d) (w 0x66c3ec8ad5071a 0x2c64351823f10b6 0x100a5a0c82510da 0x15b40384b5d811a)))) (q (q (q (w 0x37bc2fd8b3880e3 0x9fc5a0838b078e 0x212c22c886f089e 0x1fc56f86d4878f) (w 0x2f741e3874b09ba 0x66c42584590dfa 0x8fc4c3876f10b6 0x1a8434d850b10de)) (q (w 0x1eb4191888b1632 0x1bec2e6882510da 0x345c1b743c7872e 0x66c26e86d5116a) (w 0x25ea56fc23f10b6 0xd7c307846b0bba 0xc1418c8b4f0ad6 0x127424d878d1126))) (q (q (w 0xe341e38adf092a 0x2d7441c8397041a 0x8fc42d827f12aa 0x1a8434d850b145a) (w 0x1eb4191888b1632 0x1bec2e6882510da 0x16f412b8b4e878f 0x29642f1861d1126)) (q (w 0xdb4184830b061e 0x25ee3ec886d06de 0x17742e1856b0b11 0x17b40c64adf881a) (w 0x1e340258425016e 0x2094436856b1772 0x25ec34588a50fb2 0x216c3d6819b145a)))))) (q (q (q (q (q (w 0x222c2ef8531047e 0x42c11d86108097 0x1fc62d82850212 0x101429e8284831b) (w 0x15740c68425011a 0x2b7c025889305d6 0xc2418c8b4f04ae 0x1c8426b8d9b060a)) (q (w 0x1a3445e8955078e 0x1ad4285897b0d16 0x193c35186f10d36 0x1f6458c86a11282) (w 0x173442d87ad0336 0x1bec4c3876f145a 0x8fc13f83231116 0x12e437886d104a))) (q (q (w 0x636207849909b9 0x1a8c35d897b08fd 0x1734412886d06fa 0xc8c1ea8a788647) (w 0xc8e437836f0612 0x250435d8af70c21 0x212c1df83d706fa 0x21b42fc85fb110a)) (q (w 0x8fc42d87d9104a 0x37cc37e43bf8f5a 0xf1e22c886f072e 0x81c1028ad50739) (w 0x212c2f68491078e 0xefc4088dcf11ce 0x5dc0bc80e50b9a 0x1eb411f885b0336)))) (q (q (q (w 0x2294494890d077f 0x66c191868b0d26 0x8643d6823f10b6 0x90c6e743238096) (w 0xbb45a782b30526 0x35d41038305060e 0xc8e02582190646 0x108c14982b10e95)) (q (w 0x2d3c0cd8695048e 0x13c4182830705da 0x370410385d90baa 0x8fc42d8d751122) (w 0x2fa1e3c88b0f5a 0x1cc73b43d78846 0x484408878d06b6 0xf944a086a318fe))) (q (q (w 0x21b426e85810aa6 0x8fc42d87d9104a 0x337c40841218562 0x20e44a0809f18fe) (w 0x1d2c0908417083a 0x18a4486817707ae 0x42c08888a5130a 0x1dbc34586910d26)) (q (w 0xc7c1b78971169e 0x209443683090632 0x8fc42d819b0fb2 0x4861878a588223) (w 0x142c1c685350bcd 0x107441c86a10d36 0x222c412886d082e 0xf5e11f885b0b9a))))) (q (q (q (q (w 0x26145028bdb0b01 0x1914452830b061e 0x66c0bc89711206 0x44c4e48694884b) (w 0x1f64412886d084a 0x44411f885b0336 0x864191888b078e 0x4441eb87ad0096)) (q (w 0x864191888b078e 0x17921ebc7ad0096 0xe3429a838b08d6 0x28144aa84031072) (w 0x2c8c1be83d5083a 0x4441eb847f0d76 0x2094436886f0336 0x222c3d6823f10b6))) (q (q (w 0x86419183c70b9a 0x17ec26c41118096 0x37c40e882d912ee 0xc8e59182050602) (w 0xc8a179c2f30bc5 0x243443f43238c42 0xc8e191830486fb 0x28243c6840d1921)) (q (w 0x1bf442584d90272 0x61c4088abf1a3a 0x2c8c102828f179e 0xa6c11f885b060a) (w 0xbcc5a743c78646 0xc1410083010566 0x17bc4c042f38646 0x1884180800d05b2)))) (q (q (q (w 0xf5e59182f3060a 0x224c08d83b50995 0x59c363816f038a 0x3cc077881112da) (w 0xdb41eb81d11306 0x9cc3a5842319e6 0x18845a782b104e2 0x80410282f31116)) (q (w 0x1eb40cd83050602 0x21bc191829b078e 0x373a08dc23f10b6 0x23da179c11b05fa) (w 0xacc2b5858f08a6 0xed61d685348647 0x25b41e3c7090c75 0x254c4bc8c470f1a))) (q (q (w 0x2d3c437839d0716 0x1dbc0d4831d0632 0x204411f885b063e 0xf5e08d8205040e) (w 0x30c4bd82ad0e95 0x1acc0b58e85116a 0x2dbc3c68a110932 0x105c10883b91486)) (q (w 0xf5c1d5838d1072 0x3d407885df0c16 0x6a4412886d0ce2 0x8fc42d831f0ede) (w 0x17ac442888b1022 0xc8c1da85ed1096 0x21bc18c8b4f040a 0x30e08d831d040e))))))) (q (q (q (q (q (q (w 0x1e3407a80f102dd 0x243426e84951ce6 0xdbc3a586930846 0x30c14d82b104e6) (w 0xc7c3b781a90612 0xc8c445823f10b6 0xc645a78207040a 0x744437811b063a)) (q (w 0x30e1798307040a 0x10342ef858f0769 0x6a473984dd0c1a 0xd7c3c6827904e2) (w 0x243418e8319169e 0x1dbc1a08ab10d26 0x216c08d8309063e 0xa4c0618207047e))) (q (q (w 0x2d3c061827104d6 0x17bc08d831d0632 0x644238878c8187 0x2440268d77038a) (w 0xc6411f885b00f6 0x1eb4006811b063e 0xacc338845c81e3 0xc645a78967052a)) (q (w 0xbce2f6811b063a 0x29402a80a101e1 0x342f6884b05e6 0xc645a780c3048a) (w 0x1eb2078c11b063a 0x29405082070d72 0x17b41798293110a 0x2d3c122800d0bd6)))) (q (q (q (w 0xbce08d831d0632 0x1e32191c12502ed 0x3c4138835f05e6 0xc7418c8b4f0186) (w 0x61c08840c38236 0x47c03280bb0172 0x189c07d815d02c2 0x13741f08e850e0e)) (q (w 0x18e4390890d0c12 0x11dc45b868d0d26 0xb9c25689eb08f6 0x6a4412886d06aa) (w 0x222a032c23f10b6 0x1d2a05cc4231622 0x8fc42d80b919ba 0xc7418c8b4f048a))) (q (q (w 0xe0456240bb8236 0x50c03083cd073a 0x21bc26e849b1096 0x1c11f885b0352) (w 0x259c032878d00da 0x30c449803b048a 0xc2418f876f04ae 0xc7418c8b4f0b9a)) (q (w 0xdba032c0bb0236 0x1b5445a80bb9912 0x1dbc0d4830900ca 0x91411f885b063e) (w 0x46c18e8319169e 0x1e341a0847080cb 0x1dbc0d489eb06d6 0x31e2078c23f10b6))))) (q (q (q (q (w 0x1374084810b08f6 0x22944868e6d09be 0x1eb4078868b0d26 0x1d2c0e288391aee) (w 0x29402a804d0142 0x3401d80650122 0xc243ec882510da 0xc7c3b781a90632)) (q (w 0x224c11f885b0236 0x42430d40658186 0x12423d8c6701e3 0x137c26e817702f2) (w 0x20e46bb87ad0802 0x5405580a7012e 0x6a43ec882510da 0x229403d823f10b6))) (q (q (w 0x1a4c486868b12aa 0xefc156888a81f7 0x216c23d84770222 0xc7c3b7831d047e) (w 0x1a2c49488a50236 0xf02088c693121a 0x103444582b308a6 0x1eb408888bf09a6)) (q (w 0x6a418e8319169e 0x216c08d831f0ede 0x1a4c486807b047e 0x2b32088c74b0dfa) (w 0x4444a988391aee 0x1a2c4aa823f10b6 0x319c024861a82c3 0xbaa179c4dd0802)))) (q (q (q (w 0x105c207888b150e 0x11ec179840d09ae 0x17343ec882510da 0x46c18f876f0352) (w 0x30c449823f10b6 0xefe22c884a85e7 0x42c17984db0936 0x20e43d6817702f2)) (q (w 0x2d3c04f809b0562 0x216c0d4831d0632 0x2554452807b047e 0x243434687210d16) (w 0x3ec37e80df0d26 0xc7c3b780c31126 0x1372179c0650236 0x4dc0a38d771312))) (q (q (w 0xbcc0888161015a 0x1a4c48680fb0dfa 0x46c18f876f0352 0x30c449823f10b6) (w 0xb4c61040fb80ca 0x1bf401282928223 0x20441a082430222 0x2b841b5829b0f1a)) (q (w 0xc2407d836f13d6 0x6a418e8319169e 0x216c08d831f0ede 0x1940618893047e) (w 0x222c6bb897281f7 0xa6c15982b106de 0x192414a8cd9110a 0xc645a783090486)))))) (q (q (q (q (q (w 0xc7c3b781a9063a 0x224c11f885b0236 0x44610280fb0186 0x46c18c82d9060d) (w 0x1bf408886fd040a 0x252c425406580ca 0x1d2c05c8c8d136e 0x2d3c14a829b0562)) (q (w 0x1dbc0d4831d0632 0x8fc42d811b063e 0x261407d80c31126 0x2ec349890d0d22) (w 0x2d3c1848b111116 0x1dbc0d4831d0632 0x8fc42d811b063e 0x4cc1df40b981f6))) (q (q (w 0xcc408f81870f5a 0xd24570868b0cfa 0x2e411982431022 0x30c44980fb00ca) (w 0xc7418c8b4f0612 0x46c18f876f0352 0x32f2032c23f10b6 0x2c8c6ba40b9844e)) (q (w 0x175455c40bb80ca 0x108c1b786950d26 0xac4445874b0356 0x89c1768b4f0566) (w 0xa6c05d8309060e 0x224411f885b0526 0x2ee0328d75040e 0x224a061c2691cb5)))) (q (q (q (w 0xd2407dc16f0996 0x3bc0798abd12da 0x204455084f1065a 0x90c123826d04d6) (w 0xb1c05d823310de 0x1946ba8207060e 0x105c2c6888a8223 0xe5426f8839081a)) (q (w 0x1dbc278847d0a96 0x2d3c18d8a39045a 0x1a4c33e890d0222 0x224411f885b0d16) (w 0xc1418382ed0186 0x2ec0328d75040e 0x2ec2a78a388223 0x1946ba8207060a))) (q (q (w 0x3cc55e80fa8237 0x25b42788ae101de 0x91c13688111542 0xd0408d8b4f0486) (w 0x2ec437811106d6 0xc1418382ed0612 0x3be0328d75040e 0x6ac3d6809b0e95)) (q (w 0x30c14b80ef0336 0x216c182830705da 0x1946ba8207047e 0x32840bc40658176) (w 0xc645e285e08177 0x3be2f6884a8187 0x12a07dc2130505 0x8fc42d847b08ee))))) (q (q (q (q (w 0x1942088c0650ff2 0x39c208dc47d08ee 0x125c0774161892e 0x5e00b821a81df) (w 0x5dc072803f04ca 0x1fc0bc80bd017e 0x84c4cf403f85ca 0xa140728047003a)) (q (w 0x24e40bc8177050e 0x35ca05ec2e50862 0x19ec0848315072a 0x21b430b862f0c22) (w 0xa0a10dc7d9104a 0x1943fc825911e2 0x1b1c11c863084b3 0x1fd2132c0650ff2))) (q (q (w 0xc146cd85170bde 0x102c13288110bf2 0x1fe410782130506 0xdbc184893900ca) (w 0x2bfc4de4265916a 0x78c4fe826998fe 0x964132821b0c2e 0x2340428839086e)) (q (w 0x1d2c05e807b0112 0xdb418482e5007e 0x1f64412886d06de 0x24e445a80650ff2) (w 0x137c36a862d0862 0xfe201fc23f10b6 0xe5c5d886fd0126 0x1d2c21b829b1aea)))) (q (q (q (w 0x9b603287f90542 0xfb412742f3872a 0x336c205858f071a 0xa6c43783951aea) (w 0x1fe4150874b086e 0xefc37e424f80ca 0x1ec04c809311ce 0x216c1798811049e)) (q (w 0x1fe4150874b047e 0x2d7441c42f380ca 0x10c44aa803f05e6 0x216c26f86d50d96) (w 0xfe03287f9047e 0xefe1a1834f1d11 0x319c26d89570809 0x186409180490c9a))) (q (q (w 0x3384072808d18fe 0x1172024c61d0862 0xcfc16981238bf6 0xa2411983291022) (w 0x1a8422f8049003a 0xd041df8b0714e2 0x1f64412886d06d6 0xfc2078413011a)) (q (w 0xa7414f823f10b6 0x10c46708939023e 0x12641c80650ff2 0x324a194cc670e4d) (w 0xca4449858f0a52 0x2094436886f1ae6 0xa221dfc23f10b6 0x42c30c804711e2)))))))) (q (q (q (q (q (q (q (w 0x19ec22f83bf062a 0x2c1c30e862f0d42 0xa6c3ec882510da 0x1943fc829d053e) (w 0xc561b1830901ca 0x14cc1dfcd9b0609 0x22444fa83d78bce 0x1241848315061a)) (q (w 0x103449c843119c2 0x1943fc808d1aee 0xfc41c840f0826 0x12614d823f10b6) (w 0x27d40328309077d 0xe2a18ac5330536 0x1d41f0cb4f15ba 0x8401280d700e6))) (q (q (w 0x86032886f041a 0xe74011802701ad 0xc1418c8b4f00e6 0xdac0ad878d0042) (w 0x27d42988533062a 0x8614d85910536 0x117c5a786a11a69 0x15ac2b4838b0a56)) (q (w 0x56e2c785290b22 0x35d44488ca51126 0x12436a84db0042 0x1f64412886d10de) (w 0x35dc20680650ff2 0xfc41c840f0826 0x8614d823f10b6 0x2094436886f02b5)))) (q (q (q (w 0xa6c03287f90fb2 0xc342d785228093 0x319c631861d0dc2 0x224428580491126) (w 0x1f64412886d1aea 0xa7c2bd823f10b6 0x12603287f9053a 0x10fc13d827902d9)) (q (w 0x164414d8533169e 0x18743c682db1342 0x20944368c671696 0x1fe414e829f0fb2) (w 0x216c26d849500ca 0xf820adc29b047e 0x163c13dc56b0ad2 0x224c2c885310a66))) (q (q (w 0x243426d804902b6 0x8434786930e2e 0x35dc206886f023e 0xfc41c840f0826) (w 0x8614d823f10b6 0x14cc298886f04f5 0x187452c8d3682b7 0x154c0ad889318ce)) (q (w 0x216c3ec882510da 0xa7414f858f047e 0x216c26d80650ff2 0x1242c8829b047e) (w 0x1c5c34586cb09b6 0x190432188a50e42 0x103414d802102ee 0x1943fc808d1aee))))) (q (q (q (q (w 0xfc41c840f0826 0x1a8a010c23f10b6 0x8fc42d861d01de 0x1f641b7836d05ca) (w 0x2242024c86d104a 0xc445a7876f19d2 0x3a1a077c20f061e 0xdb40778049068a)) (q (w 0x125c09a404986de 0x186c31b86a3094e 0x39400e8047000a 0x5dc143828511d2) (w 0x1a2c45288bd19c2 0x158c2b588850092 0x216c3ec882510da 0x1943fc808d047e))) (q (q (w 0x74023861a8093 0x5dc143828501ca 0x23445288bd19c2 0x1a2c363895a81df) (w 0x319c24d884b01de 0x209443680491126 0x104c03287f90fb2 0x216c01f8839081e)) (q (w 0x26f2024c021047e 0x216c09ac49b0d8e 0xb3c2d0415b847e 0x17bc2c7830119de) (w 0x56c449420f8c1e 0xdb41848341041e 0x56e24a886f06de 0x3bc3518c6702c1)))) (q (q (q (w 0x21b4024815b0d16 0x35dc20687d9104a 0x103c20980650ff2 0x8fc42d803f1072) (w 0x2f41b740498042 0x136c49386d5116a 0x20e404680210092 0x216c3ec882510da)) (q (w 0x8603287f9047e 0x185c0f1826902e9 0x22404282650436 0xb9405e825900f6) (w 0xbcc493836f0612 0x1b5445a89390862 0x1f64412886d09b6 0x1943fc823f10b6))) (q (q (w 0xfe010803f081a 0x1263d683950041 0x1942f783971b09 0x56c09a889282b7) (w 0x8411f885b0092 0x32aa024c7ad007e 0x360444280091bce 0x17ec40883490bee)) (q (w 0x8fc42d849b1096 0x4d633e80650ff2 0x4d609a815b1125 0x1f6c2788a37169d) (w 0x295c29385630ad6 0x1a2c1ca813482b7 0x1eb401f80210092 0xe541368d84807f)))))) (q (q (q (q (q (w 0xa84127874b0132 0x1943fc8021007e 0x9b46c140218f5a 0xc1418f876f0222) (w 0xe546ba8a2d041a 0xfe0108065072e 0x1642024c48f01b5 0x9c1ce80998a62)) (q (w 0xc7c5a78b090092 0x8fc6cd83050632 0x1d2c14d8d75145a 0xfc03287f90542) (w 0x1dbc18f83be81b7 0x35d451680db0222 0x39ea06dc02100ca 0x11d4025411182b6))) (q (q (w 0x216c088889108f2 0x12e03287f9047e 0x113c425849b1cad 0x15b42b3838b110a) (w 0x44611f885b10de 0x18746168dcd0651 0x21bc5a782db062e 0x216c3ec882510da)) (q (w 0x4442c74135847e 0x1eb401f8839011a 0x12c14d83910ff2 0x44601080db00ca) (w 0x80c295831b0461 0x113c16f884a82c3 0x30b4442838b1022 0xc5c64d858f0ad2)))) (q (q (q (w 0x21bc09a8b4f1126 0x142c01f88390f5a 0xe4423c829d053e 0x224423e876f02c2) (w 0x1d2c11f885b13ea 0xa6c03287f90542 0x4d606d80210096 0x4d40888ceb1125)) (q (w 0x8406d804b0536 0x1374739878c8097 0x245c6ca86cb1772 0x8fc42d8b9f1556) (w 0x1fe401f8839011a 0x12c20687ad00ca 0x1aca06dc56b03e2 0x2d741b7836d017a))) (q (q (w 0x209443689170d16 0x1943fc808d0fb2 0x31d442541118f5a 0x216c48b844f0d96) (w 0x1943fc808d047e 0x1d2c56787ad026b 0x20e420681110542 0x12c03287f9007e)) (q (w 0x16ec51f420f90de 0x2c1c0c686a08437 0x113c36582db1096 0x1dbc0b08917169e) (w 0x86c448847d08f2 0x21b4107889301b6 0x8fc42d87d9104a 0x117c14d87ad011a))))) (q (q (q (q (w 0x444150874b159e 0x8401f8839081a 0x21bc02580650ff2 0x2ee40c8878c8043) (w 0xc642f68b4f1096 0x216c2dd85e30b0a 0x36e516840d047e 0x35d406d81351125)) (q (w 0x1d2c2218acf0042 0x12c20681110542 0x1eb401f8839011a 0x8603287f910de) (w 0x6bc08f8a850f19 0x126c5bc8da9030e 0x275a025c23f10b6 0x36e0c389e50812))) (q (q (w 0x12c3a589df023e 0x29e442583090936 0x21bc6ba8453089e 0xe04010823f10b6) (w 0x35dc48d4135870a 0x2f3c1ca807b1072 0x204411f885b0736 0x1fe43a58d77161e)) (q (w 0x216c24d839500ca 0x212c2ec804b047e 0x114c73d844f1122 0x12e2ff8021026a) (w 0x6b43c684ad17b1 0x11f42ec85d10ede 0xe6c7408e7b1122 0x17fc010823f10b6)))) (q (q (q (w 0x360c3e98122826b 0x12e032804b026a 0x48e03285ef1b05 0x2b3c22e800d1b61) (w 0x194437815b0436 0x4d609185ef0bda 0x1d2c62182a11ccd 0x11f43b781b3035a)) (q (w 0x17bc42581351122 0x17b47408395110a 0x224c091839b0bd6 0x1fe411f885b0096) (w 0x35da025c02100ca 0x2c2c508878d035e 0x212c41c88110772 0x3a041ca88850bde))) (q (q (w 0x216c1cd85eb0bda 0x84091804b047e 0x295c13a89f48247 0x20440d78964826b) (w 0x22d44c78ae10e96 0x4d420684df0daa 0x2d3c1738cd70f1a 0x2ffc4e3830908e6)) (q (w 0x346c5168a3f15a6 0x8fc42d886f0a4e 0x12c01080650ff2 0x212a0adc1231126) (w 0x47c68e8a0f090a 0x100c566807b1886 0x137c36589551252 0x1943fc823f10b6))))))) (q (q (q (q (q (q (w 0xe6c09188930096 0x58601083951072 0x1dbc3c6831305cd 0x5846bb81b3035e) (w 0x22441cd8e81072a 0x8411f885b02b6 0x56e09188930096 0xb9c3c6813b01b5)) (q (w 0x360c3e983050612 0x35d45168ad51b36 0x216c091889302b6 0x12c0108065047e) (w 0x8e436388968043 0x2044377837b0097 0x30b43258a3d18da 0xc24172821d04ce))) (q (q (w 0x22d449c836f06da 0x134c3f587f10daa 0x216c3ec886d10de 0x8444582a3047e) (w 0x36e28580650ff2 0xea413e80630181 0xd046368e6f0466 0xdbc1b682e5043a)) (q (w 0x22d449c862d130a 0x1fc436a86cf0aa6 0x95c21184d30fd6 0x22f437b8e6e80c7) (w 0xbc41a883a5043a 0xc2428587d9060a 0x10b41b6836f05ca 0x108c7198891072a)))) (q (q (q (w 0xa8c11f885b0e96 0x1943fc80211116 0x30403180da8183 0x1d2c16084231c66) (w 0x8fc42d87d910da 0x1fe4010888b0546 0x39e2031c50b00ca 0xa8c1938c650aaa)) (q (w 0x204447880650ff2 0xdec32f86f30096 0x31b473786170c3a 0xc24172821d04ce) (w 0x26141b7836d0b02 0x1b5436788b51272 0x1f6443687f309be 0x222c151823f10b6))) (q (q (w 0x30603287f90042 0x30206dc21d1479 0x84445850b0b96 0x31b2060c23f10b6) (w 0x7e44c840fb81f6 0x3042e588d08247 0x84445823f10b6 0x216a060c0650ff2)) (q (w 0x1943fc823f0dba 0x56e06080211116 0x255467e83db07fd 0x11dc08d86b70956) (w 0x6cc3c6876f08f6 0x21b41cd8e81035e 0x2244031850b104a 0x1fe4151811102b6))))) (q (q (q (q (w 0x216c20b80c100ca 0x191c010888b047e 0xc1411283b480c7 0x11b46c140c18bce) (w 0x35d41c680c10632 0x446010806500c6 0x22d41b780bd06d9 0x22d449c8d18817b)) (q (w 0x56e18f80c08237 0x14f423b8a0f0abd 0x137c03d8c430f5a 0xa0c44d8b5d145e) (w 0x25544c2890d1322 0x147c2878257117a 0x2d3c34586910d26 0xc7446d890f0d2a))) (q (q (w 0x209406083090632 0x105c43e87f90546 0x222c42d81111072 0x18c6ba815b0ede) (w 0x8611f80650042 0x264c09b8b5f0df9 0x1dbc3c6874b02fa 0x6a40d281ab0f5a)) (q (w 0x8fc42d80210336 0x18e0508b108043 0x1962738163022d 0x2a52060c0931a71) (w 0x105c5284111801a 0x58e1aa8c5282c3 0x120a0bec1b1168d 0x1ccc466420f8936)))) (q (q (q (w 0x8c60488cde844b 0x8fe66c80a503a9 0x2db2127c31d0601 0xcf40c342598832) (w 0x9a6219813484cb 0x389a136ccb10609 0x2043a4427b9146 0xb3e14382188507)) (q (w 0xb9e007800b1801 0xbc617382471621 0x179a179c07b0cfd 0x29403043118e6a) (w 0xc561e68a09115e 0xcc2194c11f12a5 0x139a19ec26704ba 0x327a1a8c4c9037a))) (q (q (w 0xc121bdc1b70882 0x6c427343a98bba 0x247464f43bf8992 0x295c28489ce87b7) (w 0x28dc57584f087c3 0x2eb21fcc53312be 0x10962b58bb90b76 0x10b60998a2711c9)) (q (w 0xf8651f821b07c1 0x1abc271840d0801 0x5dc35f8645092a 0x1614307443f8772) (w 0x3ce07981868883 0x20042788caf1069 0x1a2c45e85ef0bd6 0xa6c15987e9131e)))))) (q (q (q (q (q (w 0xf845cf873b1bf6 0x86c61c856b175a 0x16d42de83f90a4e 0x117e68d8309147e) (w 0x2c2b4838f0cd5 0x4d452b8011001e 0x14242de845f0fee 0x2e51f821b07f2)) (q (w 0x2d3c1fcc5c91899 0x15ac39a85bd08bf 0x257c2c485e70bbe 0x11ce2e48b4e88db) (w 0x15ac23acc4d0bd2 0x11d223cc46d0a66 0xfea23ac46d0a66 0x16ec1c583cb0c16))) (q (q (w 0x25fc4528c5e88ff 0x172434587a70e8a 0xc7c0c5803f06de 0x178c5dc85ef0612) (w 0x9cc15d829b08fe 0x163c2f482b30432 0x11e423a81e7139a 0x1f4c700846d0a62)) (q (w 0x11e42c784750566 0x2ada01fcadb072e 0x2c01f418b8146 0x21542e4885a807f) (w 0xaee349890d09ba 0x23b420685e906d6 0x2c01f84370866 0x34943fb446d8682)))) (q (q (q (w 0xdb414d8be708eb 0xd0421b843311da 0x103426e86d5116a 0x11e6219843711da) (w 0xc2423c885308e9 0x11b601f843308da 0x11d64b685c912d5 0xdaa23cc5c91015)) (q (w 0x178c15d830908ea 0x1fdc2f485bb0bde 0x10cc476840d03e6 0xd1c56142bb886e) (w 0x22d42f78b5108e6 0x31146a184dd0daa 0x23b420682bb189a 0x110215dc4370866))) (q (q (w 0x10bc3fb84cb0b76 0xfc23682bb0cf2 0xaee56d8a2d0016 0x2332236c5091929) (w 0x1ec16383971622 0x229433e8c3d065e 0x9ae13583411876 0x1dd43d0849d0f3d)) (q (w 0x2dac1b5868b04d6 0x17a42f7845f06be 0x10cc4768a2d0bda 0xbd41848341086e) (w 0x125423684410bc6 0x9ae01f800b0576 0x2d545dc81c70309 0xa456c42bb815a))))) (q (q (q (q (w 0x117e0048aa08883 0x2cba239c453128d 0x110422f8473001a 0x10dc3fb82bb0bbe) (w 0x17a42f7842f0866 0x161c2c28a2d0cf2 0x178c18f83190bbe 0x2c01f826b08da)) (q (w 0x20cc2f48d8c807f 0x1a52005c00b007e 0xa8c41b42bb8546 0x11061568580885f) (w 0x1aaa22fc24719b9 0x10dc2c7446d8772 0x11d648e8e1288e7 0x293a23fc49b09b5))) (q (q (w 0x22e40bb448f8772 0x134e34588da8957 0x5a226bc52b0b21 0xc24487452381fa) (w 0x236c04689be8a53 0x108c26e452b8546 0x153e24e84868a97 0x11d22aec2ad1b39)) (q (w 0xd645aa44758376 0x26ec273456386b6 0x105420886a28b1b 0x153e094854e8b43) (w 0x29ca2d7ce5f09c5 0x220c41b8b650772 0x63c3ca45b58e92 0x81c2fa8d8a8b97)))) (q (q (q (w 0x10122eac3050ba3 0x212434583b912aa 0x17e42fd836f1106 0xa6c41b8749032e) (w 0xa4c03d80a50122 0x253c3d583090532 0x17862e8824b0baa 0x182e2e889d51af5)) (q (w 0x27546c5802712cd 0x182c18e8d470486 0xb4c38282cd0baa 0x351a2eac5d10bc2) (w 0xc1a18dc3170636 0x203a2e8c5d10baa 0xf422eac8490266 0x20821e8c5ed0bd6))) (q (q (w 0x15061b883730a82 0x2e722f0c5c90041 0x6ec274460b8372 0x4fc0b344e98992) (w 0x217c5a6883c8c1b 0xab4455872a8c43 0x18be15987768c4f 0xb361668ded0526)) (q (w 0x1e82312c6251091 0x18c66af8763032a 0x18de1b68923199d 0x54a323c2a3136d) (w 0x92c16646498ce2 0x194614c8218859b 0x9f232fc46b08b9 0x34241b6427d8492))))))))) (q (q (q (q (q (q (q (q (w 0x1a3e32f85e28cf7 0x214a34dcbb30f41 0x2fdc42c46ab95f2 0xee44b046b596ca) (w 0x126c24746b790ae 0x20b46d18782891f 0x201441f885710be 0x19e464746b99312)) (q (w 0x1eac04686248d77 0x189641b888f0f16 0x5da36ec1b71b51 0x862000c1330002) (w 0x322c09a46f18562 0x106c20146f383e6 0x15fc1d180da8df7 0x4440688a088dfb))) (q (q (w 0x2d54100819c8223 0x1c5e24d8a6a833b 0x2752395c5171495 0x944ea47338052) (w 0x1d2e05481868e6b 0x2dd23b7c5330b21 0xe4c1c5478d829a 0xfe1fe803e8fb3)) (q (w 0x33a3f4c5071aad 0xe1425f47eb8546 0x176e0a485da897f 0x2e5a3f8c0091761) (w 0x91403147f9826e 0x1ef625187bc80c7 0x2b42408ce0113ed 0x5cc6c948258cf2)))) (q (q (q (w 0x212e1c08dd89073 0x383a42dc009126d 0x19e44f041998332 0x34e0f580d290db) (w 0x12a342c6790d09 0x14542a8404b84ba 0x2c4402c84f50b16 0xacc12382930ace)) (q (w 0x154612682948a2b 0x309a2b3c3891095 0xac4069426d84da 0xa84455817681a7) (w 0x1b9c144458b80fe 0x4a43c146e78a8a 0x306423388869097 0x22543c7874d109a))) (q (q (w 0x21be2f4886e88cf 0x317243ec5c50f5d 0x22162458483023e 0x1ec2395c3ad0e55) (w 0x20c3a4488b9ace 0x30fc0998a729127 0x225e39f83fd107e 0x5c2451cdd710a9)) (q (w 0x5460ab8151009e 0x205213bc27702d5 0x1ec4444884f05be 0x337c10c48ab907a) (w 0x1d3c232873c9173 0x11943d848d18e6e 0x2002473c79f0f32 0x23c63ce882b0266))))) (q (q (q (q (w 0x30122dac5b51091 0x27a461e490f8266 0x365c0bb49179876 0x87c51a4923987a) (w 0x55e02a8156926f 0x22244a5c3b90859 0x1ec44abc84f102a 0x225c402495b907a)) (q (w 0x225e3d0882d10ae 0x2c6004800d0161 0x2d0c10c82430531 0x2f0c427496580f6) (w 0x259404688b892db 0x25b4310496580f6 0x3742310c83d111e 0x23524b9c18902da))) (q (q (w 0x25e60998dbb19fe 0x25ee65d863f145d 0x1e8441f86b71059 0x2d0c4d988f88d6f) (w 0x261e1198e649303 0x23424cfc40d0269 0x301a468c73f16ca 0x1e7c3cc8c2f0472)) (q (w 0xab439849a18f3a 0x1e82473c8e70f56 0x126c41e49bd98ae 0x1eac0468836937f) (w 0x27ac4548a62938f 0x1dec1aa881493ab 0x5440b5496992d2 0x26fe4df882a82a3)))) (q (q (q (w 0xa62317c2b70c5d 0x6bc54e423f847e 0x15fc20b8d6a93af 0xd2449649df8b06) (w 0x35c0dc89f0925b 0x144c27149e181b2 0x10cc25f8a3f071e 0xa8c10c438f8a4e)) (q (w 0x1e0c0d1873e897f 0x105c40745139a7a 0x1dbe15b876e93d3 0x136c26f841318cd) (w 0x27de1a48e1093e3 0x27f63a983130f5d 0xda2130c3a104c1 0x1c9445a8985196a))) (q (q (w 0x3f430643698e52 0x182434183308743 0x1a0e49e81c08c1b 0x17f2392c57709c5) (w 0x8e46654a0f82f6 0x2e4c10c873111da 0x139251ac07b018a 0x2e0c6f2838d1602)) (q (w 0xa8451a89a50312 0x2e4c10c87310472 0x13963d2807b018a 0x1e94205838d0f2d) (w 0x13d43d4845b09ca 0x2c041c5896907ea 0x17d43cc838d0982 0x2bc3d28153072a)))))) (q (q (q (q (q (w 0x1b6402c8b93018a 0x26e2057c45b072e 0x1e940a9840b07d6 0x1e644b484e487d7) (w 0x17c43d485f508b6 0x26ec0bd8b010982 0x11a41f543f58f4a 0xfd41c080ae87d7)) (q (w 0x6245ec40af87d6 0x177c27583090b52 0x2cb43ba8d450bce 0x12dc3d883ab075a) (w 0x12d44dd84b30962 0x12543d280af02f6 0xfae18f89fa815f 0x26d43cc85f90f51))) (q (q (w 0x1a3449487211552 0xfac3398a830d16 0x2bc56987ab104a 0xd544dd879f092a) (w 0x13043d88b010eea 0xe540bd43f58f4a 0xfd443e87ad0963 0x178a1fac7a51376)) (q (w 0xfd467c44b3863e 0x63c3c240af815e 0xea448043f5815e 0xdfc2788baf040e) (w 0x7c41c285c1084e 0x139c2f680d10582 0x17ac27185e90c1e 0x1e7a1d4c27104ea)))) (q (q (q (w 0x2eea213c7a90cda 0x7cc0f583b115e2 0x7cc1d5838a83d7 0x13945718d7489cb) (w 0xea40f582c11202 0x17a42f584f10c1e 0x9d427184e701a2 0x2b8c6ca41eb84e2)) (q (w 0x7c40f58ba10b0e 0x138c2f4860f03e6 0x13020f5c27104ea 0x7c60f581f3075a) (w 0x39721d4c5e11089 0x1dea0f5c1eb03e2 0x13020f8c127188e 0x200a272c4c90f0a))) (q (q (w 0x1dfa0f8cc3b03e2 0x8e441a44f5868e 0x16602c83fa8b0f 0x2f22e0c1970c4d) (w 0x208c4d98749032e 0x1e2a313c7d510d2 0x11020c7c7ab031e 0xa8c2c044418836)) (q (w 0x137413084da8f2f 0x1a2c365836d06d6 0xd1c32088a50c72 0x38c1708a6e84c3) (w 0x5741b5836d04b6 0x38e31e88b502be 0x2b5212dc5f302f5 0x24ec3a242e18b2a))))) (q (q (q (q (w 0x1cb23d2c74d0b8e 0x1d04071819f0966 0xb1c2d485990f4a 0x188c38f87190c0e) (w 0x2eac10c86c51252 0x128c3de81290472 0xfc44fa40e386aa 0x18ac2c144b3973e)) (q (w 0x172a1d3c3a5074e 0x162a2e5c34711f6 0x6943b1462b832e 0x67c3c147418ea2) (w 0x1eb652a83308f4b 0x2e2a3dece2d1375 0x1da43a28e2d08de 0x15ec431819f0346))) (q (q (w 0x38fc2fb887888df 0x6243c3888106aa 0x33542ef48fb89d6 0x23ec23783b102c6) (w 0x12d44408355092a 0x218c4dd84b70f0e 0x14c40c48e108763 0xd541d8887b123a)) (q (w 0x12dc4dd88810f0e 0xec624a8863096a 0x11be3a481970f55 0x65c396874308e9) (w 0x4f40c048fb832a 0x28d6099848a9373 0x28de150807f0179 0x28e644083550f0d)))) (q (q (q (w 0x290e3a4807f0f55 0xc14183822d1825 0x17d46124a4f8a0a 0x202c020888094a3) (w 0x295640f886110aa 0x36da52bc00917ad 0x26a2531cd4500fe 0xa8c3f949a9800e)) (q (w 0x90c15982928fe7 0x26742754a6b840a 0xfd44ce4a6f8cf2 0x62471684eb09ce) (w 0xfd66e886731706 0x13aa4cec5c50041 0x22bc0304a858312 0x24c50483cb00d6))) (q (q (w 0x2a1e050821880d7 0x1e1a54acc890431 0x7b41624aab8b92 0x14641168bee858b) (w 0x14662f98020845b 0x82558cca31025 0x17d40104ab78be2 0xd961b289ea9573)) (q (w 0x1ad255fc5e90041 0x1d1a561c40d09c6 0x29745964ac5855a 0x2cf2568cbe70966) (w 0xc4256ecc151822 0x11444e743118a66 0x2bae590872c95bf 0x1b2434480410e1d))))))) (q (q (q (q (q (q (w 0x1cfa364c9350e0a 0x1cba578c6b51642 0x259a071c73d01c6 0x6c44cb4af78496) (w 0x2c260db8c7095f3 0x1f2585c1b50301 0x301c3e8402b8056 0x137203ec1cb039e)) (q (w 0x6244bc41cf8d3a 0x1a761fe817b09ce 0x25e622d80a50e19 0x217472a8cc50d7d) (w 0x3212587c84d0f5e 0x1a745874b19837a 0x17cc409884d0266 0x221c3d785f50bd2))) (q (q (w 0x22444bc883b00f6 0x28422d870c8d3b 0x252a34ec8910d3a 0x204c41d884d032e) (w 0x2ac22b87af0e9a 0x1a7405380970e6a 0xa54443889100f6 0xdb411989ad0536)) (q (w 0x2294497868b0662 0x1a7619388870c82 0x1b0c22b890f1099 0x221c3d7883b10fe) (w 0x223421b8a089123 0x31dc3fd8c5314c6 0x1fee1b6829b00b6 0x26b446b83250601)))) (q (q (q (w 0x1a2c33e83310466 0xb2c08782db160a 0x1431a8675021a 0x209c3ee82c701ce) (w 0x1fb2002c03b064e 0x114442e8be5092a 0x1fec2f9884d05c6 0x1a0433e86c30d16)) (q (w 0x21cc3868005065e 0xe5c00c85950f5e 0x5dc0ba889108b6 0x221c3d785950d3a) (w 0x17cc42640059aea 0xd246f4410d8266 0x163d7810d000a 0x43615289450a95))) (q (q (w 0x5a152c91d0b19 0x29a41a980e50262 0xdb40bc8177017e 0x10c43168721131e) (w 0x137436a86cd116a 0x5e03f82a10936 0xc8a171c1390ca9 0xbb449d458d9262)) (q (w 0x3c60788e848c6b 0x2b1a32ac52716b1 0x22a45034675840e 0x204270469d8d8e) (w 0x224666b83608ff7 0x1dc2454c8b10ee1 0x17d44ce48b18b8a 0x24c62e2851891af))))) (q (q (q (q (w 0x1b142c788b514bd 0x296c09484870aa6 0x2a0a4a2c3490946 0x1ca41b488b506ce) (w 0x2d221b3c5d30c0a 0x173e30286910b9e 0x17842e9c4511741 0x2b524bcc7690ece)) (q (w 0x1d9c4bc8e5f04b6 0x28c0e049799152 0x26b422d8756935b 0x13541f4840b018e) (w 0x1a9458089070716 0x10cc1cb838d1cd6 0x1a94234876712f2 0x11a63b485e112f2))) (q (q (w 0x12c40108ad31161 0x1d9c27183911376 0x39ec67244d588d2 0x13544e7845108d2) (w 0x13562f484698ece 0x1354352c5e10ed1 0x2e8410d88b092f3 0x11a43b383910982)) (q (w 0x11a626a802112f2 0x135633a839b0ead 0xe5c3c687331b85 0x2fe44a784690eae) (w 0x22c622d85e08f1b 0x253c26a87690f1a 0x1da439985e089ab 0x1cce0a287570736)))) (q (q (q (w 0x251c05983950fe1 0x1ccc0c3878d804e 0x1d5a399c4d5016e 0x23243ab4979804e) (w 0x1ccc39681b7153a 0x26b60a481808e67 0x17a43b94a078e66 0x298e3598acc94bf)) (q (w 0x1d7c20d8ad38236 0x524151807b0146 0x1cb45038bcf0312 0x1ccc003814913b6) (w 0x11a43b684d50eb2 0x14f42f5876a89ab 0x1dcc271840d0fae 0x122c54584950946))) (q (q (w 0xd1c3458b1d1252 0x1d843a882ad1656 0x52c09c872d0312 0x61c36e8185023e) (w 0x1db400684d50eb6 0x46c359473388d2 0x276e0c08acd0312 0x1d7c3ac89ab0836)) (q (w 0x28c05080550e5a 0x1db4399807b011e 0x6dc059473388d2 0x9c6c18181072a) (w 0x281e13f873309aa 0x2b324bcc45b12f1 0x1d44595868b12aa 0x1cb43af81b10836)))))) (q (q (q (q (q (w 0x86458489530302 0x11a43b68979140e 0x25e639984d50eb6 0x11a43b682ad030e) (w 0x5fc1518978940f 0x1cb45fc81b70eb2 0x5fe234876d140e 0x1a924bcc0f50ead)) (q (w 0x1d5c0aa839b08ae 0x1ccc0c281b101ea 0x25e222bc17f09aa 0x1ccc0bf8457004e) (w 0x160c2648bc882ff 0x1db41a383630ea2 0x3964273436388d2 0x5fc3b381890ce6))) (q (q (w 0x10c1648cec88af 0x1a64021c3310032 0x13560928a030646 0x298428d8a4113a1) (w 0x1cb427182ad081a 0x13543a88b191cb2 0x2a0c34588a50cfa 0x1d743aa87730692)) (q (w 0x1d4c234876d0ece 0x115c2e2877102fe 0x135601085c90ed2 0x1f7c3ac8c4f0ec1) (w 0x160c28d8ae31202 0x1db4156817f0ea6 0x229c1b7469988d2 0x1cce38088b5146e)))) (q (q (q (w 0x10343b584f10d32 0x1cb427185eb055a 0x1d743aa8b190992 0x11a43b687670eca) (w 0x1a6622b817f0ea6 0x280c1918043065d 0x2a0c34588a50cfa 0x1a643a88347024a)) (q (w 0x1da43b8845709aa 0x1d743aa85c90b8a 0x5fc3a984690eda 0x2c62021c75b0042) (w 0x1d4c0cb872d0ece 0x12c2191c17f0ce6 0x12544fb852d1376 0x12c62f9876088af))) (q (q (w 0x2e2c3af872d0ff6 0x179c2db83090fda 0x5fc3a987670bbe 0x138c3ad80430646) (w 0x2e2c156872c89ab 0x135428d845114c2 0x1dcc22b84e3081a 0xc8c3ad87670bd2)) (q (w 0x115e234876d0086 0x37042aa84f30ed5 0x261414d82290afe 0x81c3ab8691178e) (w 0x1db41a4845b1506 0x11a41cd8a5f0a36 0x115c3ad80430646 0x115e2f480428453))))) (q (q (q (q (w 0x1dac3af8e270961 0x2d6c1ca84ef0dca 0x2a0c10389010d16 0x8a422b87730692) (w 0x1db402183230eb6 0x32ec258422988d2 0x12c41ca875e8963 0x1dcc363868b114a)) (q (w 0x8a43ac82a308ae 0xc8c3ad817f0ea6 0x8a6234876d0086 0x10d4271849517c9) (w 0x1d4c3b08c610e5a 0x2294191875b02fe 0x115e02185f31252 0x250c1b1851d0ee1))) (q (q (w 0x314c1b787730612 0x115c34586f70d8e 0x10c191875b0546 0x8a43b484690eda) (w 0x115e11488a886c7 0x1fb424a8aa714bd 0x1a2c38f84570ace 0x10c3ad84690ece)) (q (w 0x102a22bc2290646 0x17cc052876118d6 0x12541cb845b0eae 0x1d9c2b387ed02a6) (w 0x10c3ad817f0ea6 0xd8c10c822908d2 0x2baa1b1c4571252 0x138c3b9840d1716)))) (q (q (q (w 0x17c43b5825b0bd2 0x171c3b8856706c6 0x1db4191875b0ece 0x10c114876908d2) (w 0x8a62fc876a8087 0x10a12dc721136a 0x24cc11443238bea 0x11a43b683950ebe)) (q (w 0x1a943b084950086 0x1da2114c3230ee6 0x8a44dd85e10722 0x1a32114c7670646) (w 0x12543b68a8304b6 0x12dc33986a50ee6 0x96e021817f08d2 0xeb42e289d10ee1))) (q (q (w 0x49c3a88b010986 0x1d9c010825b0ec2 0xc8c114817f0ea6 0xc8c72c86a48453) (w 0x1dcc11483550ea2 0x8a602185ef0ece 0x26da12dc5ef0085 0x8621b1c2ad0e66)) (q (w 0x1d5c3eb82a315ee 0x3243a8845306aa 0xd8c3968b191716 0xe6c2fc876b0aaa) (w 0x62419185e10ed2 0x1d5427184e7081a 0x1d4c3b387650eba 0x11a43b6804302fe)))))))) (q (q (q (q (q (q (w 0x10e114825b0ee6 0x5fe1b683690b9d 0x112a114c0810805 0x126c70c425b87de) (w 0x125c24c89408647 0x2a744cb8e4486c7 0x1d8c3a08d5f0312 0x20441d43699bea)) (q (w 0x10cc205444b8e9a 0x12c61d6853688af 0x130e0bd83ad1375 0x13562fa89671ae9) (w 0x2b1c38644ef814a 0x13546ba80ab040e 0x1c4226ac4ef0bea 0xb566ba82d516ee))) (q (q (w 0x81c563839b0e19 0x30945f742d585aa 0x21cc1668207126e 0x81c149893b040e) (w 0xb3663982d50bea 0xb4c2fa893b1ae9 0x28605080a70e1a 0x25e04b80910e19)) (q (w 0x92c0e9828d170d 0x74a146c2cd1aea 0xa34166824b0e6a 0x28605080b70162) (w 0xb340e9c291158d 0x25e050874d012e 0x1352050c45b0041 0x294055870d03a6)))) (q (q (q (w 0x16e456e4097812e 0x2bc65f41d3826a 0x1cb2166c91d051b 0x1d4a16ac731032a) (w 0xb5616a81a7032e 0x116e0998349065d 0x20da26ac2b31811 0x165416c44ef9126)) (q (w 0xb46168802085b3 0x13c2279c4f30041 0x169c01044f18b2a 0x11762ca845c8a3b) (w 0x82228c4510041 0x168c010445588aa 0x168e2d280208a6f 0x17f22cfc59f0041))) (q (q (w 0x16dc01045a58b2a 0xb5e16b80208b4f 0x822dbc59513a1 0x29ec01045cf94ba) (w 0x17a62ca8aca8bc3 0x822f8c5950fdd 0x1654597456f8ade 0x17d62ca8aa08be7)) (q (w 0x2ce22fec59510d9 0x165441246998b2a 0x1c462ca8b8e8d4b 0x35d2396cabb0041) (w 0x16546c747338b2a 0x1d062ca8d2c8e6b 0x823a8cda50041 0x16546c245678ace))))) (q (q (q (q (w 0x1d5e2ca8dce8eab 0x13623accde50041 0x5ec01044d98b2a 0x1a162ca868482f7) (w 0x2eba3b2c5951cf5 0x257c01047678b2a 0x170e2ca85c28fdf 0x1a3a2dcc5b90041)) (q (w 0x1bcc010468f8b2a 0x197e2ca865e8de7 0xea23fdc9a10041 0x1401043a98b2a) (w 0x209656f8020800b 0x82436c59514ad 0x2fb4010489395a2 0x16562ca899c914f))) (q (q (w 0x822e9c5d30041 0x74c01044c38986 0x8669f802083a7 0x32fa167c899059d) (w 0x238440747bd8f7a 0x211c11c892a9133 0x179a454c8031092 0x2ef449e491d87d6)) (q (w 0xc1a499c31f0bc6 0x22c442a40f381e6 0x250e07b893a9163 0xa413248b19162) (w 0x257e5f9845c84cb 0x251c132c0a704c9 0x120a4bcc1450292 0x24a41dc8563181e)))) (q (q (q (w 0x1a2c42288631102 0xdac2e48d5b0e6a 0xa4419f85ef0682 0x80422c8309051e) (w 0xb4c5638ab90bf2 0x254c0c489830cea 0x9944a388c9030e 0x1222100c94f12f2)) (q (w 0x99609484a3069a 0xac615a82b1001d 0x25321a6caf30e31 0x25340e844898272) (w 0x16c666456396ea 0x165c38e832c8e33 0x27b419645978b36 0x1bb437286230e3e))) (q (q (w 0x22041a485970a86 0x17242fd85ed1016 0x1c00684d8865b 0x83c42a454384aa) (w 0x22041bf83f10b5e 0x1b0c2a185ef1332 0x21141dc85450dd6 0x9bc28385c9065a)) (q (w 0x154c119854d0e6a 0x17d2196c54d1ab6 0x9bc128800d040e 0x17bc2a1c32d0a9a) (w 0x166e2938bfe8b2f 0x28643f485c5110e 0x13c413785970ae6 0x24ea2cbc54d065a)))))) (q (w 0x95438ec2530672 0x1534196826f0b2e 0x26641f887248b2f 0x9bc2a685430bde) (w 0xe4b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663473041492838440974),(1,36271648864107700828045351),(2,614088990132209980782552768544),(5,139104932995150),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,170157800778035604002412145835242112147473),(15,114910240563337),(16,136901345615986),(21,673463562802440916150704545799),(24,905311496300560519),(30,5111781306086415294320222111416352),(31,139104932995279),(32,2535581007247792759327057645002784),(33,15100739608),(34,100957481266341228285911116),(36,4543774787473436241304043255873672),(37,7383589410300383433029353218596896),(44,71334740861516985543000203),(46,1117024664419352673),(49,1085463729074856075),(50,8301845569073558265992),(52,72845455256518530608226440),(53,936862535705043083),(56,72845898136035275971076235),(62,1630431714076123171),(75,1116995523670302840),(76,1121528812326690992),(80,1204338),(87,1013431425616298014),(88,927828394523099279),(92,11879702697),(93,14508844018487257410486286),(94,8782530966338077492384473463119886),(96,62871780292669494613074056),(97,1121528813870031014),(98,932341339932188702),(101,71334740848004539675189385),(103,8855491099955487432747),(105,52896887902249042893193350),(109,297137347494716231541116469282),(113,539789010548616072404778049552),(117,15532383704339938705427),(118,321263112565330333312722423503567937839244),(119,8377647825138995449960361045000223),(120,136129065463146919049809389030130734678022),(121,91270136619150),(125,50180425894265383641185104880162127906),(127,8117409665079062012051),(131,7822140148965404983432),(134,279803768724034196522601160718),(136,7637740264971633303691),(141,1950085030084870158),(144,123617277192007762168791065),(145,6161464748589556432910),(154,1121528813870252205),(168,4462669911486872350414054800654482),(169,1026944424327389391),(171,8043618172539877081231),(173,136905305669785),(176,4169401058206027087886),(177,11806479219253095694365),(189,121510666289266),(190,123707608785053),(191,37783396483989134968750112),(193,986376289995858059),(197,986402681496264843),(198,12986944727088460570656),(199,1080950782457413665),(200,3579078221848289452046),(201,8486484144393913065499),(204,3579082724898160984081),(206,70730573000521916825854124),(208,8855139800492855271457),(230,747786512751789650465547075598),(231,34155991763780352531103776),(232,91819019944070),(233,75264524642111066337509490),(234,98416089710726),(235,124804368777350),(239,18943669410322359421730862438394748962),(241,14905419600110310195234),(242,92918531571846),(243,95117554827398),(244,99515601338502),(245,1139547610023338157),(248,8043618172539943247899),(251,194621209362531),(254,1324083581899038726),(255,1324114368224616454),(256,12550791327),(260,1040428282691068039),(262,1035923583082487942),(263,1558314197057232970),(264,279806791223248854758038175773),(268,1425454),(269,1139547611097522389),(273,126455515504777),(274,126455783997583),(276,1504246261308710929),(278,9150666051479267647654),(279,128103306305670),(280,842269349196734603),(282,2170465435547780508135207559380998),(286,13355924648406880313355),(287,7637758287067730985106),(288,10994736881380184383498),(295,16711565481),(296,1053944579064430763),(297,1053937981860438154),(298,1053944578930204810),(300,29319845682389374684241934),(301,1080985420631228560),(303,981871590654828571),(304,47688082829932397457917331615655370778),(306,940939013525403961419945697309),(308,9187564043226247192749),(309,9335174030109292347470),(310,102816686530715),(315,623988277582909994478114914452),(317,106692315775975040398090319),(318,71333560175304735051579531),(320,94902890714776554564698127),(321,8855085735304879136783),(325,828760199850746027),(326,8301935639966459764766),(338,1085492869623144608),(340,139103322202320),(343,2271877479334687806636249575604240),(344,8412526042863006523531),(349,4169432579003828789280),(352,131953275027600),(353,37782510941183409924735008),(354,131953543487632),(357,1378164161628233746),(358,72846082387277389140992030),(359,11142617126028152455182),(360,12148170866),(362,86871620321313),(363,12013690994),(364,837768498751094899),(366,34458075464564892649193495),(367,2312459644815663563120083462258719),(368,1135044011469906035),(369,788217906391654539),(371,8412526041763293757582),(373,517249969341432039186687935647780430217282),(375,1548469),(376,72846451628415734097707150),(377,43223045924703183296651290),(385,4169216388078565064718),(392,136905372598441),(394,8080610766818475344011),(397,1080965626938466416),(401,37782510941175713343291418),(404,113811198828571),(406,1067479569349828723),(409,94904624852840169098043423),(414,1414190210337841178),(422,4612100399624844886045),(424,139103321694353),(433,117269494288334069109948482),(434,2535566147433517388745280015540250),(435,69820078313760946794233913),(436,123155503128600),(445,1139536065151099025),(446,1589803657770303514),(455,75264524660127115457077455),(464,56826413324833400894414988),(467,279801350429790208583092281358),(468,126458467868762),(472,75264118786715999410110511),(474,131957033582760),(479,139103321710749),(480,9187564032779745624237),(481,262466865186225991416331452422),(482,12175328519691929477130),(483,29319808703324588007989274),(487,856729469220213219242592034847),(488,139101912785034),(491,1121528813802946734),(493,1139543212178546848),(496,9335174030111239102689),(497,18777373921608059924081185396179214370),(500,15101173963),(501,136904835915929),(506,10604478497),(507,557139818393957665187208216715),(508,1035926881885814899),(515,1026944423991804107),(530,76473745654651475627057297),(531,38884340833215619192012538881155252238),(533,1026937277300465809),(534,3357640720225304567822),(535,1080977165501472815),(536,3547423),(543,557105359801759038414996586510),(544,1657386792527716369),(549,9150512881256066441231),(552,1745010),(554,14295392370),(555,1085491219147604110),(557,11585118278274758623263),(558,119860995702899),(559,1058442131310518414),(561,6368958896100940945220405467365416),(562,37782510941179011878223904),(563,41875712484228386209494762579682394143),(564,132506251886616),(566,309519165923762285324668370958),(567,1080950781652107297),(568,465519862336850895076083253388),(569,1085497266461343889),(570,1085492869622636697),(572,126456320385082),(575,12987070831177367224352),(580,96217939026059),(583,37782879903088132489469969),(595,123314123386407213708361757),(597,2066251526631850197006),(599,2515266406971510306941989988876316),(600,136355080093864),(601,1121528813870227632),(604,1139536064883155144),(605,1026942225773822109),(606,3481963),(607,11677868081),(608,1139536065151606984),(609,8597209682773582397554),(610,3481903),(611,981871590655082529),(613,1139536064882999453),(614,2744641),(615,1135033015212941530),(616,1135030266232520860),(617,1855545172642095136),(618,1085496714558021798),(619,1085494517749383337),(620,8486484171884657164403),(624,37782289436121743336136718),(626,1139534415615557660),(628,1139534414742790297),(631,8855364976076176875535),(632,15705333875),(633,129208120270962),(634,927827290380279867),(635,12349513875),(637,2535581004225145997741678519263246),(649,123155772473377),(650,1085496714558021771),(652,1794162),(654,15235178610),(657,66496823744058005826723980),(658,13282196222757367775272),(660,55916988558237004380626976),(661,34155069241904340769439775),(666,1080992019110232232),(667,16443138162),(668,1292566082363850778),(672,199027308986435),(673,8744684534727623925875),(676,10738720915),(677,12987016787981905428497),(679,12765583798203610259485),(680,1058448728581857422),(684,13577366650333038239821),(686,13577366650333239713809),(687,307042076882487431396084695084),(688,13429788193594314162220),(689,788221754682327186),(691,1121528264047370354),(695,16711590002),(696,1040456873348898961),(697,1135039063399415980),(698,1080994218401956011),(699,1135037413930541228),(700,76171182131349388753494155),(702,111234162421339913628229664),(706,1121530463809020113),(707,8634004010904221769771),(709,2213820975621899239441),(710,11621714496409299034126),(714,991347),(715,1067466372861026410),(717,136905372786869),(719,2007154),(720,123314603015258981840576578),(721,1466482),(722,1135035763589070963),(723,136905641074802),(727,8486529218330452672712),(728,4427745561524495081490),(729,13724936103172250435636),(730,39881586497198852799296118438804840474),(731,1135044010866016371),(732,1121528813870030962),(736,4169319978016350355473),(737,138554908246131),(741,2176968025368684634138),(743,1121528813870293106),(744,131953946124400),(745,1085492869623152754),(746,8855419042361449373723),(749,842260551895662620),(752,12349235314),(756,127006076362867),(760,1135044009322422387),(761,8486340039104395264115),(762,102265722650739),(766,76171514195260713998024819),(773,905309847033118865),(774,37782916774041237999403034),(776,14351864145614343323654),(777,87971601817739),(778,14499438098204019736582),(779,14315123789751604543522),(780,14942159955973048975366),(781,15089733908562725388294),(782,15089887040847405711394),(783,1445717610041507888),(784,6774948801943641015287354764525582),(785,3547451),(786,41875550224951558840868848560834469920),(787,130875075059018910893596686),(788,3481873),(789,270241818246070289),(790,3547409),(791,8892357563211104788655),(792,123155906756641),(793,1765424249612419078),(794,127006009630895),(795,37783211944481457986469920),(796,3416349),(797,1558298803491528733),(798,3547421),(799,3023135),(803,13577366650333239574575),(804,626472924366146538419389079759),(805,14647165183078376472610),(806,2515266397298923014271456770277404),(807,14499591248083033849922),(808,93469629595694),(809,215512333041766),(810,76171514199766513923522731),(811,3186983),(814,3350823),(815,134704805331059),(816,3219755),(818,3350827),(819,1657386792527921199),(821,7822338331537795268742),(822,264946674421302480245042307086),(823,34155991687194967395319822),(824,1139547611030405333),(825,86871888822305),(826,127006143799443),(828,2040037),(829,96723363809133163582980128),(830,3383611),(831,32340979549718945017839630),(833,9187280277962319167632),(834,76171514195260714602004595),(835,3350845),(836,80273610948675),(839,1121516166331908211),(842,4169432579003828797472),(843,3187043),(844,8486340039104395337843),(845,9298167939323516395550),(846,309514329630111443708645998618),(847,224308426063974),(848,14942313105852063088706),(849,15052993570294320398402),(850,1135044010866090099),(851,3219787),(853,125909115060257),(855,3481935),(856,3514703),(858,1080987069696835665),(859,38884462676264129894350790795062362126),(860,5111746643766496111482519551737903),(861,1121520016501768337),(862,16711614581),(863,264946977058585738679398121486),(865,3514715),(867,1441220604195110944),(868,41875550224929795667250472380984057888),(872,3023201),(873,3219811),(875,3252597),(876,711649014735487006),(877,3383655),(878,123705729630353),(882,3383659),(883,32644945066118975328665614),(884,3948044635120968745002),(888,97318390079534),(889,9187564043226246914162),(890,1035908187906162790),(893,1504264403250454542),(894,500915584819737903047902408737638804979746),(897,3416435),(898,1080944184179867760),(899,297140974714950986839901093940),(900,1562782060006080538),(901,702641815480746012),(902,1116972981198831736),(903,1053922586415644778),(904,623997044287575753677314777203),(905,9187577489144211177504),(906,623996742093032377856596467912),(907,37782510941167465194053646),(908,8117414163180929843339),(909,72846414644858892733243558),(910,8634116660825874063498),(912,3416445),(913,9298212975316300472413),(914,8744770114115660243059),(915,4612231007314788188192),(917,16108036263),(918,12147957874),(921,16644882547),(922,126457662562382),(928,136353267212366),(933,113810125045895),(936,828750303037988978),(938,1035930180554637427),(939,12483608691),(940,1026944424126046322),(946,1135044011470151795),(947,8486484175187219120243),(951,1121528812326477993),(955,1026919683100868776),(956,1360019),(966,842268797494747274),(970,1441184320109936669),(971,1657386792527724591),(978,1008892084880678937),(982,37783211921946417352228890),(985,1058460275534078091),(987,837749804301860922),(988,136903493353653),(990,1026944424796692625),(992,981864992377716826),(994,1008886590141939808),(996,132505983885488),(997,1414221546486456346),(999,1878069771875614780),(1001,15436464275),(1003,4169450593402606714912),(1004,125358554316935),(1005,139104932921525),(1007,136904768708820),(1009,1135006073687965820),(1010,1711436585662906427),(1012,130304208887976),(1013,8855491099951259574315),(1014,1026944424864284879),(1015,139104932921458),(1016,126456387977363),(1017,34155991763778153507840032),(1018,9298244509318241714379),(1019,1085492868750647503),(1020,87421711704209),(1021,7342772080645575729849003298643998),(1022,3394610770117956812831),(1032,9298244509318241820880),(1042,1085492869623062642),(1052,708167596529302768272017711126),(1061,8264843959346414444571),(1069,1035923582545551507),(1078,102266326540403),(1079,16980418674),(1086,136350045986846),(1087,1927573629823090714),(1090,104579020093099399841538122),(1093,9297870661063897899023),(1096,76171514199764861837590708),(1097,1121528813869990002),(1099,38884462676264130927647717288361721888),(1100,1080966175620202557),(1101,1504264404458922058),(1102,2213825487468602114080),(1103,136355549855856),(1104,113813011112078),(1105,1035951070201561121),(1106,3383583),(1107,11141275762),(1108,747788327911604677265011892262),(1109,343043510197258061073494111458076421120032),(1110,10551947470165694996502),(1111,114363102224523),(1112,123157047566432),(1113,136354878718048),(1114,3547457),(1115,4612208486565724749856),(1116,842268247806033966),(1117,8264979067335235330075),(1118,3383599),(1119,1585320401054597151),(1120,8486484160886587252763),(1121,132502896582795),(1122,8855473062466563088465),(1123,8855148803293056737310),(1124,102815075917971),(1125,1085463728873414795),(1126,126455783997574),(1127,126458870571104),(1128,41875550200192758055287337251053502480),(1129,11585361481450796834863),(1130,136355147202666),(1131,1532025),(1132,41875550224941885146564326238527291406),(1133,1441214006924009504),(1134,8855419025868775497821),(1135,2482463),(1136,1080949679992578107),(1137,136354878406714),(1138,10551947470165694996494),(1139,41875550185327804406229248822024077342),(1140,11142315338119512449038),(1141,1058442681200550027),(1142,123155906691105),(1143,123705729622158),(1144,8043708259925788049435),(1145,136351858401432),(1146,109962371203209),(1147,8892366596800853450886),(1148,14508844018487257410519054),(1149,8892344039765488967711),(1150,37782510797050629058805791),(1151,14508844000472858901004302),(1152,127558852821167),(1153,2213825479221526577166),(1154,3121505),(1155,132506252337312),(1156,3579082731498519478304),(1157,309517654212945806846964482062),(1158,3514721),(1159,12765628834200219508767),(1160,1445708812874547232),(1161,3579082725449796026397),(1162,2213825487468333629454),(1163,539789007449265794708884676622),(1164,194069171658766),(1165,3579082725451138072590),(1166,136904701313177),(1167,31738103154494604124217358),(1168,1292586425543950368),(1169,86446239720617418101612558),(1170,1932159145617358880),(1171,3579082729847909646368),(1172,3383643),(1173,1360149213027319846),(1174,4612172457768638611488),(1175,3416379),(1176,1794169),(1177,16711631001),(1178,1134987379708313724),(1179,1450153),(1180,3547439),(1181,15503605935),(1182,16711565465),(1183,932347937941610635),(1184,14315123807345938333762),(1185,15503581331),(1186,596749967690269139897831129117),(1187,9799024774),(1188,842260551895662682),(1189,32342123337929553864810510),(1190,96217939001483),(1192,176476985614350),(1193,113811198828698),(1194,3383631),(1195,5111746641951926421085856739876878),(1196,3416411),(1197,5111746641952664570115418902233102),(1198,9298280537558256320614),(1199,72543851193608898044100723),(1200,24181431311140196295327758),(1201,157785287942158),(1202,510087819850964791080725504015),(1203,127005338452110),(1204,138550948626493),(1205,1035930179346415677),(1206,9298212975317508284491),(1207,616566985867709923647262523424),(1208,2066251526631850164238),(1209,67707963312575267686416417),(1210,842269899086766219),(1211,932347939015483531),(1213,2292179709580933188938399540838431),(1214,623996742093032377854448730280),(1215,8486340030308973068315),(1216,4868288383930469227183953877917722),(1217,12550865043),(1218,3481969),(1219,792676968012324879),(1220,1135030266030686301),(1221,1080987070167130256),(1222,6369300612288459074867893543829551),(1223,1441182670238515217),(1224,2066251534878657216526),(1225,87421711761561),(1226,8892393620597372199057),(1227,87971601817747),(1228,1135037413930401964),(1229,8523183924977911201818),(1231,1121528813869965393),(1233,11142315338119445266446),(1234,2213825487468602064910),(1235,8265127720761850642528),(1236,1053956124741853319),(1237,131953073455153),(1238,102815075917963),(1239,623997044324487280414646984908),(1240,3416427),(1241,131951059410991),(1242,14020088508102268911676),(1243,13577366650333239574576),(1244,120407261962397),(1245,1026944424931451080),(1246,8265069173412978876431),(1247,9298140911124588765262),(1248,981886983818403978),(1249,27808651491857247890653210),(1250,123615100291544634567647238),(1251,8855364983772758269967),(1252,16711614569),(1253,16710967353),(1254,114363102126219),(1255,1085492869623087313),(1257,720663361889640587),(1258,309517351944682996629378424861),(1259,87421711687815),(1260,1950091627960090650),(1261,48060483287187616357015566),(1262,13577312604388663763017),(1263,7464550728467797728579036809797680),(1264,62870636630565721639862412),(1265,5111746641952664380945541043281967),(1266,1035941177415950490),(1267,18136064199188913963876366),(1268,8855274878243026100282),(1269,1441220603993653277),(1271,13356005721448725102666),(1272,8276094665860160089353458796740640),(1273,12416385161),(1274,1121528813870252208),(1276,32342381650910976294740015),(1277,15638257848),(1278,1116979579207491614),(1279,29319698112917294823981070),(1280,16711590054),(1282,15200626076826045120544),(1284,114363102093451),(1285,3579082731499056005146),(1286,96217938993297),(1287,9298212976973084999866),(1288,3579064711052628934688),(1289,34156139369260889183739936),(1290,1441220603993825312),(1291,1135039612953682121),(1292,132506655146153),(1293,12987052816778052313120),(1294,36573953943844320935542831),(1295,37782916796576828322414617),(1296,7637740263871517638790),(1297,1950127361886519325),(1298,1441220608355901472),(1299,157786026098714),(1300,1558314196654088221),(1301,136905641238759),(1302,16712081577),(1303,13577312604388260962351),(1304,1562802403186180128),(1305,15906644173),(1306,1558295503815794719),(1307,1072086299601811589398001868817),(1308,1135033560404377661),(1309,5132014178744612506526785484234889),(1310,297137347494716228791800496162),(1311,136905574195431),(1313,8855148803294063091727),(1314,7674566194725924208775),(1315,2951834853758357159953),(1316,1085495067303846033),(1317,1080992019110232231),(1318,29319845736435871566487583),(1319,128105655402662),(1320,1859771),(1321,190225914232923),(1322,5111736740245000817941403268407328),(1324,15089999657227509891106),(1325,4612172457219889520669),(1328,37783101295536165739692064),(1329,1945642460533882959),(1330,4169450606598088679498),(1331,1589839391898402848),(1332,14020966716625668972576),(1333,1085470326278955143),(1334,8117414157133615824923),(1335,136904298463377),(1336,14315123789751940145186),(1337,24181431311140196295327761),(1338,981886983818403975),(1339,34155069322960886986653713),(1340,1121528813668892856),(1342,940906974040123966614305194043),(1343,136904701239449),(1344,9298244509318174744777),(1345,1441278881935360032),(1346,15101198369),(1347,87420772114478),(1348,932325396946477102),(1350,563013731203112989),(1351,414381198799355918),(1352,2213861508018545573910),(1353,544757697290793403921059741836),(1354,93468018221102),(1355,55613945279942773631615007),(1356,227055325896730),(1357,277331515939597768003812868140),(1358,87971601719431),(1359,123705729687694),(1361,1445724207648178236),(1362,13577366650333239771216),(1363,114859759901061978576609312),(1364,1558314196654317597),(1365,126454307119132),(1366,127558852821031),(1367,34155733486844772637818912),(1368,41210814413745933865844880046157168666),(1369,14020088509751939129436),(1370,277331515939561726010775109666),(1371,1925234),(1372,1532018),(1374,127008761258150),(1375,2072690),(1376,616566985867709923647262515232),(1377,1080984870673580113),(1378,1053921485226065969),(1379,12550717587),(1380,1008926173902356513),(1382,1504289697051574351),(1383,1085492868750647441),(1385,393711479088640953196671664142),(1387,237499880955918),(1388,9187564044322335940742),(1389,16980582581),(1390,75264524642111064458494120),(1392,1441220604195176480),(1394,126458467917914),(1395,3579082731498519134234),(1396,16711999657),(1398,92919471218833),(1399,4611951757196500664346),(1400,39881383643373516288566959917022797856),(1402,16712007833),(1404,123705729720467),(1405,15089945614031377539106),(1406,72845418363038630533013646),(1407,122407096840658888262115334),(1408,1026944424931295389),(1409,1026944424058880157),(1410,1441184319908610073),(1411,14905419600110645796898),(1413,123705729695897),(1414,8892168412026620747834),(1416,1085463729074946190),(1417,1013397337870123150),(1418,10738720903),(1419,94905289007702009469853725),(1420,125359426347153),(1421,1657454962584191024),(1422,2213875027614258954266),(1423,8633913992245169840270),(1424,37783101309046964621672465),(1425,15503655087),(1426,788210208669253766),(1427,981868288160776225),(1428,1008926719497068587),(1429,1441184319573041169),(1432,11031603344631304355874),(1433,72543814313632103021019278),(1434,15369625702),(1435,936862535705018507),(1437,11806479189566281744401),(1438,1121528813870399654),(1439,8412728729037641613469),(1441,927828394320977935),(1442,13577312602188029493265),(1446,12322934001327489499150),(1448,837768498281513018),(1449,96218006151303),(1450,8412526042313250930856),(1451,810742502202261534),(1454,1504246261308842015),(1457,6862977020473640075402),(1459,9298172442926029996188),(1460,8264857502583775559738),(1463,1504261105521393743),(1464,12322906976431257542670),(1465,788217355763310608),(1466,96217939001479),(1467,11946811527),(1468,87420973490319),(1469,10671571079),(1470,62266099893248066233385094),(1471,1008919576832491553),(1472,2957607),(1473,86871888756769),(1474,8855491084563197567006),(1476,127558852501670),(1477,1026944424327389329),(1478,8892141388779454971934),(1480,1008923428546789520),(1482,12987016787981905813536),(1484,1053944579802652841),(1485,8892141388778314014750),(1487,1121528814205984944),(1488,1085492869623152852),(1489,9335174030106943537182),(1490,9335174027362191507637),(1491,126454441336862),(1492,8634058098081557733406),(1494,1121528812594897041),(1497,9298140884736309698590),(1498,8043694749126906568850),(1499,1013423729169260689),(1500,9335151509361906786461),(1502,16443195571),(1507,96768768655499),(1509,129203220398110),(1510,129203220455454),(1511,102815008669830),(1512,37782510941179011878223901),(1513,12987016787981637378080),(1514,1589821252104052765),(1518,1085487920612253835),(1519,9298086833846011830353),(1520,8744810635517526139046),(1521,138553901154425),(1522,1558296054712459295),(1523,16175112368),(1524,11843372707404541820988),(1525,309519165923789313519502458912),(1528,101165808476307),(1530,101166815002762),(1532,123706803478673),(1533,87421711687819),(1535,16712007861),(1537,932346289680801930),(1540,1058442681200779430),(1541,1026944420635943057),(1542,62871780364736984255660168),(1544,124806650757288),(1545,1026923531391565992),(1546,1026919682631073959),(1549,1012654900665982928595003260938),(1550,1085463728873414798),(1551,842272647530389658),(1553,4612231007314788180000),(1556,136903225057464),(1557,842272647530389643),(1560,86869069873182),(1561,136904432885932),(1562,810742502202212376),(1563,1026919682631098536),(1564,927840490828922958),(1567,8265123242997524987979),(1568,96218407903275),(1570,1008905284121591904),(1571,711654509138894875),(1572,225322920576877649162462814222),(1573,810742502202146832),(1574,1035926881885814886),(1576,1504245711217483807),(1577,1441214007192444960),(1578,1621361843598065703),(1580,23878056036510077672480790),(1584,86441553675605619815735313),(1585,122408351372412926619615298),(1587,123315045737123898500644930),(1591,5276039047450007519264),(1595,932341891634380939),(1597,113811266068615),(1598,12322861933837510909966),(1599,117570471193471488694116358),(1600,1085497267669303441),(1602,1026944420837302417),(1606,106390084321065885076029457),(1611,1360184397399375886),(1612,122406174417886809864421391),(1614,1085491220019667089),(1619,7018308004812538888719964559761467),(1620,297135835857880420980431011864),(1621,11585037196439035723823),(1622,127008761045097),(1625,1053965468711075873),(1629,86441553765684210439553055),(1630,12349464745),(1632,8892357587952934846621),(1633,1360130521329647633),(1634,9298276025712023183453),(1635,14206428078128464511811598),(1636,96768164479022),(1639,14020088509750865256508),(1640,1135020366264647741),(1643,1121528813870096557),(1645,1121528812259319953),(1648,10551893420373096783894),(1649,96218610016398),(1651,136905573703833),(1655,8892357563211104788625),(1656,2914855805465093472273),(1658,101164868780166),(1659,1035908187906162803),(1661,126458870521952),(1662,34156139337732942140399648),(1663,32342123337914710390685710),(1664,34155991763780352463994912),(1665,104576695564622343550132250),(1666,9298140877039728304144),(1667,8265136755452319170704),(1668,1135039057962598461),(1669,8855419025868774957083),(1671,616566985867709923647262294045),(1672,37782510941178462122401809),(1673,8043708243427744768027),(1674,15503999145),(1677,136905372786872),(1678,120407194820742),(1679,136349106462736),(1681,66498483964537087903039633),(1682,139104932765880),(1683,32342123247850964247633937),(1684,9150639005139001606187),(1687,4612231007314721079328),(1688,166029410197518),(1689,737839769391406242160554893322),(1693,136354475171936),(1696,8855491110951476633678),(1698,136354878177310),(1700,539769061058762446553242501160),(1701,9335174030110903369933),(1703,1026919682966642856),(1704,309517351944682983435171766286),(1705,5801308950768048777645503533146144),(1706,9150639005135377129515),(1708,7600896314764337471503),(1709,128658296430698),(1710,132503030833198),(1712,981883686357368922),(1713,9298275991627162722397),(1716,127005002678318),(1717,9298240005716868702286),(1718,940910601039015841510602686524),(1719,9298140900131283918875),(1720,1135030266232520908),(1724,708174246064032542235635736590),(1726,9298212957725321977899),(1731,136355548913776),(1732,131956831314032),(1736,138553901154419),(1740,202865264680974),(1741,126455515512999),(1743,127008761061545),(1744,16644882661),(1747,1040432679731060874),(1748,87971601727633),(1749,136354878668890),(1750,10738720902),(1751,120407261962387),(1753,9150512881256066572303),(1754,113810125045899),(1756,9298240005718076661856),(1757,136354878570574),(1758,8043618171438351753274),(1759,102816350814342),(1760,9150666051479267565736),(1762,584378731421040985658298343599),(1764,111232981865750740873904160),(1765,842260551761551505),(1768,123155906789409),(1769,37782879822005744863281169),(1770,126457864634502),(1773,5829828728713110102049),(1774,6899793937529641377825),(1775,4462655056206179551408873255616652),(1776,4612231007314721071136),(1777,16644923622),(1781,117108727029896),(1782,132502896591017),(1784,1507475),(1786,123155504037921),(1787,10671570977),(1788,6899798441129268748321),(1790,87421510361227),(1793,32341680530503392922173457),(1794,4169432579003828666385),(1795,29319845682389375690997777),(1796,85772108693537),(1798,97022716900882642953830431),(1801,1026944423521681565),(1802,95662813470735),(1803,116560313385109),(1805,123705729720474),(1806,1035907086716551217),(1807,1121530463741853896),(1808,11946483758),(1809,87971601817745),(1810,8855419053355559501905),(1811,109412398870107956041179215),(1812,5801323809674264364125649811922976),(1813,1117019161894559803),(1814,123708548259985),(1815,1927573078255312922),(1816,3394610777814538207261),(1817,4464621025927287398432),(1818,104580127104908852632076347),(1819,1117019166458757153),(1820,1085463728604979342),(1821,720662262310920328),(1822,1134992876326101023),(1823,37783101309053561758670880),(1824,37222197420689303460929253647274082444),(1825,102815008792729),(1827,100954161428872561898938382),(1828,896344759624742151614636867626),(1829,7342856270845887489854323978526750),(1830,842269349062525062),(1831,747778050270980265728945807402),(1833,1035949424961503432),(1834,1117015863494377505),(1835,481935743771074574),(1836,1040456873349456029),(1841,96768432914478),(1844,1507463),(1845,1026944424797143240),(1850,1711436585662906397),(1854,66496823744058005491163275),(1858,123314123386405014953541657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522499 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fa419c83170601 0x15cc19684f11432 0x9bc2a685430bde 0x1d0423387ae862f) (w 0x25cc0e180d50b8a 0xe42fd85ef179e 0x1c9418b84f11432 0xcdc02b805100b6)) (q (w 0x1fa42cd83f10aee 0x15cc4cc837f1432 0x1c2a1826f0bde 0xc5e2a684f1065a) (w 0xee43d7808d0dcd 0x17143a0884d179e 0xbdc17f81f90432 0x1fa42cd831702de))) (q (q (w 0x92c2bb85731432 0x17bc2fd83370672 0x16c02880570a86 0x9bc1198553000e) (w 0x165c196854d09e2 0x95438e832c80a3 0x146137854d00a2 0x61c37683f51445)) (q (w 0x20043bd83b90a8a 0x311c5774317901a 0x25f414d818707ea 0xc5c17685731276) (w 0xbd42bb82f70e32 0x94455f8b990fd2 0x9bc12a805b00ae 0x8cc2a680511572)))) (q (q (q (w 0xfd43ca43178aa6 0x15143768187116a 0x222441e896d0f22 0x8cc2a98317102a) (w 0x1c6428c805700b6 0x95455f857705ee 0x9445cc87e905ea 0x14455c854d04de)) (q (w 0xbb449d8ae480b7 0x9445cc87e900b6 0x146455c854d04de 0xb4414542f780a2) (w 0x230c59187e912fa 0x15cc55c825104aa 0xa2e137854d157e 0xa2a17bc05105ee))) (q (q (w 0xbde02882f70612 0x2134145830900b5 0x16e028851905ee 0x16c3b7856f0fd1) (w 0x9444cc857307e2 0x15340288ab9157e 0xa44183405184de 0xfb420582550672)) (q (w 0x266421488af04a6 0x16e137854d00a2 0x1cca128c39500a1 0x16c55f8251007e) (w 0x22bc12a403f80a2 0x15d42b983f10bde 0x15341378051007e 0x17bc4998732807f))))) (q (q (q (q (w 0x22a410c4051957e 0x213202dc1f9040e 0x17b455f82518b8a 0x9be37e858084ab) (w 0x20fc3c08c850e79 0x624593819f034e 0x2afa145c7611086 0x17bc3ab42f78b92)) (q (w 0x134c10c4317957e 0xc5c02d8207117a 0x17bc184831f0516 0x211412a88490bd6) (w 0x179a02dc5ed05ee 0xc1402d82550e56 0x107c1f1405b80b6 0xa2e0d4836884ab))) (q (q (w 0x9c41b042f7988a 0xcb62f88e12862f 0x19b204cc2b90131 0x6c40c243378106) (w 0xdfe59f84e68673 0x5ea1f1c9550451 0xf8c34543f1896e 0x110e221899488cf)) (q (w 0x183a269c1a30025 0x14c422144e589ca 0x10962b584250887 0x20fa2a1c24518ed) (w 0x4a442645459096 0x388c6fa454d8f1e 0xda40d487a48ae7 0x314c151861e8aeb)))) (q (q (q (w 0x874172864c8aef 0x236c62987f304ce 0x1b5445a8417145e 0x99e5e986cf130a) (w 0x165e00981ab0f89 0x346c51f82f915b9 0x217217cc2b70566 0x1c7c553459b998a)) (q (w 0x19aa30fc8b50be3 0x19e4439464d97f6 0x21da373c8d70cd7 0xd041a4834709ca) (w 0xd0628385090706 0xa842c984451895 0x7cc0f781f50536 0xafa272c5070a0a))) (q (q (w 0x24040bd8be7193a 0x21cc6d085c5072a 0x7cc0f785030cf2 0xd9c0ef45938a0a) (w 0x2adc3f188670aaa 0x19e443985c510de 0x20241a0881d0f8e 0x1b9c0f981f503de)) (q (w 0x864285859310d6 0x12fc28185051202 0x21ac33c8da11b82 0xd9e0f785030b26) (w 0x139615184e510d5 0x4cc33f8ab710cd 0x20c4404808d0682 0x21cc2e283951572)))))) (q (q (q (q (q (w 0x86433c84e51086 0x2d5c28285031202 0x7d40f981ef06ce 0xd0433c8da08683) (w 0xd9e12e82408683 0x19e443989310681 0x140c48083f88683 0x7d40f981ef0a0a)) (q (w 0x17142db887287f3 0x164e282838909cb 0x172428c46799572 0x11944218b350cff) (w 0xae43a184490356 0x16245f3840d0536 0x141c28283870706 0x7bc3f1834110a6))) (q (q (w 0x19e440481f503e6 0x270c53687848893 0x126c5e883b90472 0x2adc42184cf10ce) (w 0xd0442985930a32 0x7cc0f787e30692 0x344066883103ea 0x103414d82bf086e)) (q (w 0x141c282858917ce 0x7bc33c880906c2 0x112410c81f503e6 0x21cc51f8862819b) (w 0x2afc28485c50b92 0x21b402e40cd819a 0xbdc5068c4a81a3 0x7d40f781ab0d56)))) (q (q (q (w 0xbde1a0885303e6 0xd8655f85c50cd5 0x14141c484e5156d 0xc242f2444986c2) (w 0x26d439488b515c2 0x1464421849b05ee 0x214c28285091b42 0xd24066886b0682)) (q (w 0x7d40f783610fc6 0x1124433880903e6 0x1414281890107f2 0x265c54e864c85ef) (w 0x6ac35587851896 0x8640208189034a 0x1f8c224886705ee 0xe1c1c1880906c2))) (q (q (w 0x7bc40e84f90712 0xd0442981f303ea 0x33637380cd10d6 0x24c0f7cddb0f89) (w 0x4cc51341f391da 0x13ac31841f5915a 0x6e60dc8e7c85ef 0xd0639f8d0509b9)) (q (w 0x20521b0c3090d1d 0xbfa0fac84f03ea 0x1b4464643838612 0x5ea1c3c423136e) (w 0x14cc2f3438988ba 0xe2e066838a87f3 0x1302224c0cd11ed 0x33420344c1819a))))) (q (q (q (q (w 0x12e606684b8880f 0x273a0a9c0cd02a5 0x33400844cf819a 0x3e066800e8023) (w 0x12ea272c0cd135d 0x33458144bb819a 0x132e06684ca89f3 0x2e2a281c0cd0eed)) (q (w 0x3345d04505819a 0x142606687f68a0f 0x304a299c0cd16a9 0x3346054589819a) (w 0x19360668c368b27 0x33ba335c0cd0eb1 0x3344dd4679819a 0x1aae0668b008d1f))) (q (q (w 0x2b3a178c0cd05e1 0x3342b846d1819a 0xb9e06682e68ae3 0x29e21bdc0cd06f5) (w 0x33423a46e7819a 0x1bf60668d4e88eb 0x10aa2d7c0cd0b5d 0x3340ce442b819a)) (q (w 0x1c660668c14833b 0x1f62324c0cd0c91 0x334735471d819a 0xe3e066838e8e4b) (w 0x18ba3a1c0cd1909 0x33458c462f819a 0x1dde0668adc8eb3 0x20923c2c0cd0fd9)))) (q (q (q (w 0x33415247a5819a 0xf6e06683da854b 0x174a3dec0cd0f79 0x33426145d3819a) (w 0x1f1e0668e588987 0x33020e9c0cd03a5 0x33415847d9819a 0x1fa60668a3a8563)) (q (w 0xdfa196c0cd0659 0x33417c437f819a 0xbe652c836a819b 0x8e43f6c5ef0ffd) (w 0x26c44f788290a8e 0x1fde1b983710cd2 0x1fb2404c5c5104d 0xa3f6c7f711d2))) (q (q (w 0x1bdc2bf850f11ae 0x20a42aa89ef0dca 0x23a414387ff0fda 0xddc1b983710fee) (w 0x28d21bac37906ea 0xdc410747ed86e2 0x122c194879a841f 0x206a194c3710fda)) (q (w 0x65c0cd87390e86 0x1fde0c4879b07ea 0x1df240ecabf1051 0x209608f81291626) (w 0xdc43f6848b0f36 0x210e2e388269063 0x28c2425c5c7103d 0x206c6fa820f0936))))))) (q (q (q (q (q (q (w 0x74c3798bad081a 0x28b4414831f0eee 0x16e42e787ef1a36 0x1bce28c88190a4e) (w 0x20723f7c3711211 0x1ce40d587ef0936 0x206426786d11036 0x1fbe228840d0a32)) (q (w 0x2844b38b730f35 0x8cc3f3819b0356 0x126c37489f90e4e 0x146440c837306e2) (w 0x25143be41ab8692 0x13ac54086ab0312 0x20a40d5881b09c6 0x1ffc55b8821157e))) (q (q (w 0x20641b888171572 0x1fbc37988270a32 0xa2c55341ab872a 0x209c55c89330ffe) (w 0x24a445a871f1096 0x20a4107849b0d8a 0x6ac28c8819157e 0x62430f42339036)) (q (w 0x120c48386c51252 0xdc42e9849502f6 0x20a411985191032 0x207c3ff8843157e) (w 0x10b20d5cab90356 0x1ec051879b0fee 0x1ffc28c881906e2 0x1e6a119c8171572)))) (q (q (q (w 0x122c3f6811f030e 0x151c11986eb0d86 0x208405082390d12 0x1ffc1b98371156e) (w 0xe5c28c88191572 0x38bc3be4233902e 0x122408f81890d86 0x1ffc4a681850652)) (q (w 0x205c28c88191572 0x20844f7881c8517 0x6ac411837306e2 0xca636084bd156e) (w 0x1ffc145879b0fda 0x1f9c28c88191572 0x28434480a50466 0x205c1cb82330fce))) (q (q (w 0xa2e1ca881e8467 0x206c206817b09c5 0x1b04357889b07fe 0x146440c83710fda) (w 0x8cc1fe8ab90ffe 0x61a25ec1ab1046 0x1ab44ac848b023e 0x20641b8881b1136)) (q (w 0x6ac41182330a32 0x20620d5c4bd0f36 0x2ae43ff8519104a 0x6ae0d584bd0f36) (w 0xdc40d583290915 0x386a0d5c5191032 0x122c094877d023e 0x1ab44ac87ed0f36))))) (q (q (q (q (w 0x8cc0d5807b080a 0x1ffc28c881906e2 0x83c40e43299572 0x146440c83291036) (w 0x1ec20286ad12b2 0x6ae1b882330356 0xab405f811506dd 0x1014359862d116a)) (q (w 0x16cc2ce40bf86e2 0x1bbc582832b0dae 0x9742f785610ffe 0x206424585410a8e) (w 0xde41bb837306e2 0x17b441085ff0356 0x1acc45a80bf0bd6 0x1ab438189b112b2))) (q (q (w 0x276a05fc371080a 0x1a244a687e70542 0x20a424d881908b2 0x9645088027017e) (w 0x6240d787390832 0x264c0c0807b0eba 0x1a2205fc371030e 0x4e409b85f50052)) (q (w 0x284208ac1ab0276 0xdc405f841908fa 0x1ce40c489930eba 0x2fe08a8181035e) (w 0x205c08ac5c90515 0x2fe40d81ab017e 0x46c1cd807b179d 0xdc444d82a30d66)))) (q (q (q (w 0x179a107c2010fce 0x208c2938b8905fa 0x3dc16c4233841e 0x9660d5852717fe) (w 0x208c44d84cd1505 0x8cc3ff834704b2 0x172440f8371102e 0x1df40d285c5104e)) (q (w 0xe540d5881b017e 0x8ce0d585c9103e 0x6aa12cc5c9103d 0x17240d54115822a) (w 0x20a42568d0e8517 0x69410788230bde 0xffc4cf8822841f 0x1e5434589551136))) (q (q (w 0xc6438c820f0ffe 0xa2c40f85c5104e 0xc241108115102e 0xdc41198301060e) (w 0x2fc3be81a50356 0x9640d540bf9036 0x10b42fb8818834b 0x1ffc08a8817011a)) (q (w 0x2fc3cd819b06e2 0xdd2107c5f91036 0x325c5cf42218546 0x150459e855303f2) (w 0x209c49c89b11046 0x171435986ad0442 0x45440b8c51011a 0xdc4107882109e2)))))) (q (q (q (q (q (w 0x69405f879b0356 0x151c6208582841f 0x1ab44aa89b10dee 0x208c40b889b082e) (w 0x17144138b3d072a 0x81c40d837306e2 0x14ec27889010a36 0x69410787e70356)) (q (w 0x208c71c87388443 0x101444d808100f6 0xdc43598395102e 0x81c05f879b1036) (w 0x8ce0d2820f0fce 0xdbc281829b1811 0x2c8c18482ed063a 0x6ac2e288271276))) (q (q (w 0x206c05f879b0336 0x69410787e7040e 0x8cc45a82211042 0x11144fa8808817f) (w 0xa8415187391046 0x2fc0d5811b0536 0x6961b884050d66 0x20c3cd88ef0e71)) (q (w 0x2fc0d2807b011a 0x6941ca8816834b 0x68c5378738834b 0x62427387c70efa) (w 0x6ac40481a3817e 0x6ac12c87e7034a 0x6aa107c201034b 0x32439c42219012)))) (q (q (q (w 0x1a5414d82ad052e 0x10340c483050612 0x130441184e309ce 0x240455e8b3d0a36) (w 0x2fc0d585eb09e2 0x2a0a064c1a5040e 0x27bc37688b50346 0x20842788b3d1046)) (q (w 0x81c0d5837306e2 0x1ec4184233834a 0x1a2c4aa8929080a 0xe540d188171506) (w 0x179a0d1c0bf06e2 0x2cf426a85271866 0x17dc40c81a31046 0x32441483490466))) (q (q (w 0x69410387ff0442 0x11b2064c1ab04b2 0x8c414d87c71586 0x2f1c411877d12ca) (w 0x20642938355001e 0x8cc3448ae91402 0x17ec4148b891042 0x17e4563839b0f36)) (q (w 0x207c103820f0bde 0x69405f81ab0b92 0x45440b80c90442 0x21c0988176817f) (w 0x2fc0848c1a8193 0x4c628284e2822b 0x203a0d1c6d10b1d 0x2540c341a58ba2))))) (q (q (q (q (w 0x6ae3ac82d4812b 0x886318820f8ce6 0x239a118c1af1c45 0x1fe45be4233918e) (w 0x96609b800d0012 0x248a145c19f0f29 0x2afc44742ed91be 0xcae15983c08653)) (q (w 0x4621b8c31f1239 0x3f40dd8e3b0456 0x63c684890a8457 0x2ad21b9c88f0f56) (w 0x57c534837587ce 0x34243ea837306ef 0x85c32087210c72 0x19ec3c5888f13d6))) (q (q (w 0x1eac0bb88a50d16 0x1a2c33d837304c6 0x98e3d58177114a 0xdce34589291451) (w 0x24a431e871f06ed 0xdde2518a290d8a 0x121c07083dd0785 0x18f4494815f02ba)) (q (w 0xddc30487290e3e 0xdd430440e18946 0x18e4390815f14d2 0x21407081750c82) (w 0x86414e808d0112 0x19ec10b829b0aa2 0x98c03d837313d6 0x1f544478d090946)))) (q (q (q (w 0x21243c587ab0a76 0x57649d821881c3 0xdb41b5821708c5 0x1720afc8b50c46) (w 0x17210bc93b127a 0x2164004839502b6 0xb1c4ec42639616 0x85c36a88990252)) (q (w 0x2cc26e85d1034a 0x1e2c46e82630d6a 0x6240d9818710b2 0x240c08b0b1326) (w 0x3d422c8849001a 0x23740d084da834b 0x126c4888ae08343 0x85e1ca8d888367))) (q (q (w 0x265a091c3090245 0x85c05042638312 0xdd61038756842f 0xc9c12c80a11b12) (w 0x18ec42c4377842e 0x2df21bcc78b1092 0x2846c480f51336 0x226410b800d0012)) (q (w 0x1e2c0cf8129064e 0x6941bb88490eda 0x6dc2a4421788b2 0x21fc3618379042e) (w 0x6943b68899033e 0xddc3c58129064e 0x34220cfc4591092 0x85e0cf880f0bde)))))))) (q (q (q (q (q (q (q (w 0x2a3c33283bb1a65 0xa240d0818d1d0a 0x1a2c34988bd121a 0x237441b821706d6) (w 0x26cc14e87f9013a 0x2b1c18481f91322 0x8640c4807b1306 0x21a410088c9030e)) (q (w 0x6943b684591092 0x21640cf880f028a 0x6dc3c6409d817e 0x3410088c9030e) (w 0x2740cf880f028a 0x1d242c58218813b 0x1eac6c487591336 0xdfa0c6c0a1013a))) (q (q (w 0xd240c6419f8376 0x2743d5880f0baa 0xd6c0b5418d88b2 0x4fc07e81bb0636) (w 0xc9419684ea82d7 0x290c4c840ff81fe 0x5ac07f81bd1356 0x7e410187c70612)) (q (w 0x86456388cd1306 0x17fc0c682d30ba2 0x3fe050809d0012 0x8644d58a430955) (w 0xc244a1816b8f56 0x116404e87ab0baa 0x1844561802a831b 0x260430b8629046e)))) (q (q (q (w 0xc3c3228345106e 0x31842c5839505ca 0x2c8c10c89ab02d6 0x21a43ea80df031a) (w 0x1eac2ea880f1092 0x1d243b68459013a 0x13240508d89017e 0x1d6407f888f0bde)) (q (w 0xac0dd84e68057 0xae07f888f0992 0xac23781890e85 0xecc275402b813a) (w 0xde71d822b006e 0x8643f883950c49 0x1eac68585d101c2 0x37e04e818f08b2))) (q (q (w 0xdcc57083091be1 0x223c04e818f0f56 0x203c3c584591092 0x362206fc02b01be) (w 0x37e06f84c10722 0x291a070c4530262 0x1e142718837081a 0x3843a4845301be)) (q (w 0x1eac0158d0b031e 0xae0508459013a 0x37e0ba80c90229 0x8d2070c2d702b9) (w 0x2fc30c40ff817e 0x63605f861a82d7 0x1a820c7c0bf095d 0x2fc4a041a1817e))))) (q (q (q (q (w 0x6ee05f86a2834b 0x184210bc0bf0c9d 0x2fc30a422b817e 0xbae05f82ea846b) (w 0x2bfa18dc0bf0e0d 0x2fc4e2432d817e 0x77e05f81de86e7 0x318a1bbc0bf1535)) (q (w 0x2fc50e4379817e 0xece05f8c6686ff 0x3262020c0bf0081 0x2fc63f43bb817e) (w 0xf9e05f855e87bb 0x2f21ffc0bf094d 0x2fc74240bd817e 0x3be05f80ee880b))) (q (q (w 0x1682237c0bf1951 0x2fc12a447d817e 0x121e05f89f084ab 0x5a130c0bf04c1) (w 0x2fc51b4017817e 0xd8e05f8362894f 0x220a05fc0bf01e1 0x29438240f1956e)) (q (w 0x7c60b981f0895f 0x139a25ecdf91bb9 0x10cc32444cd8fb2 0x205471f880c8a07) (w 0x162c3a34541901e 0xa840e645478f52 0x2e0a0e6c2190e62 0xc522a8c8ed11f6)))) (q (q (q (w 0xe2c284875500de 0xe3428c8007089e 0x2943158218862b 0x62c20587a712fe) (w 0x113c284418b879a 0x22041a483150316 0x14642e4880b0e8a 0x62e2fd839517ba)) (q (w 0x81c22785fd0e65 0xf3405288a10eae 0x1d520c5c18b0a32 0x62c1ca8519000e) (w 0x1dd20c5c5ed0bf6 0x1ec20b1c7b102c6 0x2dda18ac85f0336 0x14644ad43cd8b46))) (q (q (w 0xa42d183068abf 0x30e10380c28ac3 0x163c2e484510891 0xa4c58880251102) (w 0xc6418e87e30566 0x11442c283c0804b 0x171c44a80250b3e 0x24d2012c2b31102)) (q (w 0x1f8c01282450142 0x171c44a8561063a 0x1ec2af40259102 0xacc1108b110a86) (w 0x230c0078063048a 0x15bc01285e119ea 0x225455c85611266 0xc02012c8810b8e)))))) (q (q (q (q (q (w 0x160a2b0c5e3177a 0x1b822c2cd99123e 0x25a20d0c5250342 0x1dca2cec1490272) (w 0x22ac0ca8e3d0b26 0x81c15c871a8b27 0x167c2c982188b3f 0x142c3d88ab9088a)) (q (w 0x65c2164593956e 0x25b42c9874f1116 0x2ae44278815156e 0x13320cbc83d0f62) (w 0x32ac10c442d8362 0x2adc2fc886c8b27 0xc1411382e68b3f 0xef411e45a1852e))) (q (q (w 0xd2c19e8608847b 0x66e0cd8798867b 0x23921a5c5551425 0x36a1dec49b1242) (w 0xdbc5e982e5074a 0x168e34586cb06da 0x12aa2d9c6351645 0x1bf4184896700f6)) (q (w 0x81c05c829b060a 0x178620f83628173 0x135a2f1c30911b5 0x76c1ab42bd857a) (w 0x126420280bf0d0e 0xa9c48d810b0936 0x5e4089836f06d6 0x22d421880c911ca)))) (q (q (q (w 0x105c56b84170322 0x2dbc1f3858083b7 0xd5a26bc6b30e02 0xdbc1858113115a) (w 0x135c45a843106da 0x160c31f817486af 0x4540c68525025a 0x1b7c1ab81d903ba)) (q (w 0x126420282170d0e 0x11ec23b849b093a 0x76c0458087082e 0x3e4075864283b3) (w 0x3e6084816a81d7 0x28bc23b847b07cd 0x1b543808bd309ba 0x105c04682a3017a))) (q (q (w 0x391c712840286af 0x135e11a863287cf 0x1d8a292c5c51ca9 0x274c3e246118086) (w 0x2a7419388c916d2 0x185e2e288128c2b 0xe2a083cdeb020d 0x62458a46198722)) (q (w 0x187e20d866c8c37 0x1c72312c17b09cd 0x9c06a462980ea 0x18ce0c48a448c5b) (w 0x23b427683930d55 0xe4e30d81890c66 0x13b4355802f0c59 0x6241c9863105aa))))) (q (q (q (q (w 0x62417b402f8c36 0x59401842f78c36 0x18a2018c4ed0d56 0x23b401681170206) (w 0x62401782f70062 0xb4083402f8c36 0x62401786731706 0x2012016c61b0012)) (q (w 0xe6c399402f8336 0x59630d820e8063 0xa5c14c82270df9 0x139c25b83888337) (w 0xb4004810302a6 0x8c0c48165022e 0x240c48165020e 0xc7c72a40098046))) (q (q (w 0xe6c45186310b8e 0x6243188023023a 0x3952004c61b0012 0x18c428c85c51266) (w 0x5b408083168047 0x139a016c0670372 0x41e01184b70312 0x41c33987bd1705)) (q (w 0x34746fb40238046 0x2704011c0230012 0x102a083c1890302 0x23c0c241658856) (w 0x41e0c48513020e 0x98c2cb420f8462 0x62410786130012 0xeac3554107820e)))) (q (q (q (w 0x1544e0420f89ce 0x98e7048a9f0302 0x264c54f801f00c9 0x7a40f281a70086) (w 0x6244cb80090026 0x98c54281890c26 0x7e08380230312 0x62428284531b51)) (q (w 0x41c032c18909d6 0x1d641fa401f803e 0x6241074107803e 0x41e00f81071706) (w 0x2564487869b0905 0x98e5b783b90d5a 0xfbc1f9852308b9 0x6e40f74297870a))) (q (q (w 0xe2c6b884530206 0x37440048189052e 0x149214bc63111da 0x11741c284470eca) (w 0x32cc55b829701ea 0xbc20685ff04c6 0xe745bf80231592 0x7c08383ab0012)) (q (w 0x38ec07a87e8805f 0xd7c1ae800e84c7 0x1ab44ac8885052f 0x17ac6598b6f0772) (w 0xc5413181ef00ce 0x10340c48aed005e 0x8c56488ed1ba2 0x41c318800916fe))))))) (q (q (q (q (q (q (w 0x1724451402f803e 0x23b4228842a820f 0x228c2e4802f003e 0x98e00f802f072a) (w 0x10d416a819f1705 0xbe00f802f04c6 0xfd20cfc38d0d55 0x624276838d0d56)) (q (w 0x862131c01f005e 0x98c71b409f813e 0x7c71b4263803e 0x98c399817b09da) (w 0x98e01780230312 0x3c57e853515e9 0x24c0608033006a 0x23b46e886310312))) (q (q (w 0xa6405081ee8533 0x18c4004817b0042 0x4216ac18909d6 0x114c08c8bad0642) (w 0x16fc67342f781fa 0x1ecc14c806b09ca 0x1a1466d82f703de 0x3744004838d0996)) (q (w 0x624275863111da 0x38ec26c429985aa 0xb5414c8e53006a 0x18c44768dd10012) (w 0x348a14cc18909d6 0x3f4229838b01ea 0x624275810685ab 0xe2a083c01f005e)))) (q (q (q (w 0x2ed413a81030196 0xc5c016800f02e2 0x30406c8033006a 0x6240f781f300ce) (w 0x3064768dd10c62 0x37406a81570059 0x304033839d075e 0x2afc01080a103de)) (q (w 0x8c0048299020e 0x13ac31888ed1ba2 0x98c00f8189005e 0x36449d80b48043) (w 0x3dc0b382f5062e 0x240c4811901ea 0x3f40068021005e 0xe2c03a8395003e))) (q (q (w 0xb5401084530996 0xb607e81890c16 0x624016803711d9 0x7c1fa801f0012) (w 0xde0178a84805b 0x132c29283eb0d49 0x8c1ca817b0722 0x7c01b8dd10042)) (q (w 0x30615c8218816b 0x9c400782f50231 0x55c06a80d90066 0xbc0c4816902a2) (w 0xb40f780670046 0xdc4768dd10012 0x472065c0b5003e 0x37601980dd044e))))) (q (q (q (q (w 0xc5c13c805901b1 0xe2c06e8297001e 0x8401781890722 0x2401681ef00ce) (w 0x40c08080b511da 0x7c01b8dd10196 0xe2c13a80ec8043 0x3640198035001e)) (q (w 0x844b9815701aa 0x2d406581010206 0x374447681ef00ce 0x8c0048189006e) (w 0x884016802f003e 0x8655c801f803e 0x8e080835902cd 0x59c08185fb08b9))) (q (q (w 0xd6c1d081ef0282 0x7c004818900e6 0x844768dd10c62 0x3c57688ec8043) (w 0x18c46e881410046 0xb60108189003e 0x8c0088033022d 0xb40f7813f01fa)) (q (w 0x18c400f80090312 0x8601088ed1ba2 0x182c011c4530715 0x19c03a81ef01fa) (w 0x18c46e888ed0042 0x83c1fa40218012 0x86010818909d6 0x840c489ad003d)))) (q (q (q (w 0x69c54f8c34805b 0x2cc0f481e503ce 0x8446482010026 0xbe0048189003e) (w 0xbc019c0650041 0x5f4010402d805a 0xcc269402f803e 0xb449f802f0e16)) (q (w 0x7c01088c90012 0x12f40c0402d8312 0x240c485130c2a 0x26016801f0042) (w 0xb40048e430ae5 0x260c4801f0042 0x86200fc9bd0d6d 0x29ac10c40218486))) (q (q (w 0xbe1a2836c805b 0x862019ca6708fd 0x1dbc10c40359622 0x16645d883e806f) (w 0x217a032cd151b81 0x1c12039c05915de 0xd1c4cd40b588b2 0x66c59140cb8f06)) (q (w 0xa243f5828681ab 0x3764cd821881b3 0x35610385b301a9 0x112a076c3130515) (w 0x221a07bc07b1c72 0x1c5c44a40fd99fe 0x3dc07e81078bd6 0x45e09983fd040e)))))) (q (q (q (q (q (w 0x19044ac8107079d 0x45c10c808d1976 0x213442e8e551026 0x251a083c1730b8a) (w 0x45e1048bc7114e 0x203424787370572 0x4cc6b78207156e 0x1ec71c411980b2)) (q (w 0x66440687370d7e 0x2054103849b156e 0x13842af411d900a 0x50618483fd02e6) (w 0x5040a8c07b01a9 0x46408e8b23156e 0x2afa08cc107157e 0x395c406411d820e))) (q (q (w 0x4cc6b7849b156e 0x20320a0c08d00b2 0x308a0abc8051a06 0xb7c42b88870e46) (w 0x256455b88ab02ae 0x4740a081770c82 0x5cc08c8219011a 0x2408383fd0a16)) (q (w 0x18bc5e381d48233 0x5449d85b305ae 0x39c5484015840e 0x541b9822b065e) (w 0xecc34b81f7047a 0x1b944868a1b034a 0xdac34586930cfa 0x2c8c55b8309108e)))) (q (q (q (w 0x213442087bf0a16 0x12a425288030692 0xf741984015909e 0x19f441c89a3003a) (w 0x289434588a5117a 0x1b5450d81a51a92 0x269414f829d02be 0x23455b88470472)) (q (w 0x129425480150432 0x2afc42783490e4e 0x200c42087bf07fa 0x46441f8ac9109a) (w 0x3f200ac173020e 0xff42f5820701ee 0x17ac1e740f78b8a 0x86465d864112b2))) (q (q (w 0x185c09985c501ee 0x1d64554878e81ef 0x18ac3208d1f12b2 0xd244cd82191976) (w 0x3dc09985c5112a 0x3de00480150c2e 0x3f623a85b30649 0x27543bd41079732)) (q (w 0x20345918309020e 0x4663598c50820f 0x1d6439b811d894e 0x8640468d510ef6) (w 0xee455f8815020e 0x2adc40387b5101a 0x266a083c01501ee 0x5cc0cb81418692))))) (q (q (q (q (w 0x55e1fe8abf0266 0x151c18985710085 0x2afc455834909c2 0x86404682df110e) (w 0x5cc083813302ae 0x3dc55b83fd0a16 0x111427540f7802a 0x5cc07b81890aa2)) (q (w 0x11d43b040f7802a 0x41e0b984c7032a 0x3f40abc1f11335 0x2adc0838b231732) (w 0x171455f884f0692 0x3dc4018015109a 0x33c43ac873c81fb 0x8640468239122e))) (q (q (w 0x2afc427834901fa 0x2adc42381071006 0x3dc00a884d0b8a 0x3de05885f4802b) (w 0x45a07ec1330281 0x1d02083c2b9040e 0x86208bc395002a 0x45c55f414181fa)) (q (w 0x20f44df872682cf 0x8e418985ca82e3 0x15c441a877f0086 0x5c44168ab70eb2) (w 0x3f410c858b0e76 0x23c441e83491076 0x45c00a81731002 0x1422021c39502ce)))) (q (q (q (w 0xe54415411788a2 0x560048043002a 0x10e03285eb09e1 0x160c142825d0b45) (w 0xa8c4bd8985098a 0x191445287dd082e 0x23465d85c51b0e 0x1d0428580430432)) (q (w 0x171444a40439a76 0x105c1de416781fa 0x2342e28d87112a 0x5f40b3821882fb) (w 0x10c69d80150e82 0x10e00a861704a2 0x4cc3a6841b148d 0x32ec0ab821882cf))) (q (q (w 0xd1c541868b114a 0x22340b387590f1e 0x5430b87410b8a 0x10e1ca82510086) (w 0x10a0abc4a10785 0x3f419440438012 0x220c28582df0432 0x20dc4078849156e)) (q (w 0x8b20b3c043002a 0x81c591893b0a3a 0x38cc0cac21902fb 0x20140d3c417032f) (w 0x160a0f2c8011026 0x8620f3c4170b46 0xb7c4b081ef82a2 0x7ce099850b0772))))))))) (q (q (q (q (q (q (q (q (w 0x221a104c0d50431 0x217420b81f3156e 0xb7c0ca420f9076 0x142c55b81a710ae) (w 0x20f20d3c1e5041e 0x89e1a48221957e 0x19da116c68b1506 0xdfc07382cb02d6)) (q (w 0x86415180850666 0x6455b883501aa 0x19f447288ad00f6 0x69c3dd822d114a) (w 0x65a00cc1e5041e 0x64426883f1c4a 0x660b38043002a 0x356415180bd0231))) (q (q (w 0x20341dc817d0432 0x59c0b988070f6a 0x4660218ab7002a 0x29dc4b487590e9d) (w 0x3f455f896d1506 0x10c00c8ab702ce 0x1e220cbc1190266 0x35f4206876b09d2)) (q (w 0x31246e48313068e 0x236c62988870d8e 0x86416f82a3011a 0x22944c2868b032e) (w 0x2adc0b3850b0c8a 0x65e08c80430032 0x65c65d81ef11c9 0x8e40ca41198232)))) (q (q (q (w 0x2a0c345867d0662 0x20044788835044e 0x59c00a81730232 0x1cf208cc043156e) (w 0x175c4278b4506a2 0x14ac380834903e2 0x8e405e89a511f2 0x5f410c82a3011a)) (q (w 0x20ac401884d108e 0x59c08c87bf1082 0x10c00c8ab7002a 0x6655f8894802b) (w 0x86200ac3950029 0x13fc2bf40018002 0x2ac257404389fa 0x40608081b88157))) (q (q (w 0x35200ac0090029 0x5207bc20701ee 0x12a426e41198bee 0x10142434167881e) (w 0x59c185861d02fb 0x7fc5838914832f 0x121a0d3c30f0616 0x24340b381b9817e)) (q (w 0x19640d38ae10d26 0x42c08a823502d6 0x1bdc0f341a78692 0x79e032821883cb) (w 0xbe345802f03c9 0x20f40f2c3490b15 0xe4425c41ef8e76 0x266c69487ac841f))))) (q (q (q (q (w 0x1e3c01e81250b32 0xf60b985c5112a 0x5430b820f12d2 0x268a092c4950232) (w 0x83e41d8887011a 0x5409283910975 0x52092c1730a4a 0x358c42e42278bda)) (q (w 0x89c4b485c5007a 0x278201ec1190c2e 0x19c50c82b90122 0x65c00e84d680cf) (w 0x10c4570820f19c2 0x1ca409588b51272 0x163c2a986090c1a 0x269414d829f053a))) (q (q (w 0x19c10c8d29011a 0xe6c68f870d0076 0x1374206841908b2 0xd243ee88710e82) (w 0x13c42f685c5112a 0x1664591859280cf 0x1c8457086070612 0x1b5436688b50c46)) (q (w 0x22541a4888700ce 0x2b82033c5ed0b8a 0x83e34586cb032e 0x5e2113c4590e19) (w 0x1b540958431034e 0x1dc420288bf13fe 0x18741bc84130202 0x1c400782db160e)))) (q (q (q (w 0x113c248838b0da2 0xe6c113803b0286 0x269468f829f053a 0x864694808d19e2) (w 0xd2403384a906ea 0x21c43ee885d112a 0x17b428585c50e82 0xf430b84f11432)) (q (w 0xe4400a8119024a 0xbc45e8284807b 0x2234694808d0546 0x1f7441d881310ba) (w 0x142c03285c50432 0x2401e811909e2 0x62c1cc8226807b 0xf4032c5c5002a))) (q (q (w 0x2f201ec0150a32 0x19e10c808d0546 0x862080c3ed0b1d 0x24ac3ea4107820e) (w 0x16344c641258392 0x33c468f81bd0f1e 0xdd410c8d29011a 0x17b427388950692)) (q (w 0x1d040b983910d1e 0xf400a85c51026 0x2400a85190232 0x5600a851900ca) (w 0x38c201ec86d0431 0x12640dd4065893a 0x1a2c4948be48233 0x8b6551836a844f)))))) (q (q (q (q (q (w 0x5439942358aa6 0x3e608580f8847b 0x36aa121c01511c5 0x108c70242518266) (w 0xc14168819a84c7 0x1612138c20516ee 0x86213cc2a3011a 0x8f400c427184e2)) (q (w 0x2f8c11e8abe8033 0x1200cc0150032 0x26a410c400582e6 0xa5e11e85188517) (w 0x233a14cc23d156d 0x862165c3491a5e 0x1c5422b42d198f6 0x1d143ac878685ab))) (q (q (w 0x227c2aa85c114b6 0xff41dc817b0ba6 0xb6e2e388450692 0x1bd403d80a50001) (w 0x10cc1c6839705aa 0x17c5924001908a 0x2a244d48bb7052a 0xab415187450432)) (q (w 0x227c2aa817f0536 0xb6c6dd80a10002 0x142e388450596 0x9441a485ff11aa) (w 0xa6400c80150486 0x285c16a4001847a 0xa5c00040058866 0x5615c84728003)))) (q (q (q (w 0xe2a00cc26102ed 0xf24203405f871a 0x20bfc66b0816 0x17ac3b240018012) (w 0x86c1c5423d8002 0x2a4c17682868487 0x2bd410c81c51686 0x2e9438c8cd70566)) (q (w 0xfbc1f9829b043e 0xe142598d4b0ad2 0x149c0b983910486 0x16940008b3d03f2) (w 0x1dda10fc23d09e2 0x149c09a82bd0fb6 0x90c10d86d08487 0x20f404689568437))) (q (q (w 0x9461a489148487 0x8f410f821b0b49 0xc440e9421f8002 0xd0211ec00103a7) (w 0x25544868d530452 0x8643458693114a 0x224c14d80cd06de 0x2afc68d830902e6)) (q (w 0x410f823d081a 0xaf42dc8776819b 0x334000821f026a 0x25a44b786b8847b) (w 0x173c36842619312 0x410f80cd047a 0x87e2ea85b4819b 0x1ec56d82070335))))) (q (q (q (q (w 0x1cec1dc813312c2 0x26ac56287370e7a 0x27ec184869504c6 0x8f610f80010a36) (w 0x2d0c18181f90ead 0xc240b989010432 0x87c11e85e709e2 0x1ad40b985eb112e)) (q (w 0x2f210fc001019a 0x3da11ec9391a62 0x21a400b40f782e6 0x5e424888f0faa) (w 0x73c37b83e3137d 0x26ac46880170b06 0x98e06686b50432 0x217c42c83490b81))) (q (q (w 0x201441680590e7e 0x264408988fe850f 0xe94230800308de 0x1e5c45f84dd07ca) (w 0x8f400b86d50e02 0x98c5a188d109fa 0x17340b982191356 0x33435a82870a16)) (q (w 0x13c448040178002 0x87c07b801684c7 0x220c4e3894a802f 0x3de0b98837101e) (w 0x12413a8a2b1771 0x23e458e807b09ea 0x23c461c88350472 0x5cc20b82a31002)))) (q (q (q (w 0x17ac10c852d081a 0x14bc1ba839b045e 0x400b8adb06e2 0xdd410c85eb01ee) (w 0x2ee200bc0cd1c4a 0x2e41828be10bba 0x14b42f582070196 0x1262978c45100a)) (q (w 0x15fc32586ef0095 0x1c04187830b0d16 0x23e405e84ab114a 0x8644de8e290546) (w 0x311430882570092 0x146c0b98adb06e2 0x21443e188050a5e 0x104442c8059105a))) (q (q (w 0x400b882d10b2 0x17ac07b4017819a 0xd8c26d40499c4a 0x22b408480bf0456) (w 0x21404488a5121a 0x1d7c255868b0d26 0x20bc40087bb11e2 0x105c20f82a311b6)) (q (w 0xdd410c804902e6 0x12600083711c4a 0x12aa025c5eb04c5 0x12c10c89bd0546) (w 0x5cc024805910b2 0xf542f38309019a 0x177c2dd83910716 0x99a00bc001002e))))))) (q (q (q (q (q (q (w 0x1ed4407875b03b6 0x32ea024c08d100e 0x17fc0c8804912c6 0x2ea024c08d06e2) (w 0xa8c1ab81130472 0x212412b87f30576 0x1efc4208d610ec2 0x17fc04680491006)) (q (w 0x1261b88adb15d2 0xc2c0e7861d0231 0x95c23d8477061e 0x30e43f982bb0546) (w 0x20bc41b87bb0ebe 0x2b6c57480491056 0x236c6bc404986e2 0x2d7435988b50862))) (q (q (w 0x2fc45f404b811a 0x224452890d1072 0x12ac3458693010a 0x23c43af82a311b6) (w 0xf5402588370f76 0x177c18485bb0716 0x12427e851b0bce 0x1261b8839102e6)) (q (w 0x12402c85eb003d 0x7e0b983750432 0x37c57d82c901d5 0xd8c0dd80bf0456) (w 0x22c57381d90932 0x11ec0ed8477010e 0x12e123864c8093 0x40668017003d)))) (q (q (q (w 0x3f470a8716802f 0x7e20b888f101e 0x26fc1a482271505 0x2e641b8801107a) (w 0x2a0a00fce25003e 0x21641a480fd1c1a 0x2014416883f10be 0x29fc202875a8197)) (q (w 0x201c2c1855915f6 0xaac1b740eb8f6a 0x3ac1d280db147a 0xd4c3da850b0b9a) (w 0xc6402540db9506 0xa6c4068b230526 0x146c2978583154a 0x1ec0b0404b840e))) (q (q (w 0x29a403380db01aa 0x1b3445a89850e42 0x126c26e86d50d9e 0x1ed44018815101e) (w 0x3f470a4067900e 0x212444780d5877a 0x3ae0a889fe81b7 0x3ac02483710ee5)) (q (w 0x173407e88750fc2 0xba075c1330a16 0x32ec23288a50fc2 0x173407582190546) (w 0x22c0bc40eb8a16 0x266c0978373022a 0x1efc1b88761080a 0x2d7410c40f79082))))) (q (q (q (q (w 0x243445f816701ee 0x1a2c34988a512aa 0x3ac42783491506 0x20aa033c06701b6) (w 0x32c00f80670172 0x5e0668001002e 0x3c200fc9e91001 0x223c07e821905be)) (q (w 0x20d2033c50b106e 0x3f410c8041156e 0x19c20b882f107a 0x86205cce25003e) (w 0x393c2798d01195a 0xd4c120880d15f6 0x2a0c0648e2714d2 0x24e421886e50e42))) (q (q (w 0x1b2c36681f7116a 0x137436986610daa 0x203c24d86530d3e 0x201c3da88151002) (w 0x142c00085cd02e6 0x7cc06a88888193 0x12fc23240d5956e 0x35441e40db81fa)) (q (w 0x19e064806701b6 0x85c1d28aa50089 0x59c25286530d4e 0x261448688bf09ba) (w 0x1a2c348869312aa 0x213c42483491506 0x19c40188411056 0x142c2e680cb0172)))) (q (q (q (w 0x40668017157e 0x13744828a7c802f 0x264436839c808b 0x4cc35f808d0432) (w 0x2664ac890e80cf 0x190406f89330ed1 0x19c24b81bb0132 0x356c43087cd0e8a)) (q (w 0x104c20c81330b92 0x183a033c40d081e 0x14cc01f85bd06ba 0x86415c8ce3183a) (w 0x1ec0468787084a 0x258424a849d0e8a 0x356c1dc8a4d14e6 0x1cd403381330b92))) (q (q (w 0x19e00085eb08f2 0x7a204cc31909ed 0x169417888eb09ee 0x1d1410c8cbd10da) (w 0x664046829b0612 0x172439a86c715c2 0x126c38b822700f6 0x19c23c81331b22)) (q (w 0x28b42b78b5080cf 0x1dbc5d685328173 0x8646ac8a8e8193 0x203458683b90192) (w 0x106439b8ab70ade 0x205424d8801081a 0x32e0b98abf08a2 0x322066cb5d1001)))))) (q (q (q (q (q (w 0x1cdc36880c98572 0x2adc2b7880d091e 0x1b2c4aa80cd0432 0x200422880cb09ba) (w 0x32e55f88150936 0x2adc01282430431 0xcac62540cd957e 0x3262b780c90ede)) (q (w 0x1b2c187833d032d 0x21943b5892f0e42 0x190445289330fa2 0x23465d84e10d7e) (w 0x4cc0cc80c90432 0x30e206acab70936 0x1ff206dc76f0656 0x20d406d82190472))) (q (q (w 0x15bc24d834901aa 0xdf426e40d5956e 0x126c22880d5081a 0x32c09980cd0692) (w 0x19e000801700ce 0x32e03380170751 0x234066c23d15ad 0x103420c80c881ab)) (q (w 0x1cf436880c881b7 0x47c13b81f08193 0x2dc0e28105148e 0x5cc49980db0192) (w 0xf5a064c0010ade 0xdcc0dc40df8612 0x39c09781fb09ae 0x22f441c81771346)))) (q (q (q (w 0x2b8447e868b114a 0x57c36a816701be 0x23411c89a5053a 0x114405080c90432) (w 0x21043df884502f6 0x2afc42783491056 0x32c55b88471006 0x19e0338001002e)) (q (w 0x326237839f0739 0x17ac6c840cb817e 0x1f34151802e81bf 0x32ec45285c91b12) (w 0x3ae1be8b9481cf 0x37c1a4849b1b12 0x3c639a84790266 0x32207bc929121d))) (q (q (w 0x3dc3658bd30092 0xee452684970932 0x356c43087cd082e 0x4cc2e685c91b12) (w 0x21b439a800108f2 0x86407387348093 0x173407884790092 0xea40338001002e)) (q (w 0xa8c2c24049802e 0x203c40081731ab2 0x39e0248ab68193 0xd2c26e850d04f5) (w 0x203455f88150936 0x202c400880f003e 0x2f4c06581f481e3 0x1f8443a80f70d96))))) (q (q (q (q (w 0x1264043808b079a 0x105c5268961092e 0x4cc444896d111e 0x5cc3848ca68197) (w 0xd2424d80eb0266 0x4cc2e68abf0196 0x1abc72340cb81e2 0x86465d808d0c8a)) (q (w 0x116a065c0f10196 0x188c57088ad05ba 0xaac15388b50862 0x35044da892d0e52) (w 0x20bc41e89bf0692 0x32c55f8835106e 0x400b80e701e2 0xb9a065c04900ce))) (q (q (w 0xc6a073c45f19c6 0x18142be8ae105d2 0x229439089850d16 0x5e448c86410c8a) (w 0x14fc28840eb8692 0x1c0437b815f0db6 0x147c4ee81fd14ca 0xf740b581a50cb6)) (q (w 0x1f5c15382ab04f2 0x11ba078c12b025e 0x246437b810b0afa 0xf9c0b0895501d6) (w 0x14e40ba408b8116 0x39a41ce40eb8692 0x1d84237831f073e 0x24340438bd3017e)))) (q (q (q (w 0x3ac29c887f02ee 0x12a4252808b01e2 0x213c1a480450aaa 0x212440185cd157e) (w 0x1efc4208e251056 0x455b8847108a 0x5c03380490196 0x5c67d8ab6808b)) (q (w 0x1b0c4874049808a 0x217c1a4806790fe 0x33ec41f882d157e 0x201402c804910ae) (w 0x28fa00bc017008a 0x17b45ff80458b86 0x146400080498a4e 0x22e2fb8016810f))) (q (q (w 0x12e4808d990095 0xa8c32380bd0e01 0x1ed4403804b0432 0x32e1ba82188097) (w 0x17b440a804b1ab2 0x5cc045880d09e2 0x7c40788010002 0x5c28c8017010e)) (q (w 0x40248016803f 0x12e2f680168093 0x160c43a823d0e01 0x21e04682a314c2) (w 0x69a075c39b0169 0x7e466380f18212 0xec499876d0eae 0x21a44ae80cf01d6)))))))) (q (q (q (q (q (q (w 0x234000850b0faa 0x12c04583750432 0x3de00b801f0092 0x86407b8417010d) (w 0x12c00f851b06ea 0x3384452820e81ef 0x2694078829f053a 0x3ac3b683490076)) (q (w 0x1f5443480cf111e 0x332075c08d0a16 0x105c151808709fa 0x86457a808d01d6) (w 0x22c07b84f11202 0x7c00b80010096 0x16b412a404b8092 0x181455289df094a))) (q (q (w 0x1c844c2851b1ada 0x86434686911202 0xd2402085551506 0x13c441a85ed107a) (w 0x1eec41b882f0bee 0x7c00b80490096 0x6200fc0170a32 0x21843e6878712fe)) (q (w 0xfc0d1401982e6 0x1d1437a88cb0572 0x5a417d8e168097 0x1be0a1806f02da) (w 0x21e00c84ad0f0d 0xe2c05b81c500dd 0x1be37a844f0096 0x1bc0258081010d)))) (q (q (q (w 0x172422781731102 0x11e44368933091a 0x7c2f682e108b2 0x35a025c001002e) (w 0x1d434c85f50446 0x26943a2829b0da2 0x8e41a4808719e2 0x11642e48d5b1102)) (q (w 0xb84227838b0bee 0x40258219011a 0x5c00f85ed08f2 0x9145ff82e68097) (w 0x2446718295076a 0x2c843eb87450536 0x17b444083490aaa 0x17dc6ad8d89082e))) (q (q (w 0x11642e4886d0dea 0x1d618e8cbc80df 0x5c23c806f0001 0xf12037c04b003e) (w 0x1aa45ca812f07b2 0x1b540bb88e9169a 0x229445e895501de 0x234151802f047a)) (q (w 0x21843e6806f0432 0x42e685c91b12 0x7c02584790902 0x146400f8735002e) (w 0x2bec23e401f802e 0x16ac2d68aa50afe 0x36e448086050a36 0x1f0c2fb885709e2))))) (q (q (q (q (w 0x1a34390882d10a2 0xd245418691130a 0x201400b85ed10be 0x12e00f804910b2) (w 0xa8c47485f710ad 0x22f40258219137a 0x217c1a48a830d16 0x5cc02488590bda)) (q (w 0x33ec00f8805002e 0x5e00b8519003e 0x2a3425185990699 0x20d4132877e803f) (w 0x137c23f8e248093 0x1be22786188097 0x1c844ac892f0091 0xdda024c82b107a))) (q (q (w 0x203a043c31b03c2 0x200c39b8815191a 0x12602488008117 0x204c44a8aa91099) (w 0xa945b380ae8123 0x204205bc4cd09ce 0x10cc39284e30a62 0x3ae1238218819b)) (q (w 0x862078c24d0431 0x29c10c40f7840a 0x2ce13f80b2814f 0x86207ec2930431) (w 0x9fc1294113856e 0x4ae13f82be8233 0x862097c24b0431 0x26c10c4143840e)))) (q (q (q (w 0x54614882188137 0x8620b0c28f0431 0x2b410c40a5814a 0x5a615a8218815b) (w 0x8620b9c27f0581 0x9fc106417592ee 0x66613f85f28323 0x8620d2c27f1199)) (q (w 0x9fc34c41a7964a 0x7665c682188373 0x8620edcb630431 0x31410c41e1978e) (w 0x7a64a98218818b 0x8620f9cbf50431 0x9fc56c41f59806 0x7f6606821883f7))) (q (q (w 0x862102cbf90431 0x371410c42079202 0x83e13f8754841b 0x86210bc27f10b5) (w 0x15e410c421f9bda 0x34e0698218845f 0x862121c94d0431 0x9fc11142459186)) (q (w 0x91e17882188447 0x1f4a112c27f0449 0xb9c10c424b84fe 0x18e0318218849b) (w 0x862129c5d10431 0x145410c41118222 0x6760ce821884ab 0x862131c9750431)))))) (q (q (q (q (w 0x9fc558423f847e 0x99e13f8d9a84cb 0x86213ac2e30431 0x19d410c427796ea) (w 0x25e04b821884f3 0xb3a13dc4d50431 0x393410c428784fe 0xa462b18218851f)) (q (w 0x862149c2b10431 0x22c410c42958a86 0xa665108218852f 0x862100c2010431) (w 0x2c7c10c42a78912 0x96613f82588557 0x8620e6c27f0399 0xf3410c4025804a))) (q (q (w 0x30e061821884ff 0x862158c5a10431 0x2d4c10c419b8336 0xad62d982188567) (w 0x86215bc59f0431 0x36c10c40d181a2 0x2ae055821881b7 0x862073c0e70431)) (q (w 0x5410c407580ea 0x8660418584802b 0x1d1215cc45100bd 0x19c41c542bb888a) (w 0x8342c742bd871a 0x8362b284290792 0xafe33e868b0be1 0xb06170844f0715)))) (q (q (q (w 0x1e62165c4c109c5 0x51c0f442cf802e 0x8ce11987a0828f 0x16a16ac49b1581) (w 0x72c09242db8902 0x15541a9826e824b 0xb7e0d884ea85bb 0x20c20d853d0801)) (q (w 0x1a6a171ccc30882 0xba65f582e78a32 0x20f43a7896d14e5 0xbb63d88d6f0f62) (w 0xbc644482e30e9d 0x2cf217acd5d0781 0xac20ebc1d703a2 0x3dc16881db058a))) (q (w 0x6140d781370532 0x351209bc1e9015a 0xa9c09b41af8002 0xa2c02e88b2826f) (w 0x1db9bc6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,36271648864107700828045351),(2,623996742093032377857737351310),(4,33),(5,139104932995150),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(10,1085497266461089838),(11,1008919578711162911),(12,38219077793270734001204839887392727054),(15,563013181447299101),(16,102815948431406),(17,13691846803),(18,76171219020333930974691374),(21,131956496031856),(22,1085470326144426030),(23,68457675951880885720917219554778955808),(24,16644104307),(25,37782510941183409924800544),(26,1085462629361762350),(27,1121528812326428718),(30,102263642021934),(31,1941675),(32,309519165923802827065821356064),(33,202317723639856),(34,9298280541963484037235),(36,1032518163724700995380894203982),(37,871582331249792817666055667744),(40,16980426905),(44,8265123232001669980187),(45,16980508762),(46,1117024664419352673),(47,14228775116),(49,1085462628623540270),(50,3579078218551633723421),(51,264946674384323423703629291546),(52,72845455256518530608226440),(53,936862535705043083),(55,15503941836),(56,72845898136035275971076235),(57,41875225666774143691723367617107591199),(58,16711491630),(62,1630431714076123171),(67,2434178864865911650498078105501768),(69,7140032174808780615930571496308768),(72,104581381672691140064641053),(74,87421510361223),(75,1116995521522630702),(76,16711590035),(77,87420906364974),(78,131952066846832),(79,113809185431598),(80,1204338),(82,113809051181102),(83,87420772081710),(85,8855369480777396781102),(86,113810124955694),(87,1013431425616298014),(88,927828394523099279),(89,7600707155339020124207),(90,1080984316354281584),(91,9298244504365607141406),(92,9187564018483678036026),(93,14508844018487257410486286),(94,1072086298937728802744458010638),(95,16617317561419300461217300369379508230),(96,132503030603822),(97,1121528813870030894),(98,932325396811464734),(100,594273485399345395520007168031),(101,127006076198958),(102,76171514199766513521221839),(103,8855491099955487432747),(104,74962256289192566011469870),(105,52291945341063166346444846),(106,30226097325228284891627551),(108,91282754872004453815599118),(109,616566985166684109249660444718),(110,8522666010470135365658),(111,129208052318323),(112,127003458945070),(113,539789010548616072404778049552),(115,1058444878210514990),(117,129204227498030),(118,1441218405171699737),(119,1022662088029581465168818470943),(120,129205167022126),(121,91270136619150),(123,11208286254),(124,14942015839136175546378),(125,50180425894265383641185104880162127906),(126,96768433111086),(127,264949393471234821048244518918),(128,1085481873164558512),(131,1085494513521016878),(134,279803768724034196522601160718),(136,7637677211277644095534),(137,132503030800430),(138,15089589791725851959306),(139,132505178595442),(140,1053936882281431087),(141,1950085030084870158),(142,247611886872343254691370754065),(144,123617277192007762168791065),(145,6826047434801738416142),(146,166042362306595),(149,797231703320035375),(151,102815813951534),(152,123709823811729),(154,1121528813870252205),(155,8855369502768703447086),(160,69820078178623266998190111),(161,15503515694),(163,986402128519127086),(168,94019452526638),(169,123709286916303),(171,17614157433571938891911315331521527814),(173,136905305669785),(174,15503605806),(175,1072090532096617398152219410464),(176,97317987409966),(177,792357793299152848533095448606),(178,954876934013198478),(179,12987070831176561827872),(180,97318121644078),(181,1823976541990764550),(184,623987673857604203093976121376),(185,131953274781743),(186,932347939015188526),(189,121510666289266),(190,8276094665860160089348510792810521),(191,1058469621382889586),(193,986376289995858059),(197,14698537099),(198,1841990940500246534),(199,307039356319764441765379637276),(200,1035920284480225327),(201,8486484144393913065499),(202,1117024664486297646),(203,479138343840596640478122039811007288967193),(204,8486340023710427013167),(205,833264898251276334),(206,8633913994994620137518),(207,123709890879645),(208,297137347494842347175700660264),(209,1085497266796888209),(210,126455783669807),(211,657603620183785518),(213,1013396788114292769),(215,136354878406814),(217,37782510941179011878289440),(220,8486340023711030992943),(221,1837523629186318408),(230,747786512751717585174860644366),(231,34155991763780352531103776),(232,91819019944070),(233,1121528813870252146),(234,98416089710726),(235,9187564043220945027206),(236,8892141388778313203742),(237,74962256289213462907142190),(239,2312459644814519774913871722438690),(240,96768164454446),(241,14905419600110310195234),(242,37781108790444636189704209),(243,1117024664487215150),(245,1139547610023338157),(247,5111677294940613987448333428580378),(248,981886983817388059),(249,101164868780078),(250,932346288606887982),(251,194621209362531),(253,9187564044321865908271),(254,62871780364720491245666350),(255,1324114368224616454),(256,12550660142),(258,123705729622062),(259,127558852821038),(260,15503310894),(262,8892389115898166353966),(263,1035930177870127151),(264,279806791223248854758038175773),(267,1035915885896949807),(268,34155954793723862473629713),(269,1139547611097522321),(271,132502561038382),(272,113258020094030),(273,126455045496879),(274,126455783743535),(275,1445706064028196895),(276,1504246261308710929),(277,1751918947952836614),(278,4612208495361817772064),(279,76171182131349388753199150),(280,10671595665),(281,5111761499046967445958431825199134),(282,8744319704667450179616),(286,130869909538296972857040910),(287,7637758284318683316270),(288,10994736881380184383498),(289,87421510311982),(290,132502493683758),(291,8892389088407757897774),(293,15436242991),(294,810742502202130478),(295,16711565481),(296,37781108794956482624094222),(297,131953945608238),(298,1085496714423525422),(300,927828944950026287),(301,1080985420631228560),(303,981871590654828571),(304,23021427558810024340741826355375743807255386382368),(305,842269897073451054),(306,41210814413729612334257904226591432730),(307,126455112851503),(308,9187564043226247192749),(309,9335174030109292347470),(310,102816686530715),(311,61146921975065661993044060364001869858),(312,78074386202670),(314,720663362090917934),(315,87421510279214),(316,127006143569966),(317,1085496714423746606),(318,71333560175304735051579531),(319,9060630574),(320,94902890714776554564698127),(321,8855085735304879136783),(323,11142482000992471924750),(325,1053956124741525550),(326,8301935639966459764766),(327,842267148361449518),(328,752188559281242158),(329,810745249437671470),(330,932341891499909166),(331,123155168100398),(332,7637668199130117226542),(338,132506252435616),(339,87421711638574),(340,139103322202320),(341,8633913987296629211182),(343,2271877479334687806636249575604240),(345,87971601637422),(346,15503630382),(347,15771689006),(348,13893206130),(349,8892366595151383805968),(350,9335174029561080438988),(351,11622570231469884006432),(352,9298280541962678927475),(353,37782510941183409924735008),(357,139103322112200),(358,72846082387277389140992030),(359,8265069188810302504992),(362,616566985867709923647195406368),(363,12013690994),(364,837768498751094899),(365,16980508891),(366,500916415729224516758209576173961057009698),(367,123709018071197),(368,1135044011469906035),(369,911224825362320089969479507985),(371,9298167906335214772254),(372,2810198814270408176933793694166075584639402014),(373,63140865398124028221031242144504447048),(374,41875428490876228158385522648384405536),(375,1548469),(376,61151262878705704500226943851619278895),(377,43223045924703183296651290),(378,9187564032779745599534),(380,1012731670813146644380595273760),(385,4169216388078565064718),(395,1135011022429913265),(397,36272091640008665385730100),(401,37782510941175713343291418),(406,14942272545964605792262),(409,94904624852840169098043423),(411,264946674421302480245042307089),(412,123705729720462),(432,1121516163781517369),(434,2535566147433517388745280015540250),(435,10994750418568285085706),(436,123155503128600),(440,16711999641),(445,139103321710737),(449,11946737721),(451,309519165923789312967666040849),(453,14228750536),(455,9187564045425673248975),(467,279801350429790208583092281358),(472,75264118786715999410110511),(474,131957033582760),(477,14942074387581001416719),(479,139103321710749),(480,9187564032779745624237),(483,29319808703324588007989274),(488,139101912785034),(493,139104395993248),(496,9335174030111239102689),(497,1860030631870980113),(499,827016490425869025854142144526),(500,15101173963),(504,1013431426018943090),(507,557139818393957665187208216715),(508,136905372401833),(511,15052993577442286829597),(514,15052993577442018426905),(515,123708951331019),(531,38884340833215619192012538881155252238),(533,116562259992721),(534,132506251944093),(535,1080977165501472815),(536,3547423),(543,557105359801759038414996586510),(544,1657386792527716369),(545,9187564045973415370897),(548,1085493968262275206),(552,1745010),(554,14295392370),(555,1085491219147604110),(561,6368958896100940945220405467365416),(562,37782510941179011878223904),(563,1445699466152894481),(564,132506251886616),(566,309519165923762285324668370958),(568,465519862336850895076083253388),(570,132506251927705),(572,126456320385082),(579,1010265462141132823407404638240),(583,37782879903088132489469969),(595,130869909533786226404089873),(597,2066251526631850197006),(600,136355080093864),(608,139103322218696),(609,1049462423068196978),(613,139103053611165),(614,132506251952285),(615,132506252378321),(616,1135030266232520860),(620,8486484171884657164403),(624,37782289436121743336136718),(626,76171514199766512648708300),(631,8855364976076176875535),(632,15705333875),(634,927827290380279867),(636,123709018407069),(637,2535581004225145997741678519263246),(641,9335174024063186772175),(642,123709286916241),(643,132506252443860),(644,132505379938511),(649,123155772473377),(652,1794162),(660,55916988558237004380626976),(661,34155069241904340769439775),(667,16443138162),(672,5111761502068100979982040536834080),(674,8265123215508995792923),(675,579403696268572454282546380826),(676,10738720915),(677,12987016787981905428497),(678,9150566931048664883227),(679,12765583798203610259485),(686,13577366650333239713809),(688,16711631032),(691,1121528264047370354),(695,16711590002),(698,123155772538913),(699,4169450606596746240032),(702,111234162421339913628229664),(706,34155954793723862473629710),(707,8634004010904221769771),(708,102816351092904),(709,2213820975621899239441),(714,991347),(717,9298276029017134923869),(718,1134994527674785853),(722,1135035763589070963),(723,136905641074802),(727,1035951623313670344),(728,4427745561524495081490),(731,1135044010866016371),(732,1121528813870030962),(736,4169319978016350355473),(743,1121528813870293106),(745,132506252443762),(746,8855419042361449373723),(749,842260551895662620),(752,117269973917192983598030929),(753,1441253593167814688),(756,127006076362867),(762,102265722650739),(766,76171514195260713998024819),(776,10201333784),(782,15089887040847405711394),(783,2292177231887023076820097089806350),(784,6774948801943641015287354764525582),(786,1013429776751526002),(787,130875075059018910893596686),(789,270241818246070289),(792,123155906756641),(795,37783211944481457986469920),(803,13577366650333239574575),(806,98967590625448),(808,93469629595694),(809,215512333041766),(810,76171514199766513923522731),(811,3186983),(814,3350823),(815,134704805331059),(819,1657386792527921199),(821,123709085573234),(822,264946674421302480245042307086),(823,34155991687194967395319822),(824,1139547611030405333),(825,86871888822305),(828,1085466478256726161),(830,3383611),(831,1794151),(833,9187280277962319167632),(834,76171514195260714602004595),(839,123709890977992),(842,4169432579003828797472),(845,9298167939323516395550),(846,309514329630111443708645998618),(847,224308426063974),(850,1135044010866090099),(853,123709890822301),(856,3514703),(858,1080987069696835665),(860,5111746643766496111482519551737903),(861,1121520016501768337),(862,16711614581),(865,3514715),(867,1441220604195110944),(868,41875550224929795667250472380984057888),(872,132505379938449),(873,3219811),(876,711649014735487006),(878,123705729630353),(882,3383659),(883,136905372565688),(888,97318390079534),(890,1035908187906162790),(893,1504264403250454542),(898,1080944184179867760),(900,1562782060006080538),(903,1053922586415644778),(904,623997044287575753677314777203),(905,9187577489144211177504),(907,37782510941167465194053646),(908,98967590600871),(912,3416445),(913,9298212975316300472413),(914,123709756670152),(915,4612231007314788188192),(917,16108036263),(918,12147957874),(921,16644882547),(922,126457662562382),(928,136353267212366),(933,113810125045895),(936,828750303037988978),(939,12483608691),(940,15100780689),(946,1135044011470151795),(947,8486484175187219120243),(955,9187564043223227007144),(956,1360019),(962,123709823811791),(970,1441184320109936669),(971,1657386792527724591),(978,132506252353650),(987,837749804301860922),(988,136903493353653),(992,981864992377716826),(994,1008886590141939808),(995,127008694313117),(996,132505983885488),(997,1414221546486456346),(999,1878069771875614780),(1003,4169450593402606714912),(1005,139104932921525),(1007,136904768708820),(1010,1711436585662906427),(1018,9298244509318241714379),(1020,87421711704209),(1021,7342772080645575729849003298643998),(1032,9298244509318241820880),(1086,136350045986846),(1087,1927573629823090714),(1096,76171514199764861837590708),(1097,1121528813869990002),(1100,1080966175620202557),(1102,2213825487468602114080),(1103,136355549855856),(1104,113813011112078),(1106,3383583),(1110,10551947470165694996502),(1111,114363102224523),(1113,136354878718048),(1114,3547457),(1115,4612208486565724749856),(1116,842268247806033966),(1118,3383599),(1120,8486484160886587252763),(1122,8855473062466563088465),(1128,41875550200192758055287337251053502480),(1129,11585361481450796834863),(1130,136355147202666),(1132,41875550224941885146564326238527291406),(1133,1441214006924009504),(1134,8855419025868775497821),(1136,1080949679992578107),(1137,136354878406714),(1140,11142315338119512449038),(1144,8043708259925788049435),(1145,136351858401432),(1146,109962371203209),(1148,14508844018487257410519054),(1153,2213825479221526577166),(1158,3514721),(1161,3579082725449796026397),(1162,2213825487468333629454),(1169,86446239720617418101612558),(1170,1932159145617358880),(1171,3579082729847909646368),(1172,3383643),(1173,1360149213027319846),(1174,4612172457768638611488),(1175,3416379),(1177,16711631001),(1178,1134987379708313724),(1179,1450153),(1180,3547439),(1182,16711565465),(1187,9799024774),(1188,842260551895662682),(1192,176476985614350),(1194,3383631),(1196,3416411),(1199,72543851193608898044100723),(1204,138550948626493),(1205,1035930179346415677),(1206,9298212975317508284491),(1208,2066251526631850164238),(1218,3481969),(1219,792676968012324879),(1220,1135030266030686301),(1221,1080987070167130256),(1223,1441182670238515217),(1224,2066251534878657216526),(1225,87421711761561),(1227,87971601817747),(1234,2213825487468602064910),(1235,8265127720761850642528),(1241,131951059410991),(1244,120407261962397),(1247,9298140911124588765262),(1249,27808651491857247890653210),(1251,8855364983772758269967),(1252,16711614569),(1253,16710967353),(1254,114363102126219),(1259,87421711687815),(1263,7464550728467797728579036809797680),(1265,5111746641952664380945541043281967),(1266,1035941177415950490),(1267,18136064199188913963876366),(1273,12416385161),(1274,1121528813870252208),(1278,1116979579207491614),(1280,16711590054),(1282,15200626076826045120544),(1284,114363102093451),(1285,3579082731499056005146),(1287,9298212976973084999866),(1290,1441220603993825312),(1292,132506655146153),(1293,12987052816778052313120),(1295,37782916796576828322414617),(1302,16712081577),(1305,15906644173),(1308,1135033560404377661),(1316,1085495067303846033),(1317,1080992019110232231),(1318,29319845736435871566487583),(1319,128105655402662),(1320,1859771),(1321,190225914232923),(1322,5111736740245000817941403268407328),(1324,15089999657227509891106),(1325,4612172457219889520669),(1329,1945642460533882959),(1335,136904298463377),(1336,14315123789751940145186),(1338,981886983818403975),(1345,1441278881935360032),(1347,87420772114478),(1351,414381198799355918),(1352,2213861508018545573910),(1353,544757697290793403921059741836),(1354,93468018221102),(1355,55613945279942773631615007),(1356,227055325896730),(1358,87971601719431),(1364,1558314196654317597),(1365,126454307119132),(1366,127558852821031),(1367,34155733486844772637818912),(1369,14020088509751939129436),(1371,1925234),(1372,1532018),(1375,2072690),(1377,1080984870673580113),(1382,1504289697051574351),(1385,393711479088640953196671664142),(1387,237499880955918),(1389,16980582581),(1396,16711999657),(1399,4611951757196500664346),(1400,39881383643373516288566959917022797856),(1402,16712007833),(1404,123705729720467),(1411,14905419600110645796898),(1413,123705729695897),(1414,8892168412026620747834),(1419,94905289007702009469853725),(1421,1657454962584191024),(1422,2213875027614258954266),(1424,37783101309046964621672465),(1428,1008926719497068587),(1429,1441184319573041169),(1432,11031603344631304355874),(1433,72543814313632103021019278),(1435,936862535705018507),(1437,11806479189566281744401),(1438,1121528813870399654),(1441,927828394320977935),(1451,810742502202261534),(1463,1504261105521393743),(1464,12322906976431257542670),(1468,87420973490319),(1469,10671571079),(1472,2957607),(1474,8855491084563197567006),(1480,1008923428546789520),(1482,12987016787981905813536),(1485,8892141388778314014750),(1489,9335174030106943537182),(1491,126454441336862),(1492,8634058098081557733406),(1497,9298140884736309698590),(1498,8043694749126906568850),(1502,16443195571),(1509,129203220398110),(1510,129203220455454),(1514,1589821252104052765),(1519,9298086833846011830353),(1522,1558296054712459295),(1524,11843372707404541820988),(1528,101165808476307),(1533,87421711687819),(1535,16712007861),(1544,124806650757288),(1551,842272647530389658),(1556,136903225057464),(1557,842272647530389643),(1560,86869069873182),(1567,8265123242997524987979),(1572,225322920576877649162462814222),(1574,1035926881885814886),(1577,1441214007192444960),(1578,1621361843598065703),(1580,23878056036510077672480790),(1591,5276039047450007519264),(1598,12322861933837510909966),(1600,1085497267669303441),(1621,11585037196439035723823),(1629,86441553765684210439553055),(1636,96768164479022),(1639,14020088509750865256508),(1640,1135020366264647741),(1643,1121528813870096557),(1648,10551893420373096783894),(1656,2914855805465093472273),(1658,101164868780166),(1659,1035908187906162803),(1661,126458870521952),(1662,34156139337732942140399648),(1666,9298140877039728304144),(1667,8265136755452319170704),(1672,37782510941178462122401809),(1673,8043708243427744768027),(1678,120407194820742),(1679,136349106462736),(1682,139104932765880),(1683,32342123247850964247633937),(1693,136354475171936),(1704,309517351944682983435171766286),(1705,5801308950768048777645503533146144),(1706,9150639005135377129515),(1708,7600896314764337471503),(1709,128658296430698),(1710,132503030833198),(1712,981883686357368922),(1716,127005002678318),(1717,9298240005716868702286),(1719,9298140900131283918875),(1726,9298212957725321977899),(1731,136355548913776),(1732,131956831314032),(1743,127008761061545),(1747,1040432679731060874),(1748,87971601727633),(1750,10738720902),(1751,120407261962387),(1753,9150512881256066572303),(1754,113810125045899),(1756,9298240005718076661856),(1757,136354878570574),(1758,8043618171438351753274),(1759,102816350814342),(1765,842260551761551505),(1769,37782879822005744863281169),(1770,126457864634502),(1775,4462655056206179551408873255616652),(1776,4612231007314721071136),(1784,1507475),(1786,123155504037921),(1790,87421510361227),(1793,32341680530503392922173457),(1795,29319845682389375690997777),(1796,85772108693537),(1806,1035907086716551217),(1807,1121530463741853896),(1808,11946483758),(1813,1117019161894559803),(1814,123708548259985),(1817,4464621025927287398432),(1818,104580127104908852632076347),(1824,37222197420689303460929253647274082444),(1828,896344759624742151614636867626),(1829,7342856270845887489854323978526750),(1835,481935743771074574),(1841,96768432914478),(1850,1711436585662906397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522499 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76a0f4c4f103cd 0x3ac54a41db872a 0x89c008807b0d8e 0x1bd424d80990e2e) (w 0x202c44087a7108a 0xe5c2f580750b92 0x76c2f5822f0bee 0x39c0e340eb99f6)) (q (w 0x8bc0fa831f0632 0x2b42f58185026e 0x7f2073c1db01d6 0x2a4c0e2842b0de2) (w 0xe41c284cb00f2 0xe5c1c682bd1266 0x1e61af8adb00ea 0x34c3a28bd50a95))) (q (q (w 0x1e1c24e801900f6 0x1e9c62680790386 0x1724028880b10aa 0xe5c56d805b1b12) (w 0x69a00cc1db00ea 0xe5c028c18b08b2 0x231459040798b4a 0x215403c809f0e8a)) (q (w 0x36242e4880b1102 0x6607380191ab6 0x1bc4215807703f9 0x4dc1c28039038e) (w 0xaf4499838d030a 0x2b456d824d072e 0x51c0d3407980ea 0x1694069c0ad0316)))) (q (q (q (w 0x39c1cb801900f2 0x1e655b801983b6 0xa6c14983870e6d 0x3ae14a819c81cf) (w 0x205440280e71005 0x1e42073c80d101e 0x17a0a3c9891226 0x5b40b781c50206)) (q (w 0x14c1e58a4d092a 0x1792029c3b7176a 0xc7c1828a4b177a 0x714549405f927a) (w 0x262c22683f300be 0x14c450840b1666 0x213c3a78423028e 0x211c2ae873c80a7))) (q (q (w 0x40c24d8be48207 0x1a2c3488929130a 0x14e11980530d8e 0x1a74577853d1259) (w 0x212444785d50936 0x14e11980531106 0x6ec54881150c21 0xc2418f83df093e)) (q (w 0x2a5c3eb892d0842 0x217c02c873f0692 0x1f0c428883f1b72 0x8cc073805310b2) (w 0x3ac14d83170526 0x2afc05081a70076 0x1e41cb85190ade 0x1eda029c1db0032))))) (q (q (q (q (w 0x13ec00940598142 0x2ac3e089350f8a 0x284052809f00f6 0x29428c823300b2) (w 0xe5c55f8053013e 0x17c0e340138032 0x61409b838d0222 0x2b405081870532)) (q (w 0x76c00c8013072e 0x6611386c68027 0x4e00483950025 0x14e1c684530bf9) (w 0x1ccc2f5822f19ee 0x3aa02ccab7056e 0x102c1f483d103d6 0x4c56d8503049a))) (q (q (w 0x1442d2405f80b2 0x1d402c828b00be 0xe3428182ca80a3 0x1e6399801300bf) (w 0x169422c80a519ed 0xa2c399805100f2 0x22bc1fb405180b2 0x69c3c281530716)) (q (w 0xa2c0508567071a 0x4c0d7805100b2 0x2ae1c184e080f3 0x1edc49a81d503a2) (w 0xa2c05087c1018a 0x29403d8519157e 0x14402c807901cf 0xa6433589cc80f3)))) (q (q (q (w 0xa2c02880790142 0xe5400480590026 0x146000887c8027 0x16617087b90715) (w 0x162011c2e10045 0x8342f582470632 0x24d405587c080f3 0x8c06281d503a2)) (q (w 0x4c052807b072e 0x17dc10685eb08f2 0x4c028807500f2 0x14413580128157) (w 0xa2c67b40c587fa 0x2ac06285a50316 0xbd404c80108157 0x2ac01183850852))) (q (q (w 0x4c02880c500ea 0x1e400585a48157 0x1ccc1cb807501a6 0x4c1fe80ab015a) (w 0x3c6ae80ea80f3 0x69a055c013048a 0xdc00840c58142 0x15bc22a850905ea)) (q (w 0x2ac07380c4806f 0x6bc1cb8ab70ade 0x4440e340d380f2 0x61c3968185054e) (w 0x1406280ab015a 0x4c55f8ab70516 0x15bc05540ad815a 0xe5c01b8ab70532)))))) (q (q (q (q (q (w 0x4c03c80d3015a 0x29d2009c009072a 0x69201bc09513ae 0x22ca03cc94705ae) (w 0xe5c399805d02fe 0x2a4051807880bb 0x4c0d7873300ba 0x4e47158b1c80bb)) (q (w 0x2844a38db5023e 0x227c47182a30472 0x17446a8733035e 0x17600483970026) (w 0x37d43e28bfb0f05 0x251c08b89cc80f3 0x6bc02e87330142 0xcc202ec395072e))) (q (q (w 0x6204ac49b057e 0xa8c42288810936 0x4c2fb8d890b92 0x11e42f58ba719f6) (w 0x17c051c395156e 0x10d43a240a980ba 0x1a141a484e30b16 0x17241c688811182)) (q (w 0x17dc054847900ba 0x2adc5d380a30026 0x2952051c009072a 0xb6c054cd5b0b92) (w 0xe5c05a80a30026 0x178426f40ab8316 0x42405f822b1416 0x1a4c452890d115a)))) (q (q (q (w 0xb2419940ad8d16 0x78c33483bb125e 0x2b446d830f01f6 0x2240428343068a) (w 0x31243b483d5163a 0x218442a88451182 0x8e40ad82bd0f9a 0x36246ad85c90546)) (q (w 0x11e400980a300ba 0x3622055cba70156 0x2ac05180130152 0x2afa055c5190153) (w 0xbac26d40ad8152 0x10744868721016b 0x73c37f86f9083e 0xcb454c40bf8afe))) (q (q (w 0x281405a40c58112 0x36205ac6cb0e3e 0x78c05a88bd018a 0x2fc28785210a3e) (w 0x126c2a08353069e 0xa8c55f88150aaa 0x203c40588051006 0x17343da8807101a)) (q (w 0x211a05ac01300ba 0x215c44487230032 0xae41e581648033 0x8e447c807b08a2) (w 0x213c693874f0546 0x210205fc0131ade 0x1041a485010c6e 0xa8c1cb86c9017e))))) (q (q (q (q (w 0x8e403980a10026 0x4c15180ad0032 0x28c05480ab016a 0x1ce1a480948033) (w 0x21242ea8abf111e 0x2d400c8859019e 0x28c02e80130156 0x2afc3d840198152)) (q (w 0x1eac3d087a90082 0x2a400c87990f46 0xb7200cc0130146 0xe5400c409585ca) (w 0x6402f805c8033 0x11ac70f40a9872a 0x1741c685fd0157 0x1464054c3950152))) (q (q (w 0x1a343e78d7c815b 0x7c42a08c53163a 0x12540cf85a912d2 0x159c1c687851c3e) (w 0x2afc00982a300ba 0x2b405180190152 0x1c7c2d48e74816b 0x19f470f84950f16)) (q (w 0xcc41c687850eb2 0x349c1a485670e92 0x220c2ea8849111e 0x2b405a880f019e) (w 0x640548abf0026 0x661ca805d0146 0x143c0ff8b8118a9 0x227410a83a30036)))) (q (q (q (w 0xd242bb87d7134a 0x2a455f87b1170a 0x1eac3d482a30472 0x1742e680190f32) (w 0x6600480130146 0x89c15f82810d8d 0x2154422849b0e2e 0x37c1a485c91182)) (q (w 0x17400985f708f2 0x28e1fe826a8037 0x1bd2054c05d0032 0xe5c0c585c908b2) (w 0x211411c8072815b 0x202c44088c110aa 0x2a405685c91ab6 0xe5402e80130036))) (q (q (w 0x1392039cab70037 0x24cc72040a988a2 0xf04038831709a2 0x2824205804d0172) (w 0xe14214806b0796 0xe5c05087b70152 0x6c55f85190ade 0x1c600c805d00e6)) (q (w 0x2224693806b0e9d 0x2692056c84f126a 0xf0439e829b00fe 0x1f046b0823900d6) (w 0x2d62148385108e 0x2e6387806b0a8d 0x1ec14d81010815 0x2e411c89e715de))))))) (q (q (q (q (q (q (w 0x2d205fc3490852 0xd2405f8133145a 0x2840548429015a 0x1cc28c856f00e2) (w 0x4c02e8397157e 0x2e9c00dc01b0032 0x31ba039cab700e3 0xf2c398840b0542)) (q (w 0x2a428486d900d6 0x1ec41a484510142 0x1ea411c8071157e 0x64009839700e6) (w 0xe5400d879900ba 0x1c9400582e08037 0x4aa005c43307fa 0x13e43c34071818e))) (q (q (w 0x211444082e1003e 0x10cc02f84790b92 0x17400c801b0016 0x115c03884e68017) (w 0x1fd440884f11b3e 0x9a41c789f50146 0x174009800b0a4e 0x2e00c801b0866)) (q (w 0x7c4035862b0e6d 0xe3427c87b712d2 0x10cc1cb80a10152 0x6c02e8ab7019a) (w 0x64009800b157e 0xa6c17980b880bf 0x1f244b481f108ae 0x2a41c684f907d2)))) (q (q (q (w 0x33402f80a109c6 0x4c1cb8abf156e 0x6400d843300ba 0xe34057400b8016) (w 0x64219800b09c6 0x4a005c0090036 0x273200cc397041e 0x2844a380a90852)) (q (w 0x14dc70f401b872e 0x641cb838d034a 0x6a009c05d0026 0x4c00c8abf156e) (w 0x2e1ca805d0016 0x24345ca85f70d35 0x17243d38a830d26 0x1eac3d087b10692))) (q (q (w 0x2c16780170f3a 0x1e9a009cab70bd6 0x2c00b85c90196 0x17b45b7879e8033) (w 0x1ec42e4802f12aa 0x6471982a30082 0x1eac3d087a9082e 0x5c3c987a30f3a)) (q (w 0x660058013059e 0xba200bc00b002d 0x1ea455f87b10692 0x1e643ce87ab0f42) (w 0x640058013002e 0x6606580d08027 0x17ac1ce83810b6d 0x6403a800b076a))))) (q (q (q (q (w 0xba00dc0cb007a 0x2aac4aa82311c3a 0x211410887cd16de 0x116468e829080bb) (w 0x356c02e880a80bf 0x26c35a87350b92 0x17c26c80f5030e 0x6c00c85cd0eae)) (q (w 0x32c009803d0016 0x50c02f84d88033 0x6e005803d0bea 0x660098019013a) (w 0x4c00c82970035 0x11942fb884c8033 0x17640985eb112a 0x7e403d80f30be9))) (q (q (w 0x1746aa892b050a 0x1f74151802f117a 0x17142e484171026 0x4c00580190e82) (w 0x17601485f4805f 0x63a02fc24b0332 0x56423083e50c02 0x137c26e8581074e)) (q (w 0x1ad446c81c7122a 0x12042fa8b7903f2 0x146c57a80430302 0x1c0436a85f713be) (w 0x61c2f6807b0236 0x4c02f85e91a3a 0xbc00c800b0546 0x25a4556891480d7)))) (q (q (q (w 0x277c28d806b04b2 0x1c042f685f709e2 0x34740c3807b0236 0x2c02f85e90546) (w 0x2002035c0130032 0x1e22038c00b0b0e 0x105c5ca8b6f093a 0x61c495813900e2)) (q (w 0x1ec45e8955121a 0x236c181868b0d26 0xb6402d83010612 0x251c0fc872b17fe) (w 0x16e2f585e90bea 0x344c03884f51639 0x2b4a039c00b1002 0x105c07a818700f6))) (q (q (w 0x17ac02d825900e6 0x2b5a02dc2a30016 0x38d440040a38236 0x1a4c494890d172a) (w 0x26244b48c530d16 0x28c4df40a98016 0x4e40c3807b021a 0x251c35a88d103f2)) (q (w 0x2a412c82310bea 0x17c2f4806b00b6 0x2c00c802f0546 0x26cc08d402f8026) (w 0x361a02dc07b16f2 0xbc6c4405f805e 0x26cc128888e80d7 0x61c03d8b790bda)))))) (q (q (q (q (q (w 0x2b604e880f1a3a 0x13c43f892501ad 0x61c47088dd023e 0xa6c4d98b790462) (w 0x13bc05140af813a 0x121205ac8370d6a 0x237408f887f0d86 0x2de4118818711c2)) (q (w 0x2bd447a80af016a 0x1c1405688490e56 0x7e403585e90722 0x27440780190bea) (w 0x17c017800b0026 0xd2459489a4805f 0x61c03d85ed10be 0x28a02fc805134e))) (q (q (w 0x20b435a873f0106 0x215a035c8590546 0x2c7442f82390bd6 0x1e0c2a28347003e) (w 0x8c403540ad907e 0x21542f4805f015a 0x4c00588050b92 0x6401788590546)) (q (w 0xbe05382708033 0x17e4a38a530485 0x2e543658929005e 0x200440a88030936) (w 0x20aa035c0a10016 0x1b0c486805f172a 0x167408f898910fe 0x2c4a38243054e)))) (q (q (q (w 0x146455f806b04fe 0x1ae00980190142 0x8240538a87128d 0x2ada057c0e1015b) (w 0x10411040b98032 0x2c400882f106a 0x22c23281028083 0x1acc36a87010c42)) (q (w 0x8c446880830236 0x10420b8abf0152 0x4c1518519156e 0x10600c800b00d6) (w 0x7cc494800700bd 0x6cc26e83090d96 0x1c242a7405f8936 0x8c40c3878b023e))) (q (q (w 0xd2402f86b50136 0x212455f83b9111e 0x203c41b809d0a32 0x220c00580190026) (w 0x19b202fc0410172 0x8c435a89b309de 0x33c1dc80650f16 0x146455b88491106)) (q (w 0x1ae0058837101e 0x17a045c14b1bf9 0x64009804100d6 0x1e0c1188af08083) (w 0x215c6dc8c3f14b6 0x20fc55f885f156e 0x2c402851910b2 0x4e00c80410026))))) (q (q (q (q (w 0x7e433e88d305fd 0x77c44e868b0612 0x6611c82a318a6 0xe741d582a90b6d) (w 0x1d12020c3b5089e 0x1d4020405f8eb2 0x4c0058733007a 0x2f944b587088083)) (q (w 0x16dc27184950992 0x136422987670756 0x202c009800b076a 0x17a035c8c1108a) (w 0x7c1a487870b82 0x172403587a680bf 0x1ccc03a803d0082 0x26e0d889b880d7))) (q (q (w 0x21fc20d86b11599 0x64c4b5874501ea 0x20cc00d8af9040a 0x4c02085c91016) (w 0x1066c4806b0016 0x5ec098406b8a32 0x38b414640a98ace 0xab4040846c8173)) (q (w 0x20044018737101a 0x20d205fc00b0f32 0x19a062c73b1642 0x1cc439e87470266) (w 0x119c3d440678692 0x19c1568b210d8e 0x2b0c17680bf018a 0x2c0bd80a9157e)))) (q (q (q (w 0x1ac0208013156e 0xa0c21f4067835e 0x175442488370152 0x2adc03387ab1106) (w 0x1040058013035e 0xacc4a3406780d6 0x31e0d88af904ea 0x3364a3815504ed)) (q (w 0x332068c277128d 0x4c033806b018e 0x5ec6ea84e280cf 0x1ac0058007019b) (w 0x19a003c0130082 0x1e02080070142 0x146c34585e30bcd 0x1c043a2858307c6))) (q (q (w 0x1034227823d0a0a 0xec4271808d0546 0x362439a87a710c2 0x2c00987330b92) (w 0x106c0644041800e 0x1e64400880b0e6e 0x19e003800b101e 0x1d9a020c0410a31)) (q (w 0xc2433885e7075a 0x17c04684ab1102 0x202c42288c10546 0x2c2e48d890e6a) (w 0x19a02fc013000e 0x104009800b0152 0x2c0544067835e 0x1040d7805f0026)))))))) (q (q (q (q (q (q (q (w 0x2c47881ee80d7 0x1d140f288808193 0x2afc06485851182 0x17c033817b1586) (w 0x2d0c4d98041035e 0x19e005800700d6 0x19c43480d5106d 0x17c005817b1586)) (q (w 0x1ac4d98041035e 0x2d0c2c2405f800e 0xa8c0bd80a91586 0x1e9c3ce87ab0b92) (w 0x4c02081af00be 0x251a020c0070016 0x36bc0c1805f953a 0x17426c4067836e))) (q (q (w 0x36a202ec00b0496 0x10400381b7042e 0x106c10c406b8026 0x2c400880b0e6e) (w 0x139c0d88a748153 0x14640bd80cd16f6 0x2ada064c00b0b92 0x2114336887900ba)) (q (w 0x26cc05480830136 0x1ac3a2841b000e 0x4c02080c91066 0x255437d409b8016) (w 0x26c4b58c530d16 0x20cc03587450106 0x2c00980410192 0x4c064887b000e)))) (q (q (q (w 0x1acc20040078082 0x1cdc20d80830236 0x106151800b1002 0x1ae39b82e31019) (w 0x43d785c50329 0x153406e409b800e 0x204c3c785f7068e 0x31c00385c503d2)) (q (w 0x1c05780130136 0xd1c0ef409b8136 0x2e43ac89fd0eea 0x187c39840a98f26) (w 0x30c43cf80a91686 0x1e742e285190546 0x2c3d787ab0f32 0x4003850b0026))) (q (q (w 0x2443c740a98136 0x1bea048c0670462 0x24a40488d1f1b66 0x2254363868b12aa) (w 0x204c00587410546 0x17b442640918b8a 0x347c6d9841b0cda 0x2442f5837b110e)) (q (w 0x2c2e287411026 0x28436e40918546 0x20341dc80410173 0x200428c8803156e) (w 0x24455b40418016 0x326009809b0152 0x26c05480910171 0x7e43e540cd8026))))) (q (q (q (q (w 0x20c34589150cfa 0x211c1a38b2b0252 0x2272069c7890e8e 0x8e415180190392) (w 0x1e0420d83368033 0x34c00c83470e5e 0x36b200cc2a300e6 0x3560d88339004e)) (q (w 0x142c00985190032 0x3240668019800e 0x26c00980910082 0xefc44740418152) (w 0x33c4d288990692 0x1b7455b89b309de 0x104407802b1b0e 0x4c005809b0152))) (q (q (w 0x1a3c21d84e28083 0x1a037c39100de 0x114428240918196 0x1464005817b09c6) (w 0x1cf204dc0130122 0x1e7a054c2290282 0x255437280a91c96 0xd240628a830d16)) (q (w 0x1b4c17681f7017e 0x2c0bd86531586 0x146455b85cd0a16 0x1c0488abf0082) (w 0x17ac4b4409b8136 0x22943458a830153 0x2c3cc8d591246 0x2f940ab848a817f)))) (q (q (q (w 0x234044882b0efe 0x1ec2062c00b1246 0x1e7c3ba801f0bd6 0x24a419782c9018a) (w 0x72c11b88a50cfa 0xa8c6298b1d0d16 0x2fc054825f0a76 0x1a054c7590bee)) (q (w 0x10fa037c01300de 0x3564401880d03e2 0x211a05fc00b0f32 0x8e445287a91976) (w 0xa8c6298b1d0d16 0x1e04046843e818b 0x3141a387750f12 0x1bc03980bf04be))) (q (q (w 0x1c3ac82a30152 0x8a2039c0130136 0x2f420d80a98d66 0x201c3cc88010e6e) (w 0x2c5a189b30f6a 0x13ac12d84e6817f 0x236c4e58582818b 0x354a064c68b0dee)) (q (w 0x3360058b430806 0x1ea43a383e31069 0x255406688e90bee 0x2b0c06488a5117a) (w 0x2fc06281c10f8e 0xdc403989b31686 0x26c02080070016 0x1c472440738026)))))) (q (q (q (q (q (w 0x1b9409287fb01de 0xa8c20680c9117a 0x5ec36984e303ee 0x194c34f8abf156e) (w 0x1c285800b0a32 0x4c04d80410b9a 0x1ec0cd407380e6 0x17d428c409b860a)) (q (w 0x4c03981430056 0x26c21f40bf800e 0x223c2f588831402 0x2fc42485d50282) (w 0x4c02080070286 0x1eac0058837101e 0x189c054409b80e6 0x138c206806f0e92))) (q (q (w 0x4c00383910d1e 0x26c4e387ab106e 0x4c2037c00b00e6 0xc244478d250982) (w 0x22643c5836b1552 0x1a2c32089590eb2 0xe444078cbb114a 0x2124005809b106e)) (q (w 0x4c03980410f56 0x223a054c06f000e 0x2a44d986c70bd6 0x10fc45288830d16) (w 0x1bc42485d51976 0x20dc3d5809b138e 0x4c0058073101e 0x113c39587de80df)))) (q (q (q (w 0x1ce02084590bea 0x10403781b714dd 0x2cc0c3409b8026 0x3405fc0f50153) (w 0x244039809b12be 0x4c003800b0736 0xa8c389407380de 0x1aec27585a7081a)) (q (w 0x1040378205036e 0x2002048c01300e6 0x1462035c00b00d6 0x1f9417840cd80e6) (w 0x261403587971ad6 0x236c34686910e42 0x25542ef83090b52 0x3242968c29117a))) (q (q (w 0x139c20684950d56 0x26cc00581b109d6 0x1cc0578ab7157e 0x4c003804100de) (w 0x6403540418122 0x1a4445e8955130a 0x1044b48c530d16 0x1cc55b80af157e)) (q (w 0x660378091000e 0x4c01580ad000d 0x257a003c06f0032 0xb7c44c40418016) (w 0x33c3368cf1081a 0x21240208ab71106 0x1c4d984ef019a 0xac41b809b0e92))))) (q (q (q (q (w 0x2c0378019101e 0x251a003c0090026 0x33d2009c7f917f6 0x6040c28bf100aa) (w 0x6a403c4019863e 0xda42ba81590ff2 0xae0c48a9d0032 0x7cc3a88da70371)) (q (w 0x264c09c831f030a 0xac2898df5132e 0xb9c393402b8312 0x1e643d787b10692) (w 0x10655f80010f42 0x146003847500a2 0x102035c5c5020d 0x1334020c7af0b8a))) (q (q (w 0x102037c001000e 0x106000806f037a 0x2c40f0839b03a9 0xad4104815d03b2) (w 0x1be0a180070016 0x1ce0d780010082 0x2f3434588bd0399 0x2d0c02889fd131e)) (q (w 0x1ebc020873100e6 0xb32020c00b0002 0x1ac0034051837e 0x40d787af00de) (w 0x1be28c825e80d7 0xc3426d861d07fd 0x1a2c50d836b0bb2 0x19f414e829f121a)))) (q (q (q (w 0x1bc1988b1d0d02 0x33c439880510f42 0x1c2e28c310472 0x1e743d187930f5e) (w 0x1e643ba83470016 0x1bc19840518002 0x171433e8c310472 0x1444fe87950d16)) (q (w 0x1043ba834700d6 0x2400087990f5e 0x1060bd85d28003 0x24cc00040518a32) (w 0xfe4133830480d7 0x14c4352406f863e 0x16bc1f884c900e7 0x1e6003800b09c6))) (q (q (w 0xb040608a331901 0x1c15285ed0382 0x10e403c40918002 0x1c2f680910582) (w 0x95400740918002 0x10fc37a831910f2 0x10e404084530dce 0x1d6403c8745099e)) (q (w 0x3202040c007145a 0x70462680c10ad6 0x7c44083db15b6 0x211446080810f0e) (w 0x172401e880b0122 0x28b4035800b0e6a 0x14400380170002 0x1ae00b80070016))))))) (q (q (q (q (q (q (w 0x141c2d784b500e5 0x1c005844f099e 0x16bc59d82ba80e7 0x1a2c2f582e11102) (w 0x32ec21f88a510f2 0x202c03988451182 0x2c39a85c9011a 0x1c0008051000e)) (q (w 0x14600b800b00d6 0x57c4aa898718f9 0x1b2c187830b055e 0x6cc23282570daa) (w 0x7640ce834909ba 0x945d980db0f3e 0x114428c8ba90ade 0x15ec2e48ab7157e))) (q (q (w 0x1e743d187930f32 0x24cc3a987a70016 0x960288001000e 0x146455f8a0f0ba5) (w 0x1ae003800b156e 0x1e9c01287a10b92 0x1bc3a9402580a2 0x14433f87a680e7)) (q (w 0x11dc20780868103 0x6cc50f88b708f6 0xc6a043c3490066 0x18dc23d84770ab6) (w 0xd2414e8927125a 0xa6c2a981a28123 0x2cec36386090e62 0x1b5436688b50e42)))) (q (q (q (w 0xc3c1858091032e 0x1e4c2bd853b010e 0x16c2043c3490f46 0xcc45b809b88ee) (w 0x24423140338692 0x3a4019830f0616 0x2ea411c8cab1386 0x2ecc15f80870f52)) (q (w 0x1ec41a480810f3e 0x1e842e48abf08a2 0x1e743d187990b9a 0x9403987a70016) (w 0xce003800100a2 0x110c18485a90469 0xd240e085e70bbe 0x16bc03c84c316ae))) (q (q (w 0x174c2b780b70f62 0x28b45d38abf0f4a 0x94039810f0066 0x1443cc80070016) (w 0x9ec60840258002 0x30c0a1807509e2 0xce0038527040e 0x1dda028c16702f9)) (q (w 0x1f6c51683e10ad6 0x5c039c7650a4e 0x1e60038001004a 0x1e42e784cf03a5) (w 0x1c0128001002e 0x17ac2f68426802f 0x1cc45a1840d0542 0x1c5d1821b026a))))) (q (q (q (q (w 0x1d94005879d0f32 0x401280070066 0x195407e4079802e 0x2f2c0a181d9157e) (w 0xb543cf40818b72 0x27d422287a10a32 0xd2467887311736 0x20411c8abf0f62)) (q (w 0x1e7403c8c310b72 0x2c01280170f32 0x60048001000e 0x251a00bc0cb0e65) (w 0x17a4000808b08b2 0xa843a340258e66 0x33c42fb8d5480f3 0x20ec44a874d0692))) (q (q (w 0x17b400585c51026 0x992012c017004a 0xd1c24e88950bd6 0x21342a6878f003e) (w 0x2c2e287411026 0x17a40098025002e 0x20669d80010e66 0x36cc15084190145)) (q (w 0x21e2e287411a3e 0x34ec04080170016 0x19e0338000802f 0x1e3c1bd801f1129) (w 0x17140098813109a 0x19c00081b7153a 0xd1c06e4067802e 0x1ccc063854d0f1e)))) (q (q (q (w 0x5c01285c51026 0x10b400340818002 0x5e00b808b8002 0x7c6aa85eb1129) (w 0x5c3c7834719e2 0x204c41d884d0e9a 0x19c00580810b8a 0x6200bc009004a)) (q (w 0x112417a4019835a 0x6c04c84530022 0x1c01e80750066 0x377a00dc001002e) (w 0x4d466b8b911a0e 0x61c5ff804d0eee 0x4e429383910406 0x8c44a381990bea))) (q (q (w 0x640058259000e 0x400b8007085a 0x4f402e40198036 0x642f481b9030e) (w 0x4005801b04b2 0x6e424981868033 0x400d805d0496 0x7e0e38dac8037)) (q (w 0x149c5ff821b0089 0x9600b801b000e 0x24cc0128073003d 0x1c00b80010bd2) (w 0x146400bc01b0032 0x401b80128033 0x6e00b8abe8027 0x5c153802f128d)))))) (q (q (q (q (q (w 0x3784422401f8002 0x2132012c5c71102 0x943a688951a22 0x238c0058dbb0036) (w 0x64050801f0462 0xf1a017c0170002 0x943c7884d0a9a 0x22cc0178e2b0036)) (q (w 0x102012c01911c6 0x9400c80170016 0xa8419b4025800e 0xce00b8ab6805f) (w 0x9400b80e1003d 0x20f41a48170803f 0xf600588011076 0x1cdc1dc849b1c0d))) (q (q (w 0x106401880d102a 0x22243a78bdf005d 0x380c682402f909e 0x34443a640458e46) (w 0xd240228727109a 0x2c01e8041005e 0x1cfc6e98856805f 0x201402ec82d10be)) (q (w 0x4c00f8ab7005e 0x6400b8abf0016 0x7e00b80ae8027 0x1c9c40a402f8002) (w 0x35f403240679026 0x1963c8884f12da 0x1c9c426854d04c9 0x1ae401e806700ca)))) (q (q (q (w 0x25a44c4802f0066 0x2c55f80190026 0x22c009c025002e 0x400f8024805f) (w 0xee40418a8e803f 0x203440a8dbd0e6e 0xbc55b88011006 0x2c05c801f157e)) (q (w 0x4c00080170a32 0x12434680ec804b 0xce005883b0efe 0x1d3a01ec07901a5) (w 0xf411c8cf101c6 0x6d423480250066 0x2adc00580b90c4a 0xbc4b480130a32))) (q (q (w 0x40038017157e 0xaaa009c009003e 0x251c06880a701ee 0x28400b8001156e) (w 0x400b82a7003f 0x2afc1188040804b 0x400c802b156e 0x200440280170026)) (q (w 0x2fec0eb402f8016 0x40098007006e 0xbe01780248067 0xb0c31b80e90135) (w 0xafc1508cab0662 0x1c44df873b0ebe 0xac2e6882b106a 0x9400d89e30692))))) (q (q (q (q (w 0x4c0008ab70032 0xf6017800b002e 0x47c1638225030d 0xee415f83231956) (w 0xd2467887470e7a 0x211c68887468093 0x114024c0490472 0x2adc4f18349007a)) (q (w 0x6c017802b002e 0x1bc11880190016 0x1c00980250002 0x5c55b823100ba) (w 0x6c01780130056 0xbe000800b004a 0x4e401ec39b128d 0x4d45c8810502de))) (q (q (w 0x24cc49b812b04e6 0x6c448817b1126 0x1c00980170ade 0x9412c802f0066) (w 0x9600c80010016 0xbe0318245001d 0x15bc0178017003d 0x1c0008013002e)) (q (w 0x35c4f98560803f 0x1b444a38187009e 0x10401b8b79161a 0x1ae42b7802b1002) (w 0x2adc01280190036 0x5c050800b08a2 0x4c00f800100de 0xafc58b402f800e)))) (q (q (q (w 0x1dfc41e882b106a 0x27cc11183048067 0x61c027867901ae 0x2de43688947034a) (w 0xcc0328049006e 0x1144050806f005e 0x1ae44c4856f0056 0x6400d800b003e)) (q (w 0x4c0008ab7004a 0x20f2017c007002e 0xbc130881500ca 0x9400d801f0d72) (w 0x2adc005802b0032 0x1c00b80130002 0xc9c000c01700d6 0x2e1ac8000800f))) (q (q (w 0x2009c5f90001 0xcec000401781e2 0x6e0a680008033 0x200fc1490001) (w 0x51400040258276 0xbe09f80008057 0x2019c5ef0001 0x1c1204037867e)) (q (w 0x1162fd80008083 0x2024cab90001 0x4bc00040218042 0x1761698000809f) (w 0x2031c3350001 0xd6c00040658492 0x1ae4a4800080cf 0x2038c1750001))))))))) (q (q (q (q (q (q (q (w 0x307c00040738b12 0x206615800080f3 0x2045c8b90001 0x176c00040919b96) (w 0x28613680008137 0x2051c2530001 0x98c00040a784fa 0x2be5278000815b)) (q (w 0x2016c02d0001 0x25c00040b184f2 0x2de1478000812f 0x2003c00706cd) (w 0x36fc00040b98402 0x652880008187 0x3322063c7330091 0x1ca064c0270052))) (q (q (w 0xb471080c90226 0x28e45f4836c805b 0x2dc03880810536 0xe5c18c809919ea) (w 0x22a038c0331102 0xab41c34081813e 0x1c462680810e8a 0x356c42288810936)) (q (w 0xcc00980750b92 0xfc73140718146 0x56060809f002a 0xfe1c2842905e9) (w 0xc6402c8429166d 0x1d432880350e32 0x193201ac0a50066 0x1d401081511402)))) (q (q (q (w 0x2dc01a86f480b3 0x8c01f8c4c8103 0xe5c040403f8132 0x1d403885c9007e) (w 0x11406380090066 0x126c557403f99f6 0x356c42288810772 0x28c01985c90e6a)) (q (w 0x1c6009803f008a 0x15b403b87c907f5 0x2640118011087a 0x30405683d30dea) (w 0x2114440848f0e8a 0x1cd46ad802d0f4e 0x11403880330b92 0xfc063801300ea))) (q (q (w 0x2e4024800919f6 0x2ac1d587668023 0xeb4352403f8756 0xfe01f85af09c6) (w 0x387a038c3cb080d 0x124029838d0cbe 0x14e06380450066 0xc1c01981510009)) (q (w 0xe5c02780c30022 0x140b08306809f 0x16446ae80730066 0x10cc027821f0962) (w 0x26432640058022 0x1d41cb8021016e 0x13e40618682809f 0xe5c1c6803509d6))))) (q (q (q (q (w 0x4402780150866 0x4c02980050092 0x5a43788072800b 0x3f407b80c2802b) (w 0xfa00ac015015a 0x12401ac0450066 0x460028011018e 0x1401682e10739)) (q (w 0x31c00880490066 0x171404b40058172 0x19c00587188023 0x1400081e68017) (w 0x286403983068003 0x50c00b802109e2 0x35a2000c0050002 0x12400280010022))) (q (q (w 0x11c44af81c48003 0x54031823f04e6 0xc7c0588307015e 0x4c2788207008a) (w 0x66c02c804901fa 0x40a183050632 0x31435a4011800a 0x5411f81c10d2a)) (q (w 0x4433980b1060e 0x4c27882070a36 0xa6c18f83090092 0xc640cd805901fa) (w 0x140a18001060a 0x9c36c40118146 0x18c200ac07b0956 0xc2401780150356)))) (q (q (q (w 0x16407e829b063e 0x66c0088055023e 0x50c00083050632 0x1140a74015800a) (w 0x4402a80150162 0x418283190336 0x1dda008c0050286 0x16407e80111aba)) (q (w 0x1d418283190336 0x2e400280010286 0x97459880068003 0x1e4a888da800b) (w 0x102002c00504dd 0x196c33181ff03ba 0xc0c255804702d6 0xa22008c2a30a56))) (q (q (w 0x48c6f8401581fe 0x84c00240178ef2 0x2ec4b8834f06a6 0x2f4380890318b2) (w 0x42002c08d0546 0x12ac4c880e5003a 0xa1a008c2a3011a 0xc143ac81f91686)) (q (w 0xe940d0401d8002 0x160c2308557043a 0x1c26f84dd0f2e 0x8f420b86d50e02) (w 0x1714443887110ba 0x1d0428582a3011a 0x7e44e4866e8043 0x105c0038309060a)))))) (q (q (q (q (q (w 0xc0a003c2a3011a 0xb61518915012a 0x1b8c1848a590459 0x315410a83050b56) (w 0x104401681f90006 0x1c043cb8667082a 0x36e442b885f047a 0xa8c00387c310a2)) (q (w 0x1e046850b0b9a 0xc2d584a50c05 0x1e5c2be802d083a 0x1b54380872913be) (w 0x4b4242402f847a 0x12c4df8405031a 0x2bd43af80451056 0x277c3cb851b083a))) (q (q (w 0x21436286d50e02 0x20b46b5802f0112 0x20f42178835105e 0xfe2e6850b0f76) (w 0x1144df86bd1565 0xc2404a86f90e42 0xfc45a8a8311b6 0x20f43dd850b0b9a)) (q (w 0x20d44168001085e 0xcc0098001000e 0x21542aa802e800f 0x17243e688611102) (w 0x1cd4151808d1ab6 0x4c00085cd000e 0x8439940078066 0x1e0098001000e)))) (q (q (q (w 0x121c20283710ed9 0x21640b3885910d2 0x16b466788488043 0x8452c861d008a) (w 0x1f5443486d50e52 0xa7c14e8859111e 0x1141f3402f8002 0x296401086cb12aa)) (q (w 0x21a401788b506d6 0x216444788370faa 0x2bd2017c001053e 0x3e40bc403f8a2e) (w 0x65c58386d50862 0xec01f876d0616 0xc146f8820b0e0a 0xa7414f802f0612))) (q (q (w 0x20dc3ea88690002 0x1db2017c859111e 0xc241878305007e 0x1a2c1b6836f14b2) (w 0x8f436a802101de 0x1f544348001005e 0x361c6c4888f106e 0x40198007138e)) (q (w 0x13e43c840078026 0x100421f840d024e 0x1acc022896d109e 0x23443a8889047a) (w 0xd8400840218002 0x1734387803b000a 0x146c35284e2800b 0x463238667081a))))) (q (q (q (q (w 0x1c0402280050aaa 0xa8c010808d047a 0x1f43df40058002 0x5c1cd8045000a) (w 0x10c376850b0722 0xa8c046811b0e02 0x296430240058002 0x85400186e30b56)) (q (w 0x199c20a841118aa 0xe2aa8647005a 0x4c00380330009 0x1cec3ac8cd0800b) (w 0x1c0445a84a71506 0x20f441a8d6b0022 0xcc002882f0f76 0xd400380130002))) (q (q (w 0xc44a4005800e 0x221c3ee88710066 0x46c2e287010e52 0x142c3a082a3011a) (w 0x1ccc00280130002 0x1acc5b84003800a 0x1f1c3138ac3000b 0x21246a8878b0eb2)) (q (w 0x4019888f008a 0x271c6c48883106e 0x4c00080070006 0x33f4022869a8007) (w 0x1e8401987b10aaa 0x1eac00987a90f3a 0x72003c0010006 0x24e40b188db0612)))) (q (q (q (w 0x15540088701116a 0x4c3d480330f62 0x1c00080030f56 0x1d92001c00310fa) (w 0xbe2003c0030066 0x14414e829f032e 0xdbc090836c802f 0x1a2c3658016803b)) (q (w 0x7fc11d8288802f 0x86085865d022a 0x29c432b81ff0029 0xc2c50a4015853e) (w 0x14436a88b5002a 0x394085829f0042 0x5c452817719c2 0x5600b88bd011a))) (q (q (w 0x144077868b0039 0x1da400a811b0daa 0x2184440885500de 0x2346ad85c90f9a) (w 0x1200ac7350026 0x1143a28845094e 0x21842d7840d088a 0x356c2e482e10f9a)) (q (w 0x1cd40008013011a 0x40038033002a 0x11442640038006 0x56022859a800b) (w 0x54002808d1cad 0xc2e28013110e 0x1d32002c0010066 0x35443c78759023a))))))) (q (q (q (q (q (q (w 0x2254443884d0772 0x1142e287dd10e2 0x404680050026 0xc3a080330006) (w 0xc003887c8007 0xda001c003174e 0xe54001400585fa 0x2acc2d48e1e800f)) (q (w 0x261400888550936 0x155434686910e42 0x642008c87b1102 0xc24182871103da) (w 0xcc43d801111b6 0xe3442280131ab6 0x412586f50316 0x1c00183970b92))) (q (q (w 0x5621b80688023 0x11c403080710389 0x6943c3806300da 0xa84255811f024e) (w 0x62c42280150e8a 0xe5c12586f500ca 0x11c427c81c4802f 0x6943c380630812)) (q (w 0x1d1415084ab024e 0x5c02a804d0126 0xc6418f8c4d0072 0x62c4228309063a) (w 0xe5c000824b0dea 0xc140fd85e6802f 0x1fc00a8744803b 0x5c626803900f6)))) (q (q (q (w 0x7418e8319063e 0x92c37a838d0022 0xe5c00085c9000e 0x1c39940038006) (w 0x1c5d340038006 0x272001c0090006 0x1ec08d805b0546 0x29c58d80b4800f)) (q (w 0x71c03c800f00ce 0x26cc35a870106e2 0x15c026800702e6 0x61c6d68947011e) (w 0xc24181400f95d2 0x61c18081f900f6 0x3c02e809d0ef2 0x3e001800116f6))) (q (q (w 0x92c0c3805b14c5 0x1cd46c48855082e 0xc00085c9001e 0x215429480a0801f) (w 0x172401e87351b12 0x6c012802b1312 0x4019800f003e 0xe54125400f8006)) (q (w 0x460008db5128e 0x560078003072e 0x5e00f802b128d 0xc0078397002a) (w 0x24405f400f8012 0x105c5664015801a 0x17143a086b310ba 0xc0008187000e))))) (q (q (q (q (w 0x760078d87001e 0x3c00e83950e65 0xac0188946803b 0xc00e8021803e) (w 0x179a007c009001e 0x15c0e3800b000a 0x2ba41b88b3d0a4e 0x61c26c894716f2)) (q (w 0x29243bb40058302 0x8c059824f0a4e 0x3402e824b0132 0x61c0078001000a) (w 0x21c69d40058006 0xbbc01b400b96f2 0x23cc50c81190e32 0x5412587791be2))) (q (q (w 0x14005800d00ba 0x13c40018001030e 0x3c00980450066 0xa002c00316f6) (w 0x1d2c002800b8022 0xc1a002c003000a 0x7c4a380290032 0x2202007c0030056)) (q (w 0x356c422878706ca 0x12008c5c90e6a 0x2a2002c009001e 0x360068549036e) (w 0x2792007c04512bd 0x2de4007876505c2 0x1554220400f830e 0x225441d874d111a)))) (q (q (q (w 0x1c3808595110e 0xc144798072800f 0x1ccc0fc8a19060e 0x1e3c1508355122a) (w 0x1c2e28d1f112a 0x1ec5bc8033001e 0x13c40c3800d01aa 0x400180050026)) (q (w 0x2c2c0018b7b0016 0x1e00480050006 0x7c00281b700bd 0x2600180070056) (w 0x1c00d802b12bd 0x42005c0050006 0x24d41c181d70946 0x1ac04d81d503a2))) (q (q (w 0x6c015801f023e 0x9470480330016 0x4c0048003000e 0x3e1058b3c801b) (w 0xee404184a3151d 0x21143c387451102 0x3c2e487351ab6 0x24019800b001a)) (q (w 0xc003801b004a 0x26000801309e2 0x2e0018017000d 0xc00380090041) (w 0x360158da88013 0x61400680270165 0x140008009036a 0x60018007003e)))))) (q (w 0x12400083970015 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h32 h59 h75 h91 h96 h97 h107 h108 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u123 := (R u59 Z3018 59)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u105 := (R (R (R (R u107 (R Z2219 u75 75) 107) u108 108) u111 111) u123 123)
  have u99 := (R (R (R (R u107 (R Z2221 u75 75) 107) u108 108) u111 111) u123 123)
  have u35 := (R u99 Z1746 99)
  have u41 := (R u105 Z2064 105)
  have good : Claims4 f s2522499 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4053,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z948 91),(R (R Z1982 u47 47) u55 55),Z3197⟩,⟨⟨Z309,Z4157,Z309,Z309⟩,Z1132,Z2276,Z3595⟩,⟨Z497,(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3832⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),(R u98 Z1736 98),(R (R Z2883 u55 55) u64 64),Z3951⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4093,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z998 82),Z2030,Z3337⟩,⟨Z340,(R u32 Z1190 32),Z2338,Z3639⟩,⟨Z619,Z1436,Z2654,Z3874⟩,⟨Z790,(R u34 Z1810 34),(R u125 Z2945 125),Z3972⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4125,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1048,Z2055,Z3462⟩,⟨Z379,(R Z1232 u96 96),Z2367,Z3738⟩,⟨Z652,Z1500,(R (R Z2721 u55 55) u61 61),Z3910⟩,⟨(R Z824 u96 96),Z1874,Z3015,Z3998⟩⟩,⟨⟨⟨Z244,Z4141,Z244,Z244⟩,(R u18 Z1088 18),(R u34 Z2128 34),Z3519⟩,⟨(R u1 Z408 1),(R u18 Z1296 18),Z2476,Z3799⟩,⟨Z697,(R Z1548 u96 96),Z2779,Z3930⟩,⟨(R u18 Z894 18),(R u34 Z1917 34),(R (R Z3119 u123 123) u128 128),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4058,(R u65 Z25 65),(R u65 Z25 65)⟩,Z962,(R u99 Z1991 99),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z317,Z4161,Z317,Z317⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2301 u41 41) u61 61),Z3613⟩,⟨Z513,Z1394,(R u98 (R u82 Z2587 82) 98),Z3849⟩,⟨Z777,(R u98 Z1742 98),(R (R Z2906 u119 119) u128 128),Z3956⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4101,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,(R u82 Z1009 82),Z2040,Z3395⟩,⟨Z344,(R u32 Z1199 32),Z2343,Z3670⟩,⟨Z628,Z1455,Z2679,Z3879⟩,⟨(R u32 Z796 32),(R u34 Z1815 34),Z2965,Z3976⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4129,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1057,Z2059,Z3467⟩,⟨Z388,Z1254,Z2371,Z3756⟩,⟨Z658,(R u32 Z1504 32),(R u125 Z2731 125),Z3914⟩,⟨(R u18 (R u1 Z833 1) 18),Z1881,(R u63 (R u59 Z3029 59) 63),Z4003⟩⟩,⟨⟨⟨Z276,Z4145,Z276,Z276⟩,(R u82 Z1103 82),(R u105 (R u98 Z2148 98) 105),Z3538⟩,⟨(R u1 Z423 1),(R u18 Z1303 18),(R (R Z2485 u111 111) u128 128),Z3806⟩,⟨Z719,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2793,Z3934⟩,⟨(R u82 Z903 82),(R u98 Z1932 98),(R u127 (R u125 Z3151 125) 127),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4062,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z971 18),Z2014,Z3317⟩,⟨⟨Z329,Z4165,Z329,Z329⟩,Z1167,(R u125 (R u105 Z2319 105) 125),Z3617⟩,⟨Z574,(R u32 Z1412 32),(R (R Z2617 u35 35) u55 55),Z3855⟩,⟨Z781,(R u107 (R u99 Z1780 99) 107),(R (R Z2910 u119 119) u128 128),Z3960⟩⟩,⟨⟨⟨Z176,Z4107,Z176,Z176⟩,Z1021,Z2044,Z3422⟩,⟨Z348,Z1211,Z2356,Z3686⟩,⟨Z633,(R (R Z1471 u31 31) u61 61),Z2690,Z3897⟩,⟨Z807,(R u98 Z1837 98),Z2989,Z3980⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4133,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1071,(R u107 (R u105 Z2093 105) 107),Z3493⟩,⟨Z399,(R u91 Z1265 91),Z2378,Z3762⟩,⟨Z667,(R u32 Z1514 32),(R Z2749 u119 119),Z3918⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1903 u97 97),(R u59 Z3074 59),Z4007⟩⟩,⟨⟨⟨Z283,Z4149,Z283,Z283⟩,(R u82 Z1113 82),(R u98 Z2161 98),Z3546⟩,⟨(R u105 (R u65 Z441 65) 105),(R u82 Z1322 82),Z2512,Z3816⟩,⟨Z723,(R u34 (R u1 Z1666 1) 34),Z2800,Z3938⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),(R u127 (R u125 Z3161 125) 127),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4083,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z983 18),Z2020,Z3325⟩,⟨Z333,(R (R Z1181 u95 95) u119 119),Z2331,Z3632⟩,⟨(R (R Z614 u75 75) u108 108),(R u91 Z1424 91),(R (R Z2642 u119 119) u123 123),Z3861⟩,⟨Z786,(R u99 Z1791 99),(R u59 Z2916 59),Z3965⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4111,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1038,Z2051,Z3452⟩,⟨Z357,Z1218,Z2361,Z3726⟩,⟨Z646,(R u125 Z1491 125),Z2699,Z3904⟩,⟨Z814,Z1866,Z2995,Z3991⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4137,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1081 18),(R u107 (R u105 Z2103 105) 107),Z3500⟩,⟨Z403,Z1286,Z2453,Z3767⟩,⟨Z671,Z1532,Z2767,Z3922⟩,⟨(R u18 Z886 18),(R u34 Z1910 34),(R u59 Z3081 59),Z4011⟩⟩,⟨⟨⟨Z293,Z4153,Z293,Z293⟩,(R u82 Z1120 82),Z2240,Z3561⟩,⟨Z462,(R u82 Z1329 82),Z2541,Z3827⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1716 34),Z2805,Z3943⟩,⟨Z917,(R u98 Z1950 98),(R u127 (R u125 Z3165 125) 127),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4055,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u91 Z952 91),(R (R (R Z1983 u35 35) u47 47) u55 55),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z310,Z4158,Z310,Z310⟩,(R (R Z1151 u31 31) u55 55),(R (R (R Z2297 u41 41) u47 47) u61 61),Z3596⟩,⟨Z498,(R (R u91 (R Z1391 u75 75) 91) u123 123),(R u98 (R u82 Z2577 82) 98),Z3835⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1737 98),(R (R Z2884 u55 55) u64 64),Z3952⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4095,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,(R u82 Z999 82),Z2031,Z3339⟩,⟨Z341,(R u32 Z1191 32),Z2339,Z3641⟩,⟨Z620,Z1440,Z2670,Z3875⟩,⟨(R u32 Z791 32),(R u34 Z1811 34),(R u105 Z2948 105),Z3973⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4126,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1051,Z2056,Z3463⟩,⟨Z381,(R Z1233 u96 96),Z2368,Z3739⟩,⟨Z653,(R u32 Z1501 32),(R (R Z2722 u55 55) u61 61),Z3911⟩,⟨(R Z826 u96 96),Z1875,Z3016,Z3999⟩⟩,⟨⟨⟨Z247,Z4142,Z247,Z247⟩,(R u18 Z1089 18),(R u34 Z2131 34),Z3524⟩,⟨(R u1 Z414 1),(R u18 Z1297 18),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3800⟩,⟨Z704,(R u32 Z1617 32),Z2781,Z3931⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1918 34),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4059,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z963 91),(R (R Z2008 u111 111) u119 119),(R u125 Z3209 125)⟩,⟨⟨Z318,Z4162,Z318,Z318⟩,Z1156,(R (R (R Z2302 u41 41) u47 47) u61 61),Z3614⟩,⟨Z517,(R u32 Z1406 32),Z2594,Z3850⟩,⟨Z778,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2907 u119 119) u128 128),Z3957⟩⟩,⟨⟨⟨Z146,Z4104,Z146,Z146⟩,(R u82 Z1010 82),Z2041,Z3397⟩,⟨Z345,(R u32 Z1200 32),Z2344,Z3680⟩,⟨Z630,Z1464,Z2680,Z3881⟩,⟨(R u32 Z797 32),(R u99 (R u98 Z1826 98) 99),Z2971,Z3977⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4130,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1063,Z2060,Z3488⟩,⟨Z391,(R Z1259 u27 27),Z2374,Z3758⟩,⟨Z659,Z1509,Z2733,Z3915⟩,⟨(R u18 (R u1 Z836 1) 18),Z1882,(R u59 (R (R Z3042 u27 27) u43 43) 59),Z4004⟩⟩,⟨⟨⟨Z277,Z4146,Z277,Z277⟩,(R u82 Z1107 82),(R u105 (R u98 Z2151 98) 105),Z3540⟩,⟨(R Z429 u41 41),(R u18 Z1306 18),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3808⟩,⟨Z720,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2794,Z3935⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),(R u127 (R u125 Z3152 125) 127),Z4024⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4063,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z972 18),Z2016,Z3318⟩,⟨⟨Z330,Z4166,Z330,Z330⟩,(R (R Z1177 u95 95) u119 119),(R u125 (R u105 Z2321 105) 125),Z3618⟩,⟨Z575,(R u32 Z1413 32),(R u99 Z2623 99),Z3856⟩,⟨Z782,(R u107 (R u99 Z1781 99) 107),(R Z2911 u128 128),Z3961⟩⟩,⟨⟨⟨Z184,Z4108,Z184,Z184⟩,Z1023,Z2045,Z3424⟩,⟨Z349,Z1212,Z2357,Z3688⟩,⟨Z634,(R (R Z1473 u31 31) u61 61),Z2691,Z3899⟩,⟨Z808,(R u98 Z1838 98),Z2991,Z3982⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4134,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1072,(R u107 (R u105 Z2094 105) 107),Z3495⟩,⟨Z400,(R u91 Z1273 91),Z2379,Z3763⟩,⟨Z668,(R u32 Z1515 32),Z2753,Z3919⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1904 u97 97),(R u59 Z3075 59),Z4008⟩⟩,⟨⟨⟨Z287,Z4150,Z287,Z287⟩,(R u82 Z1114 82),(R u98 Z2163 98),Z3553⟩,⟨(R u65 Z449 65),(R u82 Z1323 82),Z2525,Z3817⟩,⟨Z724,(R u34 (R u1 Z1669 1) 34),Z2801,Z3939⟩,⟨(R u82 Z912 82),(R u98 Z1944 98),(R u127 (R u125 Z3162 125) 127),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4085,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z984 18),Z2021,Z3327⟩,⟨Z334,Z1182,Z2332,Z3633⟩,⟨(R (R Z615 u75 75) u108 108),(R u91 Z1428 91),Z2647,Z3866⟩,⟨(R u32 Z787 32),(R u107 (R u99 Z1792 99) 107),(R u59 Z2927 59),Z3967⟩⟩,⟨⟨⟨Z194,Z4112,Z194,Z194⟩,Z1039,Z2052,Z3456⟩,⟨Z369,Z1224,Z2362,Z3729⟩,⟨Z647,(R u125 Z1492 125),Z2700,Z3906⟩,⟨Z816,Z1867,Z3003,Z3993⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4138,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1082 18),(R u107 (R u105 Z2106 105) 107),Z3505⟩,⟨Z404,Z1288,(R (R Z2458 u47 47) u64 64),Z3784⟩,⟨Z681,Z1534,Z2773,Z3924⟩,⟨(R u18 Z887 18),(R u34 Z1911 34),(R Z3097 u64 64),Z4012⟩⟩,⟨⟨⟨Z300,Z4154,Z300,Z300⟩,(R u82 Z1121 82),Z2241,Z3582⟩,⟨Z471,(R u82 Z1331 82),(R u34 (R u18 Z2551 18) 34),Z3829⟩,⟨Z752,(R u34 Z1719 34),Z2859,Z3945⟩,⟨Z936,Z1955,(R u127 (R u125 Z3166 125) 127),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4056,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u91 Z960 91),(R (R (R Z1984 u35 35) u47 47) u55 55),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z314,Z4159,Z314,Z314⟩,(R (R Z1153 u31 31) u55 55),(R (R (R Z2299 u41 41) u47 47) u61 61),Z3602⟩,⟨(R Z509 u66 66),(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3845⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),(R u98 Z1739 98),Z2897,Z3954⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4097,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1000 82),Z2034,Z3341⟩,⟨Z342,Z1192,Z2341,Z3661⟩,⟨Z621,(R Z1446 u96 96),Z2671,Z3877⟩,⟨(R u32 Z793 32),(R u34 Z1813 34),(R u125 (R u105 Z2957 105) 125),Z3974⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4127,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1052,Z2057,Z3464⟩,⟨Z386,(R Z1234 u96 96),Z2369,Z3741⟩,⟨Z656,(R u32 Z1502 32),(R (R Z2724 u55 55) u61 61),Z3912⟩,⟨(R Z828 u96 96),Z1877,(R u63 (R u59 Z3019 59) 63),Z4000⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4143,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1093 18),(R u34 Z2132 34),Z3525⟩,⟨(R u1 Z417 1),(R u18 Z1299 18),(R (R Z2483 u108 108) u111 111),Z3801⟩,⟨Z715,(R u32 Z1620 32),Z2782,Z3932⟩,⟨(R u82 Z901 82),(R u34 Z1922 34),(R (R Z3121 u108 108) u123 123),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4060,(R u65 Z28 65),(R u65 Z28 65)⟩,Z966,Z2011,(R u125 Z3210 125)⟩,⟨⟨Z320,Z4163,Z320,Z320⟩,Z1158,(R u125 (R u105 Z2308 105) 125),Z3615⟩,⟨(R (R Z536 u27 27) u43 43),(R u32 Z1407 32),(R u59 Z2596 59),Z3852⟩,⟨Z779,(R u107 (R u99 Z1777 99) 107),(R Z2908 u119 119),Z3958⟩⟩,⟨⟨⟨Z172,Z4105,Z172,Z172⟩,(R u82 Z1011 82),Z2042,Z3399⟩,⟨Z346,(R u32 Z1202 32),Z2345,Z3682⟩,⟨Z631,(R (R Z1469 u31 31) u61 61),Z2681,Z3895⟩,⟨Z804,(R u99 (R u98 Z1828 98) 99),Z2972,Z3978⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4131,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1064,Z2063,Z3489⟩,⟨Z395,(R u91 Z1262 91),Z2375,Z3759⟩,⟨Z660,Z1510,(R u125 Z2735 125),Z3916⟩,⟨(R u18 (R u1 Z838 1) 18),Z1893,Z3071,Z4005⟩⟩,⟨⟨⟨Z281,Z4147,Z281,Z281⟩,(R u82 Z1108 82),(R u105 (R u98 Z2152 98) 105),Z3542⟩,⟨(R u65 Z437 65),(R u82 Z1316 82),(R (R Z2487 u108 108) u128 128),Z3809⟩,⟨Z721,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2795,Z3936⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),(R u127 (R u125 Z3153 125) 127),Z4025⟩⟩⟩,⟨⟨⟨⟨Z88,Z4064,Z88,Z88⟩,(R u18 Z974 18),Z2017,Z3319⟩,⟨⟨Z331,Z4167,Z331,Z331⟩,(R (R Z1179 u95 95) u119 119),Z2329,Z3619⟩,⟨Z585,(R Z1418 u27 27),Z2624,Z3857⟩,⟨(R u32 Z783 32),(R u107 (R u99 Z1789 99) 107),Z2912,Z3962⟩⟩,⟨⟨⟨Z185,Z4109,Z185,Z185⟩,Z1027,Z2046,Z3427⟩,⟨Z352,Z1214,Z2358,Z3690⟩,⟨Z643,(R u125 Z1480 125),Z2696,Z3900⟩,⟨Z810,(R u98 Z1841 98),Z2992,Z3985⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4135,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1074,(R u105 Z2100 105),Z3496⟩,⟨Z401,(R u91 Z1274 91),Z2380,Z3764⟩,⟨Z669,(R u32 Z1516 32),Z2755,Z3920⟩,⟨(R u82 (R u65 Z864 65) 82),Z1905,(R u59 Z3079 59),Z4009⟩⟩,⟨⟨⟨Z288,Z4151,Z288,Z288⟩,(R u82 Z1115 82),Z2235,Z3559⟩,⟨(R u105 (R u65 Z450 65) 105),(R u82 Z1325 82),(R Z2538 u97 97),Z3823⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1714 34),Z2802,Z3940⟩,⟨(R u82 Z914 82),(R u98 Z1948 98),(R u127 (R u125 Z3163 125) 127),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4088,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z985 18),Z2025,Z3328⟩,⟨Z335,(R u32 Z1184 32),Z2333,Z3635⟩,⟨(R (R Z616 u75 75) u108 108),(R u91 Z1429 91),Z2652,Z3868⟩,⟨Z788,(R u99 (R Z1795 u97 97) 99),(R (R Z2937 u41 41) u61 61),Z3969⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4113,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1043,Z2053,Z3458⟩,⟨Z377,Z1227,Z2363,Z3733⟩,⟨Z648,(R u125 Z1493 125),Z2710,Z3908⟩,⟨Z818,Z1868,Z3004,Z3994⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4139,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1083 18),(R u105 (R Z2115 u97 97) 105),Z3506⟩,⟨Z405,(R u18 Z1290 18),(R (R Z2459 u47 47) u64 64),Z3793⟩,⟨Z694,Z1545,Z2776,Z3926⟩,⟨(R u18 Z890 18),(R u34 Z1912 34),Z3112,Z4013⟩⟩,⟨⟨⟨Z307,Z4155,Z307,Z307⟩,Z1126,Z2242,Z3589⟩,⟨Z486,(R u91 Z1369 91),(R u34 (R u18 Z2557 18) 34),Z3830⟩,⟨(R (R Z771 u75 75) u95 95),(R u34 (R Z1729 u2 2) 34),(R (R Z2880 u55 55) u64 64),Z3947⟩,⟨(R Z938 u27 27),Z1958,(R u125 Z3175 125),Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4057,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u91 Z961 91),(R u99 Z1985 99),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z315,Z4160,Z315,Z315⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2300 u47 47) u61 61),Z3604⟩,⟨(R Z510 u66 66),(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3848⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),(R u98 Z1740 98),Z2904,Z3955⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4099,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,(R u82 Z1007 82),Z2039,Z3380⟩,⟨Z343,(R u32 Z1197 32),Z2342,Z3663⟩,⟨Z622,Z1447,Z2678,Z3878⟩,⟨(R u32 Z794 32),(R u34 Z1814 34),(R u105 Z2958 105),Z3975⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4128,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1053,Z2058,Z3465⟩,⟨Z387,Z1235,Z2370,Z3745⟩,⟨Z657,(R u32 Z1503 32),(R (R Z2726 u55 55) u61 61),Z3913⟩,⟨(R Z829 u96 96),Z1880,(R u63 (R u59 Z3023 59) 63),Z4002⟩⟩,⟨⟨⟨Z275,Z4144,Z275,Z275⟩,(R u18 Z1094 18),(R u34 Z2137 34),Z3536⟩,⟨(R u1 Z420 1),(R u18 Z1302 18),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3803⟩,⟨Z718,(R u32 Z1623 32),Z2783,Z3933⟩,⟨(R u82 Z902 82),(R u34 Z1924 34),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4061,(R u65 Z29 65),(R u65 Z29 65)⟩,Z970,Z2013,(R Z3229 u128 128)⟩,⟨⟨Z328,Z4164,Z328,Z328⟩,Z1161,(R u105 Z2309 105),Z3616⟩,⟨Z565,(R u32 Z1411 32),(R u59 Z2603 59),Z3854⟩,⟨(R u32 Z780 32),(R u99 Z1778 99),(R (R Z2909 u119 119) u128 128),Z3959⟩⟩,⟨⟨⟨Z174,Z4106,Z174,Z174⟩,(R u82 Z1012 82),Z2043,Z3405⟩,⟨Z347,Z1205,Z2354,Z3684⟩,⟨Z632,(R (R Z1470 u31 31) u61 61),Z2682,Z3896⟩,⟨Z805,(R u99 (R u98 Z1829 98) 99),Z2978,Z3979⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4132,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1065,(R u107 (R u105 Z2091 105) 107),Z3491⟩,⟨Z398,(R u91 Z1264 91),Z2376,Z3761⟩,⟨Z666,(R u32 Z1513 32),(R u125 Z2744 125),Z3917⟩,⟨(R u18 (R u1 Z840 1) 18),Z1894,(R u59 Z3073 59),Z4006⟩⟩,⟨⟨⟨Z282,Z4148,Z282,Z282⟩,(R u82 Z1109 82),(R u98 Z2160 98),Z3543⟩,⟨(R u65 Z440 65),(R u82 Z1319 82),Z2488,Z3813⟩,⟨Z722,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2799,Z3937⟩,⟨(R u82 Z909 82),(R u98 Z1942 98),(R u127 (R u125 Z3154 125) 127),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4079,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z981 18),Z2019,Z3323⟩,⟨Z332,(R (R Z1180 u95 95) u119 119),Z2330,Z3620⟩,⟨(R (R Z613 u75 75) u108 108),(R u91 Z1423 91),(R u99 Z2630 99),Z3860⟩,⟨(R u32 Z785 32),(R u107 (R u99 Z1790 99) 107),(R u59 Z2914 59),Z3963⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4110,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1037,Z2047,Z3446⟩,⟨Z353,Z1215,Z2359,Z3725⟩,⟨Z645,(R u125 Z1482 125),Z2697,Z3902⟩,⟨Z812,Z1852,Z2994,Z3986⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4136,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1076,(R u107 (R u105 Z2102 105) 107),Z3498⟩,⟨Z402,(R u91 Z1277 91),Z2446,Z3765⟩,⟨Z670,Z1525,Z2756,Z3921⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1906 34),(R u59 Z3080 59),Z4010⟩⟩,⟨⟨⟨Z289,Z4152,Z289,Z289⟩,(R u82 Z1119 82),Z2236,Z3560⟩,⟨(R u105 (R u65 Z452 65) 105),(R u82 Z1328 82),(R Z2539 u97 97),Z3826⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1715 34),Z2804,Z3942⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1949 98),(R u127 (R u125 Z3164 125) 127),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4091,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z997 82),Z2028,Z3335⟩,⟨Z336,(R u32 Z1187 32),Z2335,Z3637⟩,⟨Z618,(R u91 Z1430 91),Z2653,Z3873⟩,⟨(R u32 Z789 32),Z1799,(R u125 (R u105 Z2944 105) 125),Z3971⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4124,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1044,Z2054,Z3460⟩,⟨Z378,(R Z1229 u96 96),Z2364,Z3735⟩,⟨Z650,(R Z1494 u95 95),Z2719,Z3909⟩,⟨Z821,Z1872,Z3007,Z3997⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4140,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1087 18),Z2117,Z3517⟩,⟨Z406,(R u18 Z1293 18),(R (R Z2460 u47 47) u64 64),Z3794⟩,⟨Z695,Z1546,Z2778,Z3928⟩,⟨(R u18 Z891 18),(R u34 Z1916 34),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4014⟩⟩,⟨⟨⟨Z308,Z4156,Z308,Z308⟩,Z1129,(R Z2247 u43 43),Z3591⟩,⟨Z491,(R (R (R u91 Z1389 91) u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3831⟩,⟨(R (R Z772 u75 75) u111 111),(R u98 Z1735 98),(R (R Z2881 u55 55) u64 64),Z3949⟩,⟨(R Z941 u27 27),(R (R (R Z1979 u35 35) u47 47) u55 55),Z3177,Z4051⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
