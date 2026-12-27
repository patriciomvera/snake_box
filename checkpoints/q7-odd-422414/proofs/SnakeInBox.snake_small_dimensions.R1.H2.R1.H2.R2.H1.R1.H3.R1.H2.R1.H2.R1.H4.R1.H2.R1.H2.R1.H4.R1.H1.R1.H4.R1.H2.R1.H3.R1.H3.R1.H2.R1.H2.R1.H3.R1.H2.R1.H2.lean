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
private def s2522499 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10603749406) (lf 155655) (lf 155655)) (lf 56628003282983) (lf 1053962173263995018) (lf 64329148424243)) (node (node (lf 43432789811215) (lf 14630469699) (lf 43432789811215) (lf 43432789811215)) (lf 11879686285) (lf 63228026200147) (lf 3227907)) (node (lf 99516339658901) (lf 16443154611) (lf 68725987057693) (lf 3473729)) (node (lf 1302559) (lf 175925618933792) (lf 62129453998121) (lf 3424633))) (node (node (node (lf 4764917767) (lf 1335363) (lf 4764917767) (lf 4764917767)) (lf 3825606697) (lf 8707854109071898132620) (lf 68727597867093)) (node (node (lf 96217938911371) (lf 133054732320846) (lf 96217938911371) (lf 96217938911371)) (lf 96768768688294) (lf 1745107) (lf 3375385)) (node (lf 12416393353) (lf 3825541145) (lf 139103053652125) (lf 3457359)) (node (lf 2214846489) (lf 1876181) (lf 58830516477995) (lf 102264245534736))) (node (node (node (lf 1812062219) (lf 16241279011) (lf 1812062219) (lf 1812062219)) (lf 58827026571307) (lf 62127843434573) (lf 2039929)) (node (node (lf 114909770817679) (lf 131956428636256) (lf 114909770817679) (lf 114909770817679)) (lf 132503030849709) (lf 2039961) (lf 3260709)) (node (lf 85231410240267290920763402) (lf 12685107379) (lf 133606435250403) (lf 3473761)) (node (lf 123705863954589) (lf 1646665) (lf 68726792478765) (lf 95667712540696))) (node (node (node (lf 86321394720907) (lf 133052584837166) (lf 86321394720907) (lf 86321394720907)) (lf 8633913991695816810658) (lf 132505178595529) (lf 1925339)) (node (node (lf 5570224147) (lf 128658296356966) (lf 5570224147) (lf 5570224147)) (lf 16308936883) (lf 121510733439131) (lf 3211569)) (node (lf 8043618172539944263826) (lf 8389107741) (lf 7047274535) (lf 3506539)) (node (lf 1368227) (lf 15638012041) (lf 1657386792527921232) (lf 102265050841116)))) (node (node (node (node (lf 1204359) (lf 10604027934) (lf 1204359) (lf 1204359)) (lf 11745435815) (lf 6241787981) (lf 63228563054643)) (node (node (lf 25840603750407) (lf 15704342595) (lf 25840603750407) (lf 25840603750407)) (lf 15906218125) (lf 14698586323) (lf 3350935)) (node (lf 17044108140563) (lf 12685058197) (lf 123709890977949) (lf 3178821)) (node (lf 88521357615247) (lf 811075) (lf 132506789404873) (lf 3375485))) (node (node (node (lf 13355835527) (lf 14631067738) (lf 13355835527) (lf 13355835527)) (lf 11879653543) (lf 1504246261309030414) (lf 136905641320661)) (node (node (lf 113810124955783) (lf 14630559834) (lf 113810124955783) (lf 113810124955783)) (lf 1450033) (lf 1745045) (lf 3277083)) (node (lf 17044376608779) (lf 12416622745) (lf 1843297) (lf 3277139)) (node (lf 6509830175) (lf 43435608825863) (lf 1630361895557480490) (lf 123154966773776))) (node (node (node (lf 9597722763) (lf 16912449571) (lf 9597722763) (lf 9597722763)) (lf 58827026554891) (lf 44535523123217) (lf 1693419988130267192)) (node (node (lf 6493974569610265067656) (lf 15435874405) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833297) (lf 16711950537) (lf 3211559)) (node (lf 102815008792731) (lf 12550758555) (lf 1876069) (lf 3162467)) (node (lf 88521223381137) (lf 7047094345) (lf 139104396091627) (lf 119856968712216))) (node (node (node (lf 112710479093899) (lf 113262180548666) (lf 112710479093899) (lf 112710479093899)) (lf 3288703019) (lf 132505178595473) (lf 2072701)) (node (node (lf 10403094675) (lf 138553901154406) (lf 10403094675) (lf 10403094675)) (lf 8929061900174174208146) (lf 1810525) (lf 3326259)) (node (lf 1286173) (lf 139100906021037) (lf 13208337187768711561254) (lf 3285391)) (node (lf 434211) (lf 58829174300683) (lf 132507057856689) (lf 123155772080156)))) (node (node (node (node (lf 1335443) (lf 131951999451166) (lf 1335443) (lf 1335443)) (lf 15503581351) (lf 15906480331) (lf 16309313747)) (node (node (lf 96216999387275) (lf 16912449603) (lf 96216999387275) (lf 96216999387275)) (lf 1360113478899417126) (lf 133604958691475) (lf 3383707)) (node (lf 31337759301641) (lf 12349489318) (lf 121510733389981) (lf 3342661)) (node (lf 10738720910) (lf 630857) (lf 136905372803273) (lf 3506557))) (node (node (node (lf 40133852209159) (lf 1335397) (lf 40133852209159) (lf 40133852209159)) (lf 12416589993) (lf 113813078204559) (lf 9298276040563618513108)) (node (node (lf 7600770206283894702214) (lf 131956025983066) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 3288719377) (lf 1843413) (lf 3408159)) (node (lf 50031738724379) (lf 16711622809) (lf 193520556703776) (lf 3391835)) (node (lf 2214830097) (lf 13893181639) (lf 130307900137643) (lf 128652524994576))) (node (node (node (lf 10403045515) (lf 113261375242286) (lf 10403045515) (lf 10403045515)) (lf 90068884532266470469812234) (lf 62128917192781) (lf 136905574121656)) (node (node (lf 7674638256168252850312) (lf 16107044965) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1080961229026328720) (lf 1117015867118911640) (lf 3195179)) (node (lf 102814874558603) (lf 4094124077) (lf 958565) (lf 3359079)) (node (lf 725166411895472272) (lf 1646791) (lf 139104396091565) (lf 128653061865496))) (node (node (node (lf 112711552868493) (lf 15369453626) (lf 112711552868493) (lf 112711552868493)) (lf 4094042157) (lf 132506252353737) (lf 1711436585662906428)) (node (node (lf 14161240211) (lf 138554169589866) (lf 14161240211) (lf 14161240211)) (lf 3557187605) (lf 53332555816989) (lf 3473723)) (node (lf 121506840682651) (lf 1135011022429913244) (lf 127558852821190) (lf 3482023)) (node (lf 1417385) (lf 120410416455883) (lf 1085497268139327664) (lf 131951865233436)))) (node (node (node (node (lf 1543626759) (lf 11677319203) (lf 1543626759) (lf 1543626759)) (lf 1384489) (lf 14027432077) (lf 1099011914909499570)) (node (node (lf 113809185431687) (lf 15369617486) (lf 113809185431687) (lf 113809185431687)) (lf 97318524510375) (lf 1089990970819895442) (lf 3457297)) (node (lf 10805780629) (lf 1458342) (lf 139103322218701) (lf 3162443)) (node (lf 18144022470673) (lf 1745097) (lf 9150666052578913616040) (lf 85771570872336))) (node (node (node (lf 900812294652502150) (lf 15704342563) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637881001) (lf 114363102445710) (lf 991347)) (node (node (lf 82209907429036952849072140) (lf 15033213024) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7583703081) (lf 2040033) (lf 3522847)) (node (lf 50029859659787) (lf 1414163272303001642) (lf 15101206689) (lf 3318163)) (node (lf 6509830169) (lf 13893165191) (lf 1941613) (lf 138548129792016))) (node (node (node (lf 13624369291) (lf 15369355310) (lf 13624369291) (lf 13624369291)) (lf 102815948431499) (lf 123709085573325) (lf 2072763)) (node (node (lf 3422724115) (lf 16643981413) (lf 3422724115) (lf 3422724115)) (lf 63225878437907) (lf 1558296054712647706) (lf 3440943)) (node (lf 102815008776331) (lf 68723570860077) (lf 2007269) (lf 3342697)) (node (lf 319523) (lf 15638077641) (lf 8855504637150434525356) (lf 138548666662936))) (node (node (node (lf 43431850270731) (lf 133053390143546) (lf 43431850270731) (lf 43431850270731)) (lf 12684992683) (lf 8855446076609906966728) (lf 1139544861982818492)) (node (node (lf 46730922074131) (lf 136355683172466) (lf 46730922074131) (lf 46730922074131)) (lf 4094074901) (lf 68725987057749) (lf 3350935)) (node (lf 8117414157133615939732) (lf 3825606689) (lf 127008761233574) (lf 3211639)) (node (lf 1876141) (lf 120410416439435) (lf 1990771) (lf 10603487262))))) (node (node (node (node (node (lf 548871) (lf 113260301500446) (lf 548871) (lf 548871)) (lf 56628003266567) (lf 1053962173398212746) (lf 7718330451)) (node (node (lf 43433863553039) (lf 15033172035) (lf 43433863553039) (lf 43433863553039)) (lf 15906250925) (lf 50033483997203) (lf 3260675)) (node (lf 117108525703317) (lf 12685090997) (lf 123709890978005) (lf 3506497)) (node (lf 1288047087694594070) (lf 581699) (lf 108807456308923179341512744) (lf 3449251))) (node (node (node (lf 11208302727) (lf 13825064995) (lf 11208302727) (lf 11208302727)) (lf 7046832169) (lf 1695823) (lf 68727597867061)) (node (node (lf 113810124955787) (lf 136353267253326) (lf 113810124955787) (lf 113810124955787)) (lf 96768768688270) (lf 14832804051) (lf 3424537)) (node (lf 828750302635262088) (lf 8120639529) (lf 9298167940976811344076) (lf 3490127)) (node (lf 53328528793625) (lf 125358554317000) (lf 1630362445917470794) (lf 9664225296))) (node (node (node (lf 2885804043) (lf 16241680498) (lf 2885804043) (lf 2885804043)) (lf 58827831877675) (lf 44535523155985) (lf 8121131113)) (node (node (lf 114910844559501) (lf 133055940280416) (lf 114910844559501) (lf 114910844559501)) (lf 97318524493969) (lf 16711950549) (lf 3309861)) (node (lf 85232590957988797898440714) (lf 12685107371) (lf 1053968771944571042) (lf 3490145)) (node (lf 88521357598865) (lf 5436416071) (lf 68727060930605) (lf 102264782405656))) (node (node (node (lf 95117487743115) (lf 136351119769646) (lf 95117487743115) (lf 95117487743115)) (lf 8633859947400709554314) (lf 114912858284177) (lf 1925307)) (node (node (lf 3422773267) (lf 131956831289446) (lf 3422773267) (lf 3422773267)) (lf 12550824083) (lf 14698569931) (lf 3162419)) (node (lf 8043618172539944263818) (lf 95509714816837451367415836) (lf 6913024071) (lf 3539307)) (node (lf 1400995) (lf 1663051) (lf 1657386792527921200) (lf 10469531676)))) (node (node (node (node (lf 1335431) (lf 15369224222) (lf 1335431) (lf 1335431)) (lf 11342766215) (lf 7315628109) (lf 16443662515)) (node (node (lf 43432789794823) (lf 16107044931) (lf 43432789794823) (lf 43432789794823)) (lf 8707709976289488486540) (lf 16309199059) (lf 3482023)) (node (lf 17044108140551) (lf 16443220149) (lf 139103053766869) (lf 3195205)) (node (lf 87971601793166) (lf 598083) (lf 132506789404841) (lf 3391869))) (node (node (node (lf 13356032135) (lf 15033172003) (lf 13356032135) (lf 13356032135)) (lf 12416524455) (lf 1504245711217672206) (lf 136905641320629)) (node (node (lf 113811198697607) (lf 15369715802) (lf 113811198697607) (lf 113811198697607)) (lf 3288719405) (lf 14832803989) (lf 3391773)) (node (lf 32437673631771) (lf 16711622837) (lf 193520556802128) (lf 3293523)) (node (lf 18143888220177) (lf 56630151012359) (lf 15906726115) (lf 9664503824))) (node (node (node (lf 10403029131) (lf 16912769148) (lf 10403029131) (lf 10403029131)) (lf 58827831861259) (lf 62128917192783) (lf 16712114409)) (node (node (lf 7674566190327676371080) (lf 15436914790) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030800529) (lf 15101141145) (lf 3309863)) (node (lf 120407194837147) (lf 846779546229620890) (lf 827491) (lf 3195235)) (node (lf 123705863938201) (lf 7047028745) (lf 132507057873101) (lf 123155503644696))) (node (node (node (lf 112711552835723) (lf 119859250413626) (lf 112711552835723) (lf 112711552835723)) (lf 4094009387) (lf 132506252353741) (lf 68726792364093)) (node (node (lf 12013707411) (lf 131957099724906) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 53332555817045) (lf 3211577)) (node (lf 51131384569883) (lf 139100905971869) (lf 128108608643239) (lf 3375473)) (node (lf 434217) (lf 99739700883462732043010058) (lf 132506789224625) (lf 15369207836)))) (node (node (node (node (lf 89070240874630) (lf 133051511095326) (lf 89070240874630) (lf 89070240874630)) (lf 127005338427527) (lf 13758980237) (lf 16309313715)) (node (node (lf 113809185431691) (lf 119860592590926) (lf 113809185431691) (lf 113809185431691)) (lf 1360113478899417102) (lf 16309248211) (lf 3178761)) (node (lf 10330320810210796666888) (lf 1507506) (lf 139103053766813) (lf 3211591)) (node (lf 10671571086) (lf 696393) (lf 136905372803241) (lf 3539325))) (node (node (node (lf 9740205152083120300038) (lf 1876131) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11879653513) (lf 114363102478534) (lf 9150688575524852891828)) (node (node (lf 7600842263877932630150) (lf 133055537627226) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 7583703087) (lf 2040021) (lf 3440927)) (node (lf 32437673615379) (lf 1116994424494424216) (lf 1585320401323032608) (lf 3473755)) (node (lf 6509830173) (lf 127007486189767) (lf 15772442827) (lf 131951059927056))) (node (node (node (lf 11476787339) (lf 119858445107246) (lf 11476787339) (lf 11476787339)) (lf 102816082665643) (lf 62128917192777) (lf 2072819)) (node (node (lf 7674638256168252833928) (lf 16108003440) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1080961229026295952) (lf 1794139) (lf 3244331)) (node (lf 120407060603019) (lf 4094124061) (lf 1876195) (lf 3178857)) (node (lf 1008894837821505688) (lf 15638012103) (lf 132507057627309) (lf 131951596797976))) (node (node (node (lf 112711552966797) (lf 126456320278586) (lf 112711552966797) (lf 112711552966797)) (lf 4094009357) (lf 123709085524113) (lf 1711436585126035516)) (node (node (lf 14161436819) (lf 133057014022256) (lf 14161436819) (lf 14161436819)) (lf 7852171315) (lf 68725718605909) (lf 3506491)) (node (lf 103914654638221) (lf 1135011022429847708) (lf 127558852821158) (lf 3506545)) (node (lf 1482921) (lf 129206509478091) (lf 132506990543024) (lf 133051376877596)))) (node (node (node (node (lf 2617368583) (lf 11678277678) (lf 2617368583) (lf 2617368583)) (lf 3288670247) (lf 15906611405) (lf 2007157)) (node (node (lf 96217938927759) (lf 126457662455886) (lf 96217938927759) (lf 96217938927759)) (lf 97318524510351) (lf 1744981) (lf 3522833)) (node (lf 10268876937) (lf 1515577) (lf 123709890863261) (lf 3342667)) (node (lf 2214846493) (lf 1876169) (lf 1925227) (lf 86871082516496))) (node (node (node (lf 900812294652559497) (lf 15704809578) (lf 900812294652559497) (lf 900812294652559497)) (lf 15637749897) (lf 113813011087502) (lf 991335)) (node (node (lf 82209907429036952849072136) (lf 15369764960) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7583703057) (lf 1843353) (lf 3178789)) (node (lf 50031738740763) (lf 1414163272303001626) (lf 123709823778976) (lf 3375457)) (node (lf 6509830161) (lf 127007486173319) (lf 68727060930667) (lf 85772107743256))) (node (node (node (lf 13624500363) (lf 126455514972206) (lf 13624500363) (lf 13624500363)) (lf 102816082649227) (lf 132505178595533) (lf 1990891)) (node (node (lf 5570207763) (lf 16644874360) (lf 5570207763) (lf 5570207763)) (lf 11289920812058490978322) (lf 1558296054712582170) (lf 3457327)) (node (lf 120407194820747) (lf 68723570860061) (lf 1892455) (lf 3359083)) (node (lf 352291) (lf 14027399305) (lf 9298226494919463764140) (lf 86871887822876))) (node (node (node (lf 17043571204103) (lf 136351925076026) (lf 17043571204103) (lf 17043571204103)) (lf 11611234445) (lf 8265082710607389065360) (lf 3162371)) (node (node (lf 46732801155093) (lf 138554706460786) (lf 46732801155093) (lf 46732801155093)) (lf 12416622771) (lf 53332555767837) (lf 3375425)) (node (lf 8117414157133615939724) (lf 175925887434800) (lf 1908841) (lf 3252619)) (node (lf 1876149) (lf 129206509461643) (lf 7852679267) (lf 10940039198))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 119857371365406) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10846892702916925472774) (lf 1679437) (lf 7718330419)) (node (node (lf 25840603750411) (lf 1876035) (lf 25840603750411) (lf 25840603750411)) (lf 12684992653) (lf 63228026183699) (lf 3293443)) (node (lf 954848893111279762) (lf 12416622741) (lf 123709890977997) (lf 3522881)) (node (lf 1288047087694594062) (lf 614467) (lf 108807751456828358694338600) (lf 3187075))) (node (node (node (lf 13355786375) (lf 13825761358) (lf 13355786375) (lf 13355786375)) (lf 3825541129) (lf 1504246261309063238) (lf 112434528969722038816768052)) (node (node (lf 113811198697611) (lf 138552290541646) (lf 113811198697611) (lf 113811198697611)) (lf 96768768655502) (lf 1810645) (lf 3522841)) (node (lf 1269787) (lf 8120639513) (lf 9298167940976811344028) (lf 3539279)) (node (lf 2214846481) (lf 1630279) (lf 1630362445917470762) (lf 113259361976336))) (node (node (node (lf 2885902347) (lf 16643981347) (lf 2885902347) (lf 2885902347)) (lf 32438747488267) (lf 53331750412361) (lf 8121131065)) (node (node (lf 114910844559497) (lf 136354475212896) (lf 114910844559497) (lf 114910844559497)) (lf 132503030849705) (lf 15101239449) (lf 3326245)) (node (lf 87421711769747) (lf 12550824107) (lf 1089997568963535010) (lf 3514795)) (node (lf 123705863954585) (lf 7047028807) (lf 110016824868412175078228012) (lf 10201096216))) (node (node (node (lf 112709673787531) (lf 138550143057966) (lf 112709673787531) (lf 112709673787531)) (lf 8633913990596238000266) (lf 132506252353743) (lf 1794235)) (node (node (lf 5570256915) (lf 133056342933606) (lf 5570256915) (lf 5570256915)) (lf 16308986035) (lf 14698569883) (lf 3277107)) (node (lf 8043618171440365453450) (lf 103916399665309) (lf 6913024039) (lf 3244397)) (node (lf 1466531) (lf 58829979639883) (lf 1657386792527724592) (lf 113260167282716)))) (node (node (node (node (lf 1204363) (lf 126454441230366) (lf 1204363) (lf 1204363)) (lf 15503532199) (lf 14027432139) (lf 134706483716275)) (node (node (lf 43433863667727) (lf 16241279043) (lf 43433863667727) (lf 43433863667727)) (lf 1433647) (lf 14295916691) (lf 3514795)) (node (lf 1252013892092182534) (lf 9002857885867424759956) (lf 121510733455517) (lf 3227973)) (node (lf 10738720922) (lf 630851) (lf 136904835915977) (lf 3416479))) (node (node (node (lf 891803995215036551) (lf 15033720928) (lf 891803995215036551) (lf 891803995215036551)) (lf 11342766217) (lf 114912858300615) (lf 139104933028053)) (node (node (lf 113811198828687) (lf 126458467762266) (lf 113811198828687) (lf 113811198828687)) (lf 3288719401) (lf 1728711) (lf 3522845)) (node (lf 50029859676187) (lf 12416524441) (lf 193520556802080) (lf 3342675)) (node (lf 2214830105) (lf 12027628456416746422278) (lf 130307900334251) (lf 15369109520))) (node (node (node (lf 11476770955) (lf 102266258800686) (lf 11476770955) (lf 11476770955)) (lf 90067113590792198824411146) (lf 53331750412305) (lf 16712114361)) (node (node (lf 7674638247921714299016) (lf 15704342629) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 797232803100295312) (lf 16711950489) (lf 3326247)) (node (lf 102814874558611) (lf 1548349) (lf 860261) (lf 3309923)) (node (lf 123705863938193) (lf 12101532530700077023240) (lf 132507057873069) (lf 15369175064))) (node (node (node (lf 95118293082253) (lf 123157785346106) (lf 95118293082253) (lf 95118293082253)) (lf 3020251149) (lf 123709085556881) (lf 1711436585663037532)) (node (node (lf 14161191059) (lf 133056611369066) (lf 14161191059) (lf 14161191059)) (lf 3825639475) (lf 53332555817037) (lf 3359035)) (node (lf 85837127663781805736280084) (lf 139100905906333) (lf 128108608413863) (lf 3408241)) (node (lf 10773348927599370633250) (lf 99740291179273090748661770) (lf 132506990739664) (lf 126454307012636)))) (node (node (node (node (lf 1105927) (lf 136350046027806) (lf 1105927) (lf 1105927)) (lf 15503515783) (lf 14832771277) (lf 16309182643)) (node (node (lf 87420906365063) (lf 123159127523406) (lf 87420906365063) (lf 87420906365063)) (lf 1360113478899384334) (lf 14698569875) (lf 3211529)) (node (lf 10330428900450345598996) (lf 12349489318) (lf 139103322218709) (lf 3342663)) (node (lf 1318945) (lf 11953940565911115726914) (lf 8855486620552901755048) (lf 3383707))) (node (node (node (lf 84122371432583) (lf 15435874339) (lf 84122371432583) (lf 84122371432583)) (lf 15637815465) (lf 936862535504150670) (lf 9298262528114529304756)) (node (node (lf 7600842271574514024582) (lf 136354072559706) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 62125695688721) (lf 1745049) (lf 3473695)) (node (lf 50029859659795) (lf 1531963) (lf 15101305041) (lf 3490139)) (node (lf 2214797329) (lf 15503794375) (lf 15772442795) (lf 133050571571216))) (node (node (node (lf 13624270987) (lf 123156980039726) (lf 13624270987) (lf 13624270987)) (lf 96218878664843) (lf 62127843385361) (lf 2072811)) (node (node (lf 1204243) (lf 16241279077) (lf 1204243) (lf 1204243)) (lf 1080961228892078224) (lf 50033349713947) (lf 3359023)) (node (lf 102815008776339) (lf 8389107771) (lf 1908965) (lf 3211625)) (node (lf 1008894837821472912) (lf 13490512009) (lf 139104127393965) (lf 133051108442136))) (node (node (node (lf 918828891648401546) (lf 128655343566906) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315365933) (lf 132505178546321) (lf 16980549853)) (node (node (lf 945853788618653843) (lf 136355548954736) (lf 945853788618653843) (lf 945853788618653843)) (lf 4094107701) (lf 68725718605901) (lf 3522875)) (node (lf 6936696433977169445004) (lf 4094107697) (lf 1044962122311188646) (lf 3539313)) (node (lf 1876137) (lf 113813212455051) (lf 132506722107568) (lf 136349911810076)))) (node (node (node (node (lf 4764852231) (lf 12482723875) (lf 4764852231) (lf 4764852231)) (lf 3825541159) (lf 14832738445) (lf 68727329415253)) (node (node (lf 113810124972175) (lf 128656685744206) (lf 113810124972175) (lf 113810124972175)) (lf 97318524477583) (lf 6241820755) (lf 3277079)) (node (lf 12416393365) (lf 3825639449) (lf 139103322218653) (lf 3359055)) (node (lf 53328528793629) (lf 1745101) (lf 59930565173291) (lf 10939924496))) (node (node (node (lf 1138699) (lf 16107044899) (lf 1138699) (lf 1138699)) (lf 1400875) (lf 1712209) (lf 942183)) (node (node (lf 82209907429036952849055752) (lf 126458870415456) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 91882494582086001678942224) (lf 2040009) (lf 3195173)) (node (lf 50031738707987) (lf 1414163272302936090) (lf 1859683) (lf 3408225)) (node (lf 88521357631641) (lf 15503777927) (lf 62129722712141) (lf 86871619387416))) (node (node (node (lf 7453250302387237781643) (lf 128654538260526) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 129205167055019) (lf 114912858316945) (lf 1990875)) (node (node (lf 1812127763) (lf 16912449637) (lf 1812127763) (lf 1812127763)) (lf 12550840499) (lf 1558295504352788506) (lf 3506479)) (node (lf 120409073901723) (lf 8389107765) (lf 7047274595) (lf 3391851)) (node (lf 417827) (lf 1908937) (lf 9298240007367613317292) (lf 10940022812))) (node (node (node (lf 43431850270727) (lf 138550948364346) (lf 43431850270727) (lf 43431850270727)) (lf 15906218155) (lf 8855446076609772716176) (lf 3187075)) (node (node (lf 86321931657363) (lf 138555109113976) (lf 86321931657363) (lf 86321931657363)) (lf 12685058227) (lf 68725987057741) (lf 3408193)) (node (lf 8117414155484147122316) (lf 175925887434784) (lf 62129454243913) (lf 3309943)) (node (lf 1026919682631073954) (lf 981897982156300426) (lf 7852679251) (lf 95668115193886))))) (node (node (node (node (node (lf 1138823) (lf 123155906297886) (lf 1138823) (lf 1138823)) (lf 10847144904496058220550) (lf 6241755211) (lf 7718199347)) (node (node (lf 43432789794827) (lf 15435874371) (lf 43432789794827) (lf 43432789794827)) (lf 15906349229) (lf 12470512450370236071954) (lf 3326211)) (node (lf 954862087250813074) (lf 16443187381) (lf 139103322218715) (lf 3547567)) (node (lf 1288047087694561294) (lf 680003) (lf 136905372803303) (lf 3219847))) (node (node (node (lf 11208351879) (lf 14630469667) (lf 11208351879) (lf 11208351879)) (lf 7046897705) (lf 1504246261309063182) (lf 139104933028083)) (node (node (lf 96217938911367) (lf 123159932829786) (lf 96217938911367) (lf 96217938911367)) (lf 96218677297294) (lf 2007253) (lf 3244315)) (node (lf 17044376608787) (lf 11511308765289616048152) (lf 9298167940976811278492) (lf 3162451)) (node (lf 53328528793617) (lf 56630151028807) (lf 1630362445917274154) (lf 119856431841296))) (node (node (node (lf 5033385995) (lf 16644333688) (lf 5033385995) (lf 5033385995)) (lf 58827831894059) (lf 62127843434569) (lf 8121032761)) (node (node (lf 114910844690577) (lf 138553498501216) (lf 114910844690577) (lf 114910844690577)) (lf 132503030849681) (lf 16711852185) (lf 3162407)) (node (lf 87421711769739) (lf 12550824091) (lf 1089999767986790562) (lf 3539297)) (node (lf 123705863954577) (lf 4899528713) (lf 110016824881924623227781164) (lf 113259898847256))) (node (node (node (lf 95118293049483) (lf 12482797626) (lf 95118293049483) (lf 95118293049483)) (lf 1417261) (lf 123709085573265) (lf 1135040162709586106)) (node (node (lf 5570453523) (lf 136354877866086) (lf 5570453523) (lf 5570453523)) (lf 16308920467) (lf 990912328639266970) (lf 3309875)) (node (lf 8043618172539877081226) (lf 103916399599773) (lf 6912794663) (lf 3342701)) (node (lf 1859747) (lf 50033081278475) (lf 1657386792259289136) (lf 119857237147676)))) (node (node (node (node (lf 1335435) (lf 128653464518686) (lf 1335435) (lf 1335435)) (lf 11745419399) (lf 14832738507) (lf 134706483585203)) (node (node (lf 87420906365067) (lf 16643981379) (lf 87420906365067) (lf 87420906365067)) (lf 26941189349391) (lf 120410819158163) (lf 3547567)) (node (lf 1253401) (lf 12416606375) (lf 139103053766861) (lf 3293509)) (node (lf 87971601793166) (lf 696387) (lf 136904835915945) (lf 3473789))) (node (node (node (lf 13745036271623) (lf 1876003) (lf 13745036271623) (lf 13745036271623)) (lf 15637749927) (lf 114912858267791) (lf 139104933028021)) (node (node (lf 6420178585566483398790) (lf 128657491050586) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 62125695688745) (lf 1720518) (lf 3359007)) (node (lf 50029725442067) (lf 16711622825) (lf 1585320401323032608) (lf 3359067)) (node (lf 53328528777241) (lf 12027736542807803314182) (lf 15906726059) (lf 126453501706256))) (node (node (node (lf 13624254603) (lf 11677491246) (lf 13624254603) (lf 13624254603)) (lf 90068884478223274941366282) (lf 62127843434513) (lf 16712016057)) (node (node (lf 7674638256168252850316) (lf 15705350250) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1080961229026328744) (lf 16711753881) (lf 3162411)) (node (lf 120407060603027) (lf 4094124085) (lf 893029) (lf 3342691)) (node (lf 123705863905425) (lf 14027399367) (lf 139104396091597) (lf 126454038577176))) (node (node (node (lf 112710479126669) (lf 12483076154) (lf 112710479126669) (lf 112710479126669)) (lf 7315234859) (lf 132505178579089) (lf 1711436585663037500)) (node (node (lf 12013756563) (lf 136355146301546) (lf 12013756563) (lf 12013756563)) (lf 4094074931) (lf 68725987057755) (lf 3391803)) (node (lf 85837127663781805736280076) (lf 1135011022429913260) (lf 127008828350631) (lf 3457393)) (node (lf 1482915) (lf 99740291233316286277107722) (lf 132506990739632) (lf 128653330300956)))) (node (node (node (node (lf 1543577607) (lf 138549069316126) (lf 1543577607) (lf 1543577607)) (lf 8486285992611741450374) (lf 15906513101) (lf 133605898215603)) (node (node (lf 96216999387271) (lf 13825253454) (lf 96216999387271) (lf 96216999387271)) (lf 1360112928808026126) (lf 16309182611) (lf 3293449)) (node (lf 10330428900450345582600) (lf 1507494) (lf 123709890928797) (lf 3424585)) (node (lf 18144022470681) (lf 1679561) (lf 9150634525732254580904) (lf 83572547584016))) (node (node (node (lf 92919001391241) (lf 15436374118) (lf 92919001391241) (lf 92919001391241)) (lf 12416524425) (lf 114363102478478) (lf 9298276040562678857908)) (node (node (lf 1187857) (lf 138553095848026) (lf 1187857) (lf 1187857)) (lf 7583703085) (lf 1843401) (lf 3490079)) (node (lf 32437673615371) (lf 33539064422427) (lf 15101304993) (lf 3539291)) (node (lf 53328528744465) (lf 15503843527) (lf 1062978719843958954) (lf 136349106503696))) (node (node (node (lf 11476885643) (lf 11677769774) (lf 11476885643) (lf 11476885643)) (lf 129204361732267) (lf 62128917192721) (lf 2072795)) (node (node (lf 1812111379) (lf 16242221170) (lf 1812111379) (lf 1812111379)) (lf 1466419) (lf 1558296054712647754) (lf 3408175)) (node (lf 120407194820755) (lf 68723570860085) (lf 1941733) (lf 3309929)) (node (lf 1008894837687255184) (lf 1712329) (lf 9298240007368016167084) (lf 136349643374616))) (node (node (node (lf 1171471) (lf 131953878499386) (lf 1171471) (lf 1171471)) (lf 11879686315) (lf 132506252353681) (lf 16980484317)) (node (node (lf 15944596496403) (lf 138554572243056) (lf 15944596496403) (lf 15944596496403)) (lf 7852204085) (lf 68725718605853) (lf 3277117)) (node (lf 8117288054694580748428) (lf 4094042145) (lf 127558852591782) (lf 3342709)) (node (lf 1482925) (lf 120410282221707) (lf 1085497268139327664) (lf 138548935098396)))) (node (node (node (node (lf 2617434119) (lf 12483584058) (lf 2617434119) (lf 2617434119)) (lf 7046766631) (lf 15906480269) (lf 68727329415221)) (node (node (lf 113811198713999) (lf 131955220676686) (lf 113811198713999) (lf 113811198713999)) (lf 96218744414351) (lf 7852433491) (lf 3293463)) (node (lf 12416458905) (lf 8120639541) (lf 139103053717661) (lf 3408207)) (node (lf 18144022437905) (lf 1876173) (lf 59930564976683) (lf 95667175669776))) (node (node (node (lf 1812045835) (lf 16107462768) (lf 1812045835) (lf 1812045835)) (lf 32438747504683) (lf 53331750412365) (lf 205616728391782)) (node (node (lf 97317584773263) (lf 128657893703776) (lf 97317584773263) (lf 97317584773263)) (lf 97318524526737) (lf 1646745) (lf 3227941)) (node (lf 50031738707979) (lf 1414162721943142426) (lf 106994141352965631956762658) (lf 3440993)) (node (lf 88521357631633) (lf 1035941177416278150) (lf 62129722712109) (lf 10939990040))) (node (node (node (lf 1155085) (lf 131953073193006) (lf 1155085) (lf 1155085)) (lf 129204361715851) (lf 123709085573321) (lf 1990843)) (node (node (lf 3422740499) (lf 16913309820) (lf 3422740499) (lf 3422740499)) (lf 12148170899) (lf 14832853203) (lf 3522863)) (node (lf 120409073868947) (lf 8389107757) (lf 7047274567) (lf 3457387)) (node (lf 811043) (lf 1646729) (lf 1974385) (lf 95667980976156))) (node (node (node (lf 25840603766799) (lf 13825065027) (lf 25840603766799) (lf 25840603766799)) (lf 12685025453) (lf 1728595) (lf 3195139)) (node (lf 99516339626131) (lf 12148170901) (lf 53332555702301) (lf 3440961)) (node (lf 8117414157133615890572) (lf 175925887369248) (lf 62129454243881) (lf 3342711)) (node (lf 1368103) (lf 1053955576194228362) (lf 7852679219) (lf 102265185058846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e7a47fc54f0b89 0x1092480c2bb0566 0x18ec47149038896 0xe8a483c8f5120b) (w 0xf3c21b490987ae 0x1e543a843cf8876 0x1abe3ca86ae8ea3 0x1e5437d490b8df6)) (q (w 0x243e485837e921b 0x1f3a488c13b0305 0x18ec46249138c76 0x117421b4915917a) (w 0x1c1248cc09f122f 0x24761c0891b8d1e 0x1adc1c0868d0e05 0x1e063c18780923f))) (q (q (w 0x1342490c13b10d9 0x15042b8492387ae 0x249e25f83a2924b 0x14c2494c7950da9) (w 0x4ec439492b8352 0x1abc39d492d915a 0x1bb63ca86ec925f 0x24c647184570f5d)) (q (w 0x24ce40884570f35 0x7b438787390d85 0x8ac1894935872a 0x24e631d88bc926f) (w 0xe0449dc90d0da9 0x24fe18d8312927b 0x24224a0c22f0b31 0x250e21c8909881a)))) (q (q (q (w 0x1daa4a2c63b11c1 0x118c1d149478f2a 0x1a3c35c446388ba 0x1c343bd87648d73) (w 0xa9a2e2c3950b8a 0x24a43b5494984ba 0x253615983809297 0x253e45884f10fe1)) (q (w 0x254636d87710d69 0x1f9a4a9c3530fe1 0x21ea4aac37d06a6 0x14c24abc8730c76) (w 0x6124acc457036e 0x25760d4895b8276 0xa4a4a1c9430875 0x1ff43ff895f848e))) (q (q (w 0x6a40d287a892c3 0x2596233843892c7 0x1b8a4b3c1c70321 0x7b416d86bb0f0a) (w 0xf4c2b685968dc7 0x25ae1fa843292d3 0xd541bd496d88b6 0xc1e183863692df)) (q (w 0x18de2fa84170bdd 0x6124b8c0230071 0x1bb437d497392a2 0x25de2e485ec92eb) (w 0x1ad434586db0529 0x12844844979830e 0x25ee10885729213 0x25f61bf890b030d))))) (q (q (q (q (w 0x25fe3c5878d0e79 0x1d0a4c0c18d0ff9 0x261638189838e8a 0x26261bf89878a5e) (w 0xa52390c7710e41 0x1b5637d86910daa 0x1c74214498b86fe 0x1c8a4c6c73b0d22)) (q (w 0x263e36e87238e8a 0x14ba4c8c2950852 0x1e3437e4993925e 0x1d0c29749958f16) (w 0x1c0c1bf49978d1a 0x1cba4ccc7430d1a 0x267639d899b8f2a 0x1bba4cfc68d0de5))) (q (q (w 0x268e35889a18f1a 0x4a4cfc99f0e69 0x266c3c448299052 0x269e4258012934b) (w 0x4a416c82d0025 0xedc219481f903e 0x146428a83a29353 0x249e25a89269357)) (q (w 0x26b642980ad1125 0x215236dc68b0db5 0x5824d7c895015a 0xe8a0b0c163001a) (w 0x20cc009416388b2 0xb5c19d48338746 0x179c34787749363 0x1a3c36f47058e0a)))) (q (q (q (w 0x26ce10883188dbf 0x1e2a4dac50f0745 0x1a3435b478b8f1a 0x1bac3c386bc8d1b) (w 0xcc418946b783da 0x26e63848394936f 0x212e46f884b03f9 0x1a260f686890d89)) (q (w 0x632362c0a1031d 0x24a439d49bb82aa 0x79418c49bd852a 0x97415049bf83c2) (w 0x270e2e785ec9383 0x5644e2c0a10325 0x27260568192938f 0x1cec4e5c7950e39))) (q (q (w 0x273e3c68730939b 0x2746474858711ed 0x1ad24e9c3b70871 0x275e21489d58e42) (w 0x10e42198055015d 0x10cc20783a293b3 0x58402e49db8a76 0x15da4eec40f0a0a)) (q (w 0x84415349df8422 0xd541a987f693c3 0x21cc1a987ec93c7 0x1fcc1a9887893cb) (w 0x27a648f818693cf 0x1ade46c86b7064d 0x4a4f5c81b0025 0x209400949bf937e)))))) (q (q (q (q (q (w 0x27b612d82a2904b 0xb0431b49ef814a 0x14841b6817c93e3 0x85e0f0821693e7) (w 0x17cc2f783d90b2d 0xc0430582e893eb 0x203409587ec8c17 0x156432849f790e6)) (q (w 0xb8c18949f98aaa 0xf5c1ee85f493f7 0xf5c206847c93fb 0x1dba4ffc4390876) (w 0x13dc4534a018d16 0x1772501c7e9118e 0x11f22eec557082e 0x1d6a502c399073a))) (q (q (w 0xeec21c47958f2a 0xd6c123833c940f 0x282e15883809413 0x178a506c6d50701) (w 0x10342004a0f9296 0x284e21c843b1423 0x16942f189470eb5 0x17bc20b85da942b)) (q (w 0x285e0fa82390bea 0xb3250cc1bd0319 0x26541be4a1b8462 0x287e0a2818c943b) (w 0xcea510c5570bb5 0x19ea511c37d12ea 0x7b400286bb0f0a 0x289e1208249144b)))) (q (q (q (w 0xa5a514c2a90be5 0x24ec1bf4a2b848e 0x19ec0024a2d8526 0x1d6c2d3467b8cfa) (w 0x1d6e3c5876c8cfb 0x20b233ec6910cf9 0x9dc132476d82ae 0x28c63c686d6945f)) (q (w 0x25d41be46ef8dde 0x25d64ba833c9467 0x28d643d824710c5 0x1bd251bc4610745) (w 0xd6c3f3468f8d1e 0x79c2a985448deb 0x28e637687888a8b 0x1c7251dc0a90321))) (q (q (w 0x1a2c380471d928e 0x142c4da468b8ede 0x1dbe50782928a17 0x1d7a319c4a70c65) (w 0x1bc637889478ee2 0x26d613c827f0545 0x169a507c2290545 0x1bc419e4a3d848e)) (q (w 0x1e343ae46f18b4e 0x29063478338947f 0x1d724a5c94b0525 0x1e14393475d9462) (w 0x1c62518c7090e4f 0xfac38487198f0a 0xac43d943eb872a 0xa34159870990be))))) (q (q (q (q (w 0x1c2648087089487 0xe8a522c5bb0ce5 0x12bc1d88a478962 0x292e1e883be9493) (w 0x12841d14a4d895e 0x1792527c4b71492 0x24dc10b4a518b76 0x294e1db843a926f)) (q (w 0x12ba282c5050745 0x12941d14a558056 0x296620a83d714af 0x10d252dc0ad086d) (w 0x10ca52ec0270056 0x15c1514a5f8762 0x298e0fb82d494c3 0x17b42f982350b2d))) (q (q (w 0x299e25383a294cb 0x29a625884b70745 0x14ea535c3b9095d 0x13241d14a6d8382) (w 0x29c62dc8a2894df 0xcca539c2d70631 0x128c1d14a7583e2 0x140e281850494ef)) (q (w 0xb4616981f105a1 0x58a169c25f054d 0x8ac10b416388be 0x141649b831888bf) (w 0x19ca3dfc7bf0025 0xe8a348c6910f12 0x23c0c7447188e2 0x29e61728318926f)))) (q (q (q (w 0xcea53dc3d70a75 0x71c0c74a7d8d1e 0x154c2a14a7f811e 0x26664cc852c8a87) (w 0x1496292839d0a4d 0x1dca293c4570a61 0xf442574a818e8a 0x2a163c686b09507)) (q (w 0xcf2543c9a30309 0xd841be4a899346 0x176e20d85da9517 0x1a4626b86910e5d) (w 0x112c21389cd0a55 0x2a3e2dd85a2951b 0xf5601283d50071 0x1cc2548c5870be9))) (q (q (w 0x136c4888731950a 0x13141d14a858276 0x130c5374a938996 0x11c6235847094df) (w 0x2a561f2812d09b5 0x17d42f682830bb5 0x1d7c3b88732952f 0xe8a3afc5a909ae)) (q (w 0x2a664fe85ef0ba6 0x61454dc92f0a61 0x2a7e040844d153b 0x6663cb81990f75) (w 0x136a550c3b7095d 0x283c1534aa389de 0x10e401389d8941f 0x1640288436954b))))))) (q (q (q (q (q (q (w 0x2aa64ce852c954f 0x70c0c84aab89b2 0x1d0e5408742955b 0x2a062be84530bc1) (w 0x62e04781c30315 0x2abe29889cd0849 0x178254dca9b0305 0x18ec42d4ab18896)) (q (w 0x15ca55ac8631567 0x14c255bc20d0b16 0x112c42f4ab9888a 0x1c4638883949577) (w 0x2a2a55ec9950ce5 0x2b063a38abf9236 0x10ca561c35b0fbd 0x14b2562c4370052))) (q (q (w 0xd6c19d4ac19582 0x17843a1852a958f 0x240c38e85e09593 0x65429d4acb8896) (w 0x2b3e22585e4959b 0x2b463ef81c10ff9 0x15ca569c231062d 0x2b5e2c78ad5841a)) (q (w 0x15e2386c70d0729 0x25042bc4ad98776 0x191433749418ae2 0x2b76013843895b7) (w 0x165256fc13b067d 0x4ec26d4ae1845e 0x1c3e387839495c7 0x6440a280950025)))) (q (q (q (w 0x1ff43ef879f028e 0x6a40d981bb1302 0x14ba40dc81b032a 0x69c0408427139a) (w 0x28c41ca4ae5889a 0x26364c685309463 0x1cba39ac7450e69 0x49426c472f921a)) (q (w 0x243651c86708e8b 0x612573c5870bd9 0x275c0c24ae98102 0x8b44b849d78102) (w 0x150e0f3854292e3 0x18c2174c1e505d1 0x156431a46318ab2 0x151e0f385468c6b))) (q (q (w 0x992130c1e304c1 0x78c131426583c6 0x25a62aa896884c7 0x1762183c559060d) (w 0x15542ca45d98aae 0x16662aa85988b2b 0x165a2ebc5570bad 0x79430545978aaa)) (q (w 0x18ce2ac86328c17 0x93a517c1e3145d 0x15342c1424f83b6 0xebe1c183ae8b07) (w 0xfb21f7c38507dd 0x76c12843ed870a 0x16162a6858484a3 0xb6a312c5510c49))))) (q (q (q (q (w 0x76410242db83ba 0x171e2a785c6840b 0x932243c387090d 0x764103424d83b6) (w 0xeb61c183ac840f 0x27ca0efc1df0a7d 0x284169453f80e6 0x1b8e0ee86e285a7)) (q (w 0x277235bc8450d6d 0x76c51349dd8a36 0x1a16342800493e7 0x12343c6870009) (w 0x1a04002467f8cfe 0x1634180048d03 0x7b2341c6bb03d9 0x1afc0f646bb8d7a))) (q (q (w 0x1afe36081ec8d7b 0xe520f6c6c303d9 0x1c5c1e643958e16 0x1b063bc863e879b) (w 0x18fa361c77d0c7d 0x1e34355463f8efe 0x1a8e3c186a28d57 0x1a621e6c7830799)) (q (w 0x1c1c34d46998ee2 0x1a9638386a48d37 0x1d22356c7070d59 0x1e1436347078f0a) (w 0x1b3e3c286ce8d8f 0x1b42385c7870e95 0x1e1c33f46d18f0e 0x1aee3c386ba8cff)))) (q (q (q (w 0x1a021cac7870729 0x1dec35e46818ef6 0x1c363bd870c8d7b 0x1afa002c7690009) (w 0x1ce434b46bf8ed2 0x1a7e39c869e8d2f 0x1a1238bc7390e55 0x1ce438746858e72)) (q (w 0x1b3637c86cc8e1f 0x1a1a374c6f90dd1 0x78400946878df2 0x7be0f7801283c3) (w 0x4a0f3c1e70025 0x79400941e383c6 0x1be6410801283cb 0x4a395c8310025))) (q (q (w 0x20dc00947398ff6 0x1d2e42180128e93 0x4a3b4c83f0025 0x211c00947718fba) (w 0x1dee41d80128ef3 0x7f2009c79d0025 0x3c0fe400b8016 0x4600881fc801f)) (q (w 0x77e2a5838903bd 0x25a20fec5530a8d 0x10744ee4547845e 0x1dfe0d38a9e8efb) (w 0xa0c0f885970be9 0x4c456347839442 0x1e1e42c8a468f0b 0x85a3c6ca390cdd)))))) (q (q (q (q (q (w 0x9c18c479d8046 0x3c00581e48fbb 0x20861a9837c8ff7 0x17ca418c4b91569) (w 0x1c5c37348378836 0x19c238bc2db090e 0x20ee274851b1586 0x179241fc0090a09)) (q (w 0xd54421c37f0d16 0x1a1437348479202 0x7fc18b496985b6 0x27564ea818493bb) (w 0x4940c74a278856 0x2a7e26d8a4780ee 0x10cc55ac0550801 0xa0c5104ac38872))) (q (q (w 0x1372563c5ed0bea 0xd7c3444aeb8e62 0x19cc4d284da95db 0x2bbe1ad84f70262) (w 0xdfa578c2a906fd 0x2a52579c3550d16 0x14f44a04af589ee 0x1e5421285a3074a)) (q (w 0x24042f2876b1396 0xdfa57bc43d08da 0x1a1c3a74af9957a 0x73429d474f83be) (w 0x214257dc51b08da 0x2bf61f183e51352 0x1b8a57fc12502f5 0x2a1c19e4b018442)))) (q (q (q (w 0x4400589ea950f 0x27542134b03801e 0x592582c08113ab 0x113c4ea4b078012) (w 0x105457e4b098102 0xaa4322896e9617 0x246c3c485f31076 0x16ec39b899b10be)) (q (w 0x218c5858aef09b6 0x4c420a841b09d2 0x1e1c418851b0fbe 0x194c432865b10ba) (w 0x2bda41dc65f109a 0x217c42885bb07ca 0x20c442c846b08b2 0x219432d885d0f0e))) (q (q (w 0x2bf442e4af78ca6 0x20c657b88310cb6 0x1ff4002807b0309 0x2bec0e087290f3e) (w 0x13dc07387df090e 0x136c26e824b09e6 0x2064427833d0676 0x4c4568407b832a)) (q (w 0x1bb44cd807b0276 0xc941be86fb0d5e 0x20c425d87c106aa 0x20ec57b853b032a) (w 0x196c42e85f910c6 0x213432988650f0e 0xb9c189407b8cbe 0x1ee25c807a8f0f))))) (q (q (q (q (w 0x24fa418c587152d 0xaa457c483b85ae 0x161c2f685f50b72 0x2b4632e8852927f) (w 0xef4257407b80f6 0x1f41d5842895ef 0x2c2e1d2842495f3 0x1362586c91b06f9)) (q (w 0x18e44314b0f934a 0x1a42589c8611623 0x216a348c5bb07ca 0x2c3c3384b158c7a) (w 0x1362587c35b0262 0x2c5e33887850c02 0x2c660c1890b06f9 0x2c6e2f0871d0849))) (q (q (w 0xc4a58ec02703c1 0x2540c84b1f85ae 0x2c3e27b8b0e9643 0x2c8e0ad815713d5) (w 0x1782592c78b0cdd 0x24343c24b278b76 0x2ca627b86070bfa 0x2c5e27b8131162d)) (q (w 0x19ba382c7050701 0x13dc26c4b2b8bfe 0x3cc41f4b2d825a 0x5ec0748106907f) (w 0x18e44304b2f82fe 0x2cce1d284ae9663 0x121a59ac029095d 0x1c5439683af0726)))) (q (q (q (w 0x7402080e50d0e 0x2cde48184d709b6 0x2ce62d1826f0b8d 0x2662581c8591605) (w 0x28c42434b3b8366 0x2cf600e83ae9463 0x14aa59fc1ff0ae5 0x14841d14b419306)) (q (w 0x246c392451f8a3e 0x2d0e34487668a43 0xe945a2c3e5155d 0x2d260dc837c968f) (w 0x218c43286531661 0xed42c485709663 0x2d3623f84d89697 0x21925a7c3b50ae1))) (q (q (w 0x8542bc4b518ca6 0x2cf42124b53877a 0x2cdc5464b3d884e 0x266c32d885d07ca) (w 0x14ac31d873b1396 0x218c40c884f0896 0x219259bcb1110c2 0x127c1d1866d0b9e)) (q (w 0x2d562dc88590936 0x10400e80e50e9d 0x109c26d84d70b46 0x272c4cd8795084a) (w 0x1d3e1f2852b0e76 0x197c426813b1301 0x1e444c1852d032a 0x4940728a3116aa)))))))) (q (q (q (q (q (q (q (w 0x213c42b84db09ae 0x18843364b5590c2 0x77c3a68b310e1e 0x266c4a387890b46) (w 0x213c42b8b550e66 0x218432d885d10c6 0x194c563474d8b72 0x10fc3a683970b12)) (q (w 0x16e43a7843d088a 0x21741f28819109e 0x218c31d885b0cb6 0x2c444308b3710be) (w 0x121c1c98b3c8e9b 0x1433f87290e26 0x135c020801d01ca 0x266c212842709b6))) (q (q (w 0x76295873b1396 0x14b40ca81a91301 0x1d3e17083128727 0xb243248b030636) (w 0x17b42f9857b0b16 0xe4c39f878110c6 0x4940728a31093e 0x213c42b84db09ae)) (q (w 0x218432d885d07ca 0x206c296873b1336 0x111421f844d0f3e 0xf943a6801d087a) (w 0x18ec42d865b10ba 0x20644278b3710be 0xe4e588886110c6 0x21841c984ef16a1)))) (q (q (q (w 0x54c4f543939622 0x18e432e88608e9b 0xe4e1c9885310c6 0x14b2598c6890eb1) (w 0x2cf63388b3792fe 0xdf45a8c9850a59 0xd54586874696ab 0x15e41e98572961b)) (q (w 0x2d661a98b3a96af 0x25de1eb83dd12ed 0x14ea5adc0ef0625 0x2d7e2588b5d88e2) (w 0x2c4c5b0c4b700f5 0x2b1a1c9c39310aa 0x179a589c3970b12 0x1a243bb4b638576))) (q (q (w 0x144428683a296cb 0xc6c30d86508a1b 0x246c3c5837d0ce2 0x10f429787470e7a) (w 0x2c8a30dc587127e 0x2602270c4e115ee 0x1984429493f832a 0x2d9e25684e69303)) (q (w 0x15c42f68ac70822 0x2d9a5b4c1fd0b0e 0x64c06080b300aa 0xac5918b69031a) (w 0x108c2c385730ae2 0x211a060c1fd0726 0x25fc3394847837e 0x2c8e280835b0a5e))))) (q (q (q (q (w 0x1f7c0a588470319 0x217c22585bb1646 0x219442e88550182 0x218458a8665109a) (w 0x206c4c087fd10a6 0xbec17440c190aa 0x854423c319062e 0x2dae32b885296cf)) (q (w 0x20c442f40c18182 0x216421e844b16db 0x2c8c28687de96df 0xfa42c2824d0782) (w 0x2a3c2d287590da6 0x187c2fd86890d7a 0x19b4339822304e2 0x21642dd85e10bca))) (q (q (w 0x1cec3ca881910ae 0x1cf43c587411402 0x20c2111c4e90a5e 0x138449f424d94b2) (w 0x2dbc126885f0446 0xe4c32088590ab6 0x2c54432885d0ffa 0xf0625e8392849b)) (q (w 0x142a270c31b0701 0x2604060824d0782 0x214c42a886110b2 0x9362c883a28183) (w 0xf0625e84b30745 0x2d3a5b8c58d0ae1 0x246c2704b4f8b1a 0x133c26383a289c3)))) (q (q (q (w 0x133e1aa837c898f 0x53c3a64b738636 0x14045b487df0e9b 0x2194298852d087a) (w 0x2dd61aa837e96d3 0x2da43a38b779236 0x199431b884d0552 0x13041de87c10346)) (q (w 0x21642c385710782 0x2da60fe839310ca 0x2abc1f1874d09cd 0x15c41d284ad077a) (w 0x1784591857b0fbe 0x1d043328a01109a 0x112c2dd81a90a62 0x21740fe8b6910be))) (q (q (w 0x214c4308b1510ca 0x195c4c080c110aa 0xcac328474d90a6 0x1a143654b698c5e) (w 0x68c1118b6c96f3 0x156c5b784c10f82 0x219442e83930c82 0x218458a885914b2)) (q (w 0x88c28783c08447 0xe4c42c89810e9a 0x306060885510a6 0x302111c90116e9) (w 0xc62060c3930972 0x9dc166450f85c6 0x26064cf84d88e9b 0x2a3a579caf30bcd)))))) (q (q (q (q (q (w 0x10f44cb4b6d8f2a 0xdac1b68b02932f 0x2dee2b6831696df 0x17b42b8843d1615) (w 0x109423f8b329617 0x1cec4cd89cb09ae 0x2dfe2258b7d8a56 0x12625bdcb7b095d)) (q (w 0x134c1898b7b01e6 0x15ae2b5831696f7 0x12cc060864f16f5 0x11fc2574b7b8726) (w 0x2df62778b7c9703 0xcac42682dd0625 0xb2c581899906aa 0x6e42fa82c90552))) (q (q (w 0x217c3cf84c10f82 0x2e0e21e844b089a 0xc41d485810799 0x1b4c340870d0d7a) (w 0xcfc2e18357049e 0x181c26a866d0ce2 0x215c2fe8481090a 0xf9c1f28819109e)) (q (w 0x93e1aa89988063 0x63449f81bf1202 0x4c409d87df0ffa 0x101401884d9024a) (w 0x13043e088590782 0x1a3c39f839310c2 0x1e2c39d899b0e8e 0x304277852b0e7a)))) (q (q (q (w 0x1e7c0db8b748063 0x17bc2f682a908de 0x2134018885f0b96 0x14ac3a3891b0cc6) (w 0x2e0c5be83e510ba 0x13043e08b7b09de 0x3041c988590782 0x1e7c0ca80ca8063)) (q (w 0x109c4ac853100ee 0x15e44e5898312e2 0x17841d2876b0ee6 0x16e420f84171596) (w 0x13c43ef8b6f0cf2 0x19540fe8b7f09d2 0x161c2c7885f0896 0x2194060857b0c96))) (q (q (w 0x21641e088550062 0xe4c26087c1097a 0xf3623f84dc86af 0xf9e018865510c9) (w 0x5fc3fe8145020d 0x1cc0ca81a302f6 0xe945818b6f155e 0x2da43e0857115ae)) (q (w 0xf0427484f10fbe 0x68e26084b310b2 0x217c4e585cf1615 0x68c2958b7f0e76) (w 0x217a0d1c8590782 0x68c21e844b1386 0x3041ab83e703fa 0xf0442a803110ca))))) (q (q (q (q (w 0x15aa0d1c8590726 0x195442e43578c9e 0x219406081a307ca 0x218458a88550062) (w 0x196c018c3930972 0x17cc164879e8183 0x19c20d1c43d089a 0x161c55d43e7943a)) (q (w 0x2064427885b003a 0x13562dd8ac8890b 0x2ccc212456b8896 0x68c295873b1396) (w 0x18641708b030ba6 0x68c30a83128347 0xf04242855b0a86 0xf9401885f910b2))) (q (q (w 0x217c2c9864b0c9e 0x2174277857b0ad6 0x138432841a38726 0x2c0c296862b0e8e) (w 0xaa416482cb0372 0x113442f879f0bea 0x213c00e843d0896 0xe4c01885f91032)) (q (w 0x15745b6873a803b 0x1216225856b0a56 0x213415481b9049d 0xf04018865f0c6e) (w 0xe4c26087c110b2 0x74242885f09de 0x13bc1c984c10f82 0xb242fb401d87ca)))) (q (q (q (w 0x2172270c5d3090b 0x186a00ec1a3003a 0xf5c58941a386aa 0x30400e88648ad7) (w 0x2614298401d90aa 0xc4329801c8183 0xd5432f884c803b 0x170e4c187608b03)) (q (w 0x14c2369c1b90a61 0x74568473f9306 0x1c94214401d8062 0xc4264807a8ffb) (w 0x2d8a00ec393003a 0x14ac3cf87411402 0x10cc42f843d08ba 0xf041db858707e6))) (q (q (w 0x218442c863d10b6 0xc600e88510af6 0x213203dc35b162d 0x6fc0c742238446) (w 0x3cc4f54393813a 0x15e410a8aa10626 0x18f442d83b712d6 0x135c3018a8e8993)) (q (w 0x1e542c38afd10be 0x18f439d885b1336 0x219443081b90a5a 0x217a40cc85310ba) (w 0x206421e845b09aa 0x21641e084c10f82 0x15ec432801d10a2 0x135240cc03110ba))))))) (q (q (q (q (q (q (w 0x161c4d4885f087a 0xf041f8863d10b6 0x15ec00e885110b2 0x2154018885d1032) (w 0x2c52018c86110ca 0x21641e083f31352 0x246c331822289ab 0x217c3cf8747036e)) (q (w 0x10f422d845d0a56 0xf0426087c109aa 0x88e00e885110b2 0x218226ac5cb0745) (w 0xedc2b842238446 0x744288b151033 0x219411181fd10c2 0x2aaa018c8550062))) (q (q (w 0x2134098833b0c0e 0x6dc32c868f0fbe 0x1e7c3a3834d16de 0x117420b852b0cf2) (w 0x7f4264843d14b2 0x18f442d858f0caa 0xc442a801d10a2 0x1f0442c83c110c2)) (q (w 0x6de325864f0982 0x216c40c865503f9 0x6dc111c8610c7a 0x2dac018801d10a2) (w 0x1aec37040318062 0x24c4f541b7857a 0x1c641f642bd8132 0x161c10b43ed9372)))) (q (q (q (w 0x3fc18646e18b26 0x1e7e3a185e48e33 0x2a82426c053086d 0xf741f883a30912) (w 0x1a2242bc8591352 0x2c42480c2b70572 0x1b8a018c8610062 0x196c018493f85da)) (q (w 0x1e2c2c0867292d7 0x219442e85bb0e7a 0x270c40d852c9387 0x217c018885512d6) (w 0x295a40dc0310ca6 0x2d94312496b881e 0x28761fd84369387 0x17b248bc3f3122d))) (q (q (w 0x161c4d48abb8822 0x28a44cc4ac988b6 0x1e2c2c086730b72 0x116c0dc852d0e7a) (w 0x216426083c10f82 0x2154432801d10a2 0x10ca2c0c81b0062 0x116c51b4acb87e6)) (q (w 0x297e2308a5e946f 0x1d1a2c0c58110c5 0x8c42fa4afd923a 0xc432985809607) (w 0x27ac01385788b03 0x25b455084970c22 0xe7442c83b71286 0x74428881b1566))))) (q (q (q (q (w 0x10e2308c0310b02 0x25b61db89a9156a 0x197432d86111566 0x160400e88510062) (w 0x21445508ab28c23 0x11841d1848b003a 0xc442c861108b6 0x160400e88511036)) (q (w 0x160620887828063 0x2992308cabb158d 0x103c53b45818b02 0x17843a185308f07) (w 0x20642bd8857087a 0x216c00e885110aa 0x217442f85bb0c7a 0xc427788530cc2))) (q (q (w 0x161c40c45e190aa 0x18f4431885b1037 0x10c427348578c72 0x215c4284431895e) (w 0x19840fe85e1003a 0x215401884ef10a6 0x16a22f0c86510c2 0x19742f048578496)) (q (w 0xc443284ef10a6 0x85456c45e190aa 0x217e2778ad090bb 0xeee10a83bb0aed) (w 0x7f433c84170991 0x192c2c7865516de 0x216c11183c10c9e 0x216431c863d10c6)))) (q (q (q (w 0x128424c422390c2 0x21660788aa08993 0x13a400e822310a1 0x13c43ef85e1003b) (w 0x88e42a803110a6 0x21462b883dd1281 0x88e2f086570445 0x289242dc3b316e1)) (q (w 0x194c111424b8496 0x1d0c2f342238bc2 0x250622b85270bc3 0x218431c84c110c5) (w 0x215411181b90f82 0x215442f80308447 0x74111c8650446 0xc442984f10fbe))) (q (q (w 0x194c111401d90aa 0x761118657003a 0x2c42018cafb14d1 0x2182111c01d0972) (w 0x7600e822316c2 0xcf2111c51b14d1 0x25dc56147c1933e 0x1d823efc39707a2)) (q (w 0x106c2f647238e46 0x161c2b848538746 0x18d6253863490ab 0x1e7c293485f8ca2) (w 0x1784298479f88ae 0x25de277824e90cb 0x2b024cfc4ef1331 0xd4c1bf49eb8a02)))))) (q (q (q (q (q (w 0x13bc4c38b7494ef 0x2ad61ad86729567 0x2aee19e823d0545 0x29ac1dc84a11285) (w 0x2af655e8b749583 0x1922568c68b14a1 0xc945aa45838b06 0x2b6649d82928c93)) (q (w 0x2c2e09981370d0d 0xc7c588c35d06f9 0xdf417b8670962b 0xab43414b1786ba) (w 0x25d45ba4b618556 0x4e43424b6386aa 0x145c1d14135826a 0x13c45ac4b658a36))) (q (q (w 0xd3c18e837c96b3 0xaac15681ec96d7 0x2dbe2788aaa96db 0x2aca5b8c0970549) (w 0xa8a5bdc1bb0562 0x29421d4b7d8582 0x2e0e07386e296ff 0x28be1528a2f054d)) (q (w 0x135a5c2c1c1031d 0x2e262968b87933a 0x5e25c5c9cd084d 0x5fa5c6c0ff029a) (w 0x17ca074c17b01d2 0x4c45044b8f84fe 0x2e4e09681849723 0xee09082370075)))) (q (q (q (w 0xd6c5048a391489 0xee404c84348243 0xee404c84389473 0x296402884e6972b) (w 0x2e5e1fc84330876 0x252a5ccc5b90bc9 0xffa4a5ca51048e 0x25d41bf4b9b8cc2)) (q (w 0x28465088438973b 0x10e25cfc057145d 0x125452649099212 0x2e8e1358a249743) (w 0x2dd25d2c11f09a1 0xc5a5d3c2bb15a2 0x7841534ba98422 0x6e43e44bab83c6))) (q (q (w 0x2ebe12388be975b 0x2ec61a981b106fd 0x1db25d9c4a114d5 0x2ebc436476d82b6) (w 0x169a5d7c6650cc2 0xf742bb4bb58eba 0x2ee61db8578976f 0x7cc11582e90625)) (q (w 0x12ba5ddc847042e 0x8045124bbd8992 0x1d0c2994a258406 0x1404090453394a2) (w 0x2efe4fc88da8243 0x232a5e0c41508f9 0x2f0e2a985551032 0xedc52989091541))))) (q (q (q (q (w 0x128425689429213 0x24ee49d8290978b 0x16a25e3c3f5086d 0xedc2bb4bc987c6) (w 0x12bc0148a4a9797 0x2eec01388469497 0x9c0148578979b 0x2f461588b74979f)) (q (w 0x10e25e9c1fd0af1 0x11862308ac707a6 0x281a5eac5870ae5 0xecc5db4bd78152) (w 0x13564fe84d48767 0x3a539c1ff14e5 0x3dc0b64bb78516 0x16442f640f7825e))) (q (q (w 0x1dbe159876e97b3 0x2f6e041808d0f35 0x2f6c401807f0f49 0x2f7622785e697b7) (w 0x112c5c5cb8b0a61 0x2f860a4818c97bf 0x1fc25f1ca010bc5 0x2f9643b88110256)) (q (w 0x109a5f3c5010a59 0x2c3a54be98896 0x207a5f5c8d7001e 0x2fb6438800f0016) (w 0xa825f7c0a70321 0x3c00581e303c2 0xa840288b1c97e3 0x445f64b1d8546)))) (q (q (q (w 0x2fc60088bf097db 0x202c005800f0e71 0x28825f9c80b0022 0x2fd62f785f5082e) (w 0x7ba5fbc1550325 0xa825fcc0a1014e 0x2c825fdc2310456 0x2e7c1534bfd8386)) (q (w 0x2ffe0778318973f 0x30061538257145d 0x300e2268457113d 0x301627784f10fed) (w 0x21b40ac81551059 0x302657b8a4a980f 0xcca605c49302c9 0x303e0eb8c0d8972))) (q (q (w 0x304652582110165 0x17d2609c4a109a1 0x12f401d4c1588e2 0x13c43f0403b805a) (w 0x272c2134c1790da 0x306e1f284249833 0x5fa60ec3e5084d 0x307e28d853b0832)) (q (w 0x4a610c4971499 0x308e053809b0142 0x64a612c4c914a9 0x83c18c4c27814e) (w 0x30ae32788189853 0x26fa616c48d0745 0x5f2617c08f012a 0xa40c94c318a1a))))))))) (q (q (q (q (q (q (q (q (w 0x30d605981929867 0x30143f38501116d 0x2ef632f8bbc980b 0x280a1a4c349054d) (w 0x16ec4074a03980a 0x2f3c10982a4980b 0x197c0fe8572986f 0x11cc1d14c398cc6)) (q (w 0xb045f9446d88da 0x196c2a24473858a 0xf745704c3b8b6e 0x30fe31a8c3d8ca2) (w 0xc42620c39d08f5 0x26439c42998532 0x112c2974c438126 0xa940298264988b))) (q (q (w 0x8ac0f88bfb188f 0xb2c5f94c498462 0x11c45894c4b8592 0x161c2f74c4d8732) (w 0x26060988980989f 0x2c0a628c63d1025 0x2c0e4058a590b26 0x161c406865318a1)) (q (w 0x314e181865098a3 0x2fcc58186750ca1 0x203233acc5116d2 0x7f42b98b038c7a) (w 0x8a432988130caa 0x315e2e783c098ab 0x2fcc4058c550bde 0x314c33c4c5598a2)))) (q (q (q (w 0x315462b8c538c5e 0x19d64058c510cea 0x136a628c3e51009 0x11d41d14c5587ca) (w 0x2476154891c98b3 0x193c11c83dd0b31 0x81c0f582da98b7 0x38c34286cb0dce)) (q (w 0xa4c19c833d0036 0x1bec49486ed0522 0xcf262ec24706f6 0x24a437682930082) (w 0xdec62e86fb18bf 0x91c62f4c5d848e 0x318612385a498bf 0x2492631c4ef1009))) (q (q (w 0x59a492c3dd07a2 0x27c21b4c6580b2 0x7dc1b94c6788ce 0xdb433c437186e2) (w 0xf642cc43738a3e 0x2ffe5ff818c98d3 0x183c635c0f305d1 0x56c0f0460f8602)) (q (w 0xf944784c6d82ae 0x31c6180831098df 0x19e2639c0530541 0x14561ce85150bb2) (w 0x2a4a639cc730549 0x196c4094c75872e 0x135263cc63918ef 0x13565fa8651094e))))) (q (q (q (q (w 0x8be11a822f0549 0x64c0ac8155137d 0x11861cb846098f7 0x81a63ec1b31565) (w 0x1d5436383950006 0x153410f85850ea6 0x1e6c0dd88068007 0x112c298439592c6)) (q (w 0xd4c0d989888eab 0x262625b850292c7 0x2b822edc5570bb5 0x27c15e4ae18aaa) (w 0x310e04e8c42857b 0x2e32270c46f09c1 0x443fd4b8d86ca 0x1f7e1eb87de8ff7))) (q (q (w 0x2d9a518c3871461 0xe141f64b678012 0x30f64fc8c3c87db 0x2a621b9c1f906e5) (w 0x7645124a9983f2 0x303e08f8c0e944b 0x2ef2608c0271821 0xd6c5944bbd8cca)) (q (w 0x19260dc86489653 0x17621fecb9b07f9 0x21c45f645d984fa 0x2fb610788469737) (w 0x7f263fc36107cd 0x1c58345ab8b56 0x32064c1852c960f 0x320e452844d0f71)))) (q (q (q (w 0x16c642c27d04c9 0x31cc64245b18b62 0xe5c5104c858542 0x32261f28aee990f) (w 0x2932645c0ef05d1 0x2410b4c8d88fe 0x155c2f74c8f85d2 0xbf41894c918aaa)) (q (w 0x165e64385969927 0x1cf4643c78b1489 0x325e1738318992b 0x64c18983011915) (w 0x2d162258b449917 0x7f264cc0571639 0x2d5c2cc45b58b6a 0x2d6c0c64c9b8ae6))) (q (q (w 0x327e0a3818e993b 0x1612650c07d0175 0x83c0f04b319662 0xc2c3284ca3862e) (w 0x1ea422788948617 0x259e04d8966994b 0x329e05580a50e71 0x32a632883010625)) (q (w 0x2722655c0111755 0x150a656cca316b6 0xf9426e4caf8cb6 0x32ce1f285a89963) (w 0x32d62f6841f158d 0xe265bc2570541 0x27c06643e187c2 0x32ee27b87ec9973)))))) (q (q (q (q (q (w 0x2c007801103cd 0xb743fd4cbd8aa6 0x330600881e0997f 0x330e3da844f1141) (w 0x33163fa84f71169 0x10e2663c6bf0ded 0x32546224cc98056 0x332e0858686992b)) (q (w 0x1d6e522875b14a1 0xd2a666c2c70545 0xd2a667c36505ba 0xb941894cd1829a) (w 0x82c65f831299a7 0x335e480871099ab 0x295a66cc66303f9 0xc5a52bc4af07a2))) (q (q (w 0x5446674cdb804e 0x165e2cb8bf499bb 0xc4c18b820d197d 0x338632d880e99bf) (w 0x2c0f14ce39026 0x2c4124ce58022 0x339e44c8011001e 0x256c674c12b0fcd)) (q (w 0x2ed44af4ceb830a 0x91c3784bb5848e 0x22541f288a68de3 0x33a609d8ce899db) (w 0xa82542c3e51509 0x20c4504cef847a 0x44005882c99e3 0x4ec3ed4cf3801e)))) (q (q (q (w 0x25444ad4cf58262 0x3c0094cf78526 0x33ce45d8cf299f3 0x3c008800b0e91) (w 0x445f54cfb9196 0xa4c4c7842697d7 0x33f603f8cf6931f 0x10aa67fc4690be9)) (q (w 0x10c5d14d01811a 0xc1a681c2950522 0xacc1bf4307894e 0x158410f85849a0b) (w 0x342604688949a0f 0x2cb2685c08d12f1 0x129c3184b2d8e62 0x5d403785229a1b))) (q (q (w 0x1fc4f44d0f82f2 0x216c1d14d118562 0x189437487769a27 0x2eda179c2f305b6) (w 0x3332312c0530092 0x7dc53a46e98136 0x1f063e084da8eef 0xc6253ac6af0d41)) (q (w 0xc7c62e49b19362 0x2ede31c863b069e 0x345609d807f0309 0x1c3a68bc24719f9) (w 0xd745764d1989f2 0x10e021825095db 0x346e27e84f90e21 0x10e14880430529))))) (q (q (q (q (w 0x81a68cc4fd1a31 0x347614882930036 0x326a68fc4530a61 0xfaa117c573045e) (w 0x13bc27e84f90896 0x260c5228a511a3e 0x1c04381878b1402 0x34721f5c37f0dfa)) (q (w 0x348e3418d218d8e 0x281a692c0771459 0x26c0c74d278132 0x102e20585c49a53) (w 0x27b22e2c25f0545 0x13bc2974d2b8122 0x34be05282a29a5b 0x1bf21d7c715075d))) (q (q (w 0x83c1524715964a 0x51c49b4b258156 0x2cf43228b549a63 0x34ce1fc843696ab) (w 0x4dc33d4d358126 0x34e62c386509a6f 0x29c63398a7106fd 0x2fd6627827d17e9)) (q (w 0x34ee1be872f15c5 0x2a4a69ec4770be9 0xaec5ee4d3f95f6 0x350e15482a29a83) (w 0x3516339859f09b5 0x2a4a696c4571a59 0x32043794a9388b2 0xd6c09585010676)))) (q (q (q (w 0x335e2288cd69a8f 0x2ba454ac7311529 0x352e095833a9a93 0x5fa261c4c316b9) (w 0x13c44b14d4d8952 0x14ec262846c9a9f 0x92e121824a9aa3 0x2f061e78bc1086d)) (q (w 0x17cc4fe841b0745 0x34de0998d369aa7 0x146e29d851b14dd 0x28da6aac5cf0745) (w 0xaa414a4d578c5a 0x22404286849ab3 0x35762e485f29ab7 0x357e0e384770a75))) (q (q (w 0x1f026a9c4a51aa5 0x34645b64d6187ca 0x35966a2833c9ac7 0x169a6b3c3e515c5) (w 0x91c2dd8c5f07d6 0xacc1bf86fb0f2a 0x174c12643eb86aa 0x3162126c5f30bea)) (q (w 0x317e1268c5988de 0x24fa6b4c2470671 0x35ae19e833901c6 0x10da6b6c57b12f5) (w 0xc0461f4d6f813a 0x2c7c19d4d71987a 0x4ec1bf86fb0dda 0x35ce1ee8594963f))))))) (q (q (q (q (q (q (w 0x8e456a4d7596d2 0x171e5a185c695ab 0x17d25a1c3e5131d 0x178a2c4c58908ea) (w 0xc6c5d44d778c8e 0x35ee046895a9af3 0x28f25c1c2ed1705 0x82418b4a3d87ca)) (q (w 0x35fe2ae85e29afb 0x35426c0c5610529 0x11c428d41cf839e 0x1bbc19e451b8a2e) (w 0x17ba377c24712be 0x13bc45a44d589aa 0xe942bb4d5191fa 0x61c4a882969b07))) (q (q (w 0x361e152801c9b0b 0xd8a6c4c2b11459 0x2945074cc7998e 0x3636026817c9b17) (w 0x313a6c7c4ef0ce1 0xa9a6c8c28704fe 0x112c3d94d938156 0x4d2601cc030f4a)) (q (w 0x20c5a14d958112 0x366611882a49b2f 0x11a42c982cb0be9 0x367615f82a29b37) (w 0x7fc6c14d9f84a6 0x368e04681869b43 0x369616182090549 0x33926d3c63911b5)))) (q (q (q (w 0xb2c3fd4ce5801e 0x4d45b64da98592 0x2fae46b8bea9b57 0x36b615880831459) (w 0x2b3a5a8c4e916a1 0x7841884acf8566 0x36c631e87489b5f 0x31126d9c63d1179)) (q (w 0x289a567cacf0e86 0x1d0c5584db587ca 0x17846224db7988a 0xf9455145e18896) (w 0x1ee427787a69b73 0x36f620a847a9b77 0x23da631cc63102d 0x25326dfc7f106c2))) (q (q (w 0x2e4a6e0cc45130a 0x13ec3884a95952a 0x1ae45c94dc389fe 0x371e1b0861a9b8b) (w 0x1f926e4c44d16f5 0xc5a6e5c8930262 0xc6c18b4dcd841a 0x373e14a838103fe)) (q (w 0x1bcc1bf828f0679 0x894341428f8e06 0x18e43db42258cf6 0x33e26e9c7b51ba3) (w 0x59a67cc00b0022 0x48a6eac0070012 0xac468b41238202 0x36be0f28dae9baf))))) (q (q (q (q (w 0x22826ecca3511dd 0x13bc5aa4ddb8c72 0x76c0ec82969bbb 0x3786194874e9bbf) (w 0x19ba6f1c2eb16d9 0x18e446242f785ee 0x1a0435381409bcb 0x1e62340c0e50283)) (q (w 0x79a353c1b30376 0x20526f3c543042a 0x16ec44f4de998f2 0x18ec4064deb913a) (w 0x51c0c54ded902a 0x2c00887688317 0x220449a4def801e 0x1e726f8c8a9104e))) (q (q (w 0x13bc457422d845a 0xa140bb479d91e2 0x18ac69c4df386de 0x2b7e1238ade9beb) (w 0x33926fbc5cf15cd 0x371439b4df984ee 0x21ec12388ee9b8b 0x28260958a089bf7)) (q (w 0x21ec47e87f5102a 0x21dc12388ea9bfb 0x37166e28af49bff 0x3806434808d0ffd) (w 0x1e92701c63d11c1 0x1f4a702c89f056a 0x6e43de4e078372 0x2c4144e098352)))) (q (q (q (w 0x37ba705c011001e 0x22ac7054def91a6 0x33e63d68cf89c17 0x1fc2706c5010fe9) (w 0x23f2707c8f70a02 0xcc0894e0d9c1a 0x384e6f588a49c23 0x38563e981af0fe1)) (q (w 0x385e4528deb0ce5 0x1cc60c2873118a9 0x5d40bd84ab020d 0x12bc0158a4c8957) (w 0x4ec45b4e19862e 0xf7c01c4e1b90fa 0x387e03180cc9c3b 0x2392710c39d09a1))) (q (q (w 0x23ba711c6390c76 0x18f447c4dfd9bfa 0x389e0a984e69c4b 0x38a6450844d0f69) (w 0x21ec47e8d470fe9 0x38b631c88f29c57 0x38be1db8bc310a1 0x38c643e824711e1)) (q (w 0x38ce4238215137d 0x2eea717c55b1c5d 0x33264238bcd1992 0x38967118e2511cd) (w 0x23d271ac5550ae1 0x18e447a4e2d9c5a 0x376e6ed88a29c6f 0x23cc71cc63d11c5)))))) (q (q (q (q (q (w 0x226c31e88a09c77 0x1cec2268c189c7b 0x38fe31e88e89833 0x3306007800b1981) (w 0x234700813b1125 0x1342720c1870306 0x30f21e8c4af07a2 0xedc4a146278c4e)) (q (w 0x305e60b886a9c87 0x26a42f984111585 0x4b44354e45876e 0x159c2144e478fc2) (w 0x1dac36f89cb052a 0xad45ee8e498eea 0x27e461f83169c97 0x393e01582169c9b))) (q (q (w 0x323e1898c8f062d 0x2502728c45714a1 0x25cc1494941856a 0x395631d88ca9ca7) (w 0x36ba72bca451161 0x6440a38e5999b6 0x63a72dc787031a 0xc5a72ec08f02b6)) (q (w 0x64272fcdaf042a 0x18ec45a4e61985e 0x28c4844e63915a 0x2cc42c89be9ccb) (w 0x55c0c64e6780a2 0x33c1ed80389cd3 0x399c0c843db8192 0x20c4514e67831a)))) (q (q (q (w 0x33c43da4e6b8f6e 0x39b6051819299e3 0x329a11dc23b07c1 0xe6c62643e1815a) (w 0x329e0df8d30989b 0x27d2654c32b1951 0xc0c64949f59922 0x2cc62a68b309927)) (q (w 0x3442205c54f0815 0x153c2e34d11834a 0x7a60f48bb68b8f 0x9325dbc19d1a8d) (w 0x7e462f424d83f2 0x30fe4fc8c3e98bf 0x1352698c9f91ae1 0xe6c63a44d59922))) (q (q (w 0x351e6488d5298eb 0x27aa62fc2c918bd 0x113421349eb8366 0xe661cc8c409aa7) (w 0x6240ae8c2518f5 0x31062648b34984b 0x2dba6b8c27d19c9 0x18ec3d74b6f8262)) (q (w 0x31ac70c4e6f8f6e 0x304c5504c6b8626 0x14464e8e589827 0x22fa72cc18d0322) (w 0x327472f4e718b76 0x39d609887f69ce7 0x39de43584f70fc1 0x1e6228bc5171a99))))) (q (q (q (q (w 0x6643de419f833e 0x205c0cb87f68333 0x20440cb87f09a9b 0x39ee6e68bea9cf3) (w 0x67e0cc8197033d 0x22b2262c4c516b9 0x14ea73ec7ed0262 0x8244e045078a0e)) (q (w 0x39fe17181e49383 0x27d2740c2111935 0x18ec47445978b2e 0x39e673c87d293eb) (w 0x24d26a6cd4d0fb1 0x231249ac57f0afa 0xa6c21b4e2b9c56 0x302c59a4e839876))) (q (q (w 0x1862605c0510012 0xb9c257856f060e 0x302c4df849717fe 0x302e0c6819100a2) (w 0x287c0c68147137d 0x28244764e8596ce 0x2e4a504c7f310f2 0x21ac3f087a100fe)) (q (w 0x1b2400082069d0f 0x60ee86bb0dc6 0x42a5854f18c1 0xa5c13882ef0436) (w 0x91c4af8adf067a 0x268451f86db0003 0x77609d86b10d6a 0x108210dc961101d)))) (q (q (q (w 0x6ac3cd406b80d6 0x6660cf81990fb6 0x31520cfcc470541 0x4c42788c45133a) (w 0x33d467488048357 0xbbe74387fe84e3 0x258604681dd1af5 0x24be696892f12b5)) (q (w 0x1712623c20918e5 0x5cc06645c58122 0xacc148417381a2 0x308e0dd8c229d0f) (w 0x632744c1b90f85 0x117c5ff4e8b837e 0xb8c282445f993a 0x3a3e32f8e249d1b))) (q (q (w 0x30ec21b82830bb9 0x97c1fd80a50546 0x17764c1875487f7 0x3a46277865d1159) (w 0x23a43e783550c92 0x3a3c71289570c76 0x65461181908c93 0x3a560e189ba9d27)) (q (w 0x2ab274bc34d0695 0x2cdc6c74aad8136 0x3cc4234e9989de 0x19844564e9b8632) (w 0x23a41f5897711c2 0x255c31d88871192 0x329c3a44e9d8566 0x1fb43d7880d08be)))))))) (q (q (q (q (q (q (q (w 0x6cc0dd81a90c76 0x3a3c00e8e9d032a 0x18ec7488b549d3b 0x2032748c95706aa) (w 0x18ec3d78e9f955a 0x27d2750c1bb0352 0x389474e8ea11d22 0x192648286491d1e)) (q (w 0x1f6a482c09b03ad 0x1dc2748c15902a2 0xdfa74ec1550292 0x246c4a6493b9276) (w 0x28760498a1c9d43 0x21943a386471d41 0x388a750c2b30a62 0x26fa324c6490ca6))) (q (q (w 0x127c1f64ea382ae 0xf42752c4db09b2 0x121c086849b021e 0x1a1c002872d0d3a) (w 0x24444ad801901c2 0x2aac3a3847f0d72 0x3a9e09d85290a5a 0x3aa61c086470bcd)) (q (w 0x3aae0d981a90fb5 0x2032756c1a91005 0x3ac631d8eaf8352 0x534759c1a90e71) (w 0x1a3c55d4eb59d56 0x389432d88ee9577 0x236444788fd07d6 0x28746ec833c9d6f)))) (q (q (q (w 0x1bec3db88a30dda 0xdfc21e84570896 0xd4c278813112c6 0x3ae643d88630566) (w 0x26462af85611321 0x3adc75dc6531c49 0x3ade47a886310f6 0x3ada75ec2d70a09)) (q (w 0x141275bc6491d1e 0xdf275fce2505ce 0x211475342f785ee 0x205445a887b111e) (w 0xd3c49a4ea7807a 0x28041bf85e706a2 0x3b0632988fc926b 0x64c761cea709de))) (q (q (w 0x38947478eb7014a 0x192445a88e70c7a 0x266c5a68a4c9d8b 0x23ba5a6cc450e76) (w 0xf8c1f2805d04be 0x2934030847f09ba 0x1dfc39d87b71336 0x1ad2763c8a30a62)) (q (w 0x24d635786fb126a 0x13c43fa844b1d8d 0x3b14451813b169a 0x21ec75b89c5102a) (w 0x192445a88f51d1e 0x1edc15d89349d8f 0x3b1c03b809112b6 0x4ec5a684ed09d6))))) (q (q (q (q (w 0x22d476288a30896 0x23d446c888f108a 0x2054747887b11ce 0x19743248eb7138a) (w 0x47419949359c4a 0xc6407a8209060a 0x3d617384970f0e 0x3adc49a87791c4a)) (q (w 0xaa44b149358c92 0x228c52d843d0546 0x51c3fa8eb90356 0x21ec02b805100b2) (w 0x22d431e88ef1d4e 0x239c47a89351d1e 0x296e712865b0c92 0x296c2778ebb11f9))) (q (q (w 0x389252dc649116a 0x296e52d8b4d8cba 0xc1e30c8653060d 0x3bc1898e25195e) (w 0x24d452d877901e2 0x329c3bc49358c92 0x1fd43db8815143e 0x6540d981bb0352)) (q (w 0x2132324c649126a 0x244666484d80b6 0x296e31d88ac926b 0x23a2657c4c91499) (w 0xd545aa4ea78ca6 0x3a9c75cc4ef1d6f 0x389474789570c76 0x311e1628c469d4f)))) (q (q (q (w 0x299275dc65b1c49 0x10cc1cb839f0822 0x3d44df4ac39586 0x8241504ec59c4a) (w 0x3a9c52d4ec7858a 0x358e58a8d629d4f 0x2eea764c0f30625 0x2d347534ecb907e)) (q (w 0x3b3651b84329d4f 0x3a8a48ec91d0e8d 0xc1c1894ea382b6 0x6ec0dc87969d9f) (w 0x3b4e0ca818c9da3 0x14a41ca81a91895 0x5640d98e9c9dab 0x65402881909d3b))) (q (q (w 0x3aac0a88eb49daf 0x3a9c7698eb082a3 0x3b5c22f89be9d6b 0x3a9c75a8eb1032a) (w 0x64404d86a69daf 0x3ac40ca8e93028a 0x3a4e76b8ea71d6a 0x3b02753c1a91015)) (q (w 0x389432f887b12ee 0x22d476987b70562 0x64a758ce9310c6 0x1de47588eb5811e) (w 0x3a4c3bc89c51d26 0x347628ebf1d63 0x34d25a6cb4d1d62 0x6a47614d3588d2)))))) (q (q (q (q (q (w 0x197c45a85f9102a 0x38947498779169a 0x3afc5a6ce250cba 0xdf441d833a9d63) (w 0x3b1241dc7030de6 0x2d367588b4d001a 0x28ba758c2d71ad1 0x29aa75fc20f0156)) (q (w 0x3b0e0048bb30932 0xc52620c0091881 0x2ee430b857718b6 0x3b5e0568baa9d8b) (w 0x5f276cc0550871 0x122c5244edb820e 0x292276ec45902c6 0x1842524c4b7185a))) (q (q (w 0x387a2c0c5810aaa 0x155c2f64c2d8592 0xacc36a4e1f8aaa 0x38d442846d5929a) (w 0x38d615985e290a3 0x3b7e517805709cd 0x399a770cad51b99 0xaa46774ee39cc2)) (q (w 0x19f611e867c99df 0xa42772c3f314d1 0x236c1d1459d8b3a 0x25b2773c4b9096e) (w 0x2e9a774c9a9081e 0x6c43cb4eeb889e 0x6b40da87989ddb 0x3bb677687ba9ddf)))) (q (q (q (w 0x3bc63d981b50fa5 0x1bf23adc2bb0eb5 0xd845224c87990e 0x3bd60da80129de7) (w 0x21d443b8ef310f9 0x5643b44ef38fc2 0xaec3d04ef782aa 0x3bee46983a29df3)) (q (w 0x41a345c68b06f5 0x56453f4efd81da 0x3c064f0801c9dff 0x3bb2781c3550f81) (w 0x6b43f04eed9dde 0x38c46cb4f058f86 0x23c43dc88a5116e 0x229462a88b69b2f))) (q (q (w 0x39d445b4f0791e2 0x3c2614082d49ceb 0x22ba519ca330679 0x91c4c74e579cae) (w 0x136472b498f87ca 0x3c2e3c589cf1e0e 0x17ca786c1c10319 0x88435f4c85990a)) (q (w 0x2c5c13485510e52 0x19c424f848716ea 0x35ec44e4f0f86fa 0x1bec12386af115e) (w 0x3222788c37f16c6 0x1f6c4088c898b76 0x3c4e4028803101e 0xcec0ed80e71e1d))))) (q (q (q (q (w 0x26844f1833d1e16 0x1ac435786fb0f16 0x76e7898ce919d6 0x273c78584d90de9) (w 0x1e2c4f18a708deb 0x29c635786fb0d62 0x3c2e0d2819b0f31 0x1f443e38c890f91)) (q (w 0x65e78981971cf2 0x1362644c2a916e9 0x2043dc4f158276 0x228c31d889a9e2f) (w 0x266c54f842a9e33 0x3ab444a4a9f9396 0x3c6e0d488be9d5b 0x23043d48ca5174d))) (q (q (w 0x22540dd87a49e3b 0xd54652875a9e3f 0x1d6e46088bf0f52 0x3c8617680df0dc5) (w 0x244419d8221056e 0x1ae43478b7506fa 0xd5470b87931236 0x225c44f88930276)) (q (w 0x26945224f239006 0x33b4403835515c6 0x3c9646088a7117e 0xd54793c7351075) (w 0x3cae09d8f2995c6 0x203a796c1a91009 0x38144a54f1b9e36 0x327c601801d00ee)))) (q (q (q (w 0x20940a38ca70d8a 0x209644a889d113e 0x1da44a5c1470319 0x1e2c6a24c9f832a) (w 0x133c37d86fd1336 0x2d941928dcb1466 0x12dc1aa88a30f8e 0x226444984b90976)) (q (w 0x13a444a889d114a 0x109c5238c549c0b 0x291e1f289cb1336 0x302e5328c0b1cb1) (w 0x2a5c6a38b650bd2 0x12dc29b8f2f9c3e 0x196c32985350972 0x6fc3d44f318cbe))) (q (q (w 0xea460d8a9f0892 0x121c5188729000a 0x19c409f813d093e 0x266c3c58c5509ae) (w 0x2dd437d86fd1396 0x10541aa8d470552 0x22e4441882b080a 0x3cc42928523118e)) (q (w 0x12942fc84e907ca 0x4f6329865b1c0a 0x29a45b2841b1815 0x14d425c84b70a6e) (w 0x4f445388ab027f 0x4fa09ec6530cbe 0x196c32988bf119e 0x1fda09ec13d0cbe))))))) (q (q (q (q (q (q (w 0x1cdc48d8c8914ee 0x4fe1548cf518aa 0x2ba400e82c70f4d 0x33a41aa8a711e22) (w 0xea61548805116e 0x2ba400e82c70f61 0x23c41aa8a711e22 0xea467a813f101e)) (q (w 0x387c6a38b650552 0x4fe2748535096e 0x351c39b82a916ed 0x33b4403841515c6) (w 0x148c46388a7117e 0x1294274813d027e 0x4f6329865b1c0a 0x266c0c6812518a9))) (q (q (w 0xea6092818c827f 0xd541d48f2718a9 0x2654267472989d2 0x1ca629b872894e3) (w 0x39d41be872f18a9 0x1f645b289e3064a 0x13a439488df11fa 0x1ca625b84bb0972)) (q (w 0xc943f38a711569 0x22d43e48b650b76 0x29c645588b71162 0x12ec25c84e90e52) (w 0x3dc38b4729896e 0x1bb435586f50676 0x188c31086fb0dfa 0x1fbc1f384cf0262)))) (q (q (q (w 0x1f445b28355064a 0x233c47888af11de 0x12e425d84b70e52 0x196c32985f909d2) (w 0x133c18d8e5881ef 0xd5452287931236 0x22fc78e88c1037e 0x13a407b8525118e)) (q (w 0x4f4329865b1c0a 0x3c4c67a8f2881ef 0x3cac40543e787ca 0xf9427483e716ca) (w 0x278c1928d3a87cf 0x23f43ec881716ca 0x13a41f283e711be 0x26fa1f3c4e914e2))) (q (q (w 0x32c3be80f50046 0x743d8823d054e 0x1dc04680811466 0x76c192841d02c2) (w 0x29a45b28ce906aa 0x203c47888ef0fa2 0x12dc29b83e7119e 0x13a429a84b90976)) (q (w 0x197c32d86530bf2 0x58679288c681eb 0x381409e80f701ea 0x3d632d865309d2) (w 0x2d943e381ad0fc9 0x225444c84bb096e 0x4f60d687ee81ef 0x14d425c84b71e5d))))) (q (q (q (q (w 0x65432f865b0ca6 0xb0462e801c83b7 0x39642ad8cf30636 0x17e42688a651bc2) (w 0x22fc41588831176 0x194c46383550cb6 0x193c72c43e78552 0x351c11a83e70d57)) (q (w 0xe5c20a841b152e 0x194c0ed85231176 0x3d40ca84a50cb6 0x29144b38ef083b7) (w 0x266c1238789003a 0xf941d48c550f82 0x1f9a1d4c355032a 0xea61d487c9035a))) (q (q (w 0x7ec0fa83331cb1 0x65427483a916ca 0xea625c84b70976 0x1f645b281ad0fed) (w 0x12dc25d83a911be 0x1f445b2813c8753 0x12ec25b83a9119e 0x494694801c827b)) (q (w 0x266c3ca8c55147a 0xd542dd8a450f12 0x229c45f88c10eb6 0x13a40ed813d118e) (w 0x3dc0ca865b0ca6 0x33d43e0413d81ea 0x66c3f341db87ca 0x278c0ed83a9900a)))) (q (q (q (w 0x66c3f741db848e 0xb1c00e81db101e 0x387c6a38b650332 0x13a429a84bb096e) (w 0xb1c123801c8333 0xd5409d8d470f82 0x33b44038395082a 0x148c46388a7117e)) (q (w 0x3dc25284e90332 0x6660d087ba81ef 0x65e6a681971e26 0x2d9440581a10f99) (w 0x58425d84b7032e 0x13a407a813d01ee 0x1f0207ac65b0ca6 0x3de1f2813106b6))) (q (q (w 0xb243e38de119cd 0x224c4bb8f1f0372 0xaa43298529114a 0x58650c84d0827b) (w 0x1bba0cbc4e9049d 0x2ff43d841db86aa 0x740ed877b0376 0x4940a381451846)) (q (w 0x6540c8818d00ee 0x76c35584d083b7 0xe5c2928197032a 0x148c20a839f152e) (w 0x1f620cbc4a50a52 0xc8c19088fd0982 0x3c1c19b85a70b8e 0x246c4cd87950702)))))) (q (q (q (q (q (w 0x1d1c39d8351069e 0x2124478852d1332 0x2ff450f89a687cf 0x6e43dc87d9194e) (w 0xf941f381950376 0x4f40cb88f1116e 0x2a5c6a382a9046a 0x149432d84e90bbe)) (q (w 0x148c20a8405073e 0x194c07a84a50a52 0x6340a28824827b 0x3c7c0dc87c717fa) (w 0x1e444c1852d032a 0x14a445283551c2e 0x127c2e089c2832f 0x19cc110883d11a2))) (q (q (w 0x2c5c2678a451b1e 0xf9426b897706aa 0x1cec4cd87471236 0x14d6296873d0f16) (w 0x5822e0c3551cad 0x315429a81250c82 0x14b439d899b0a52 0x26c0df80ce8b8f)) (q (w 0xaec154801d0f62 0x171c47589770566 0x14b439e878b0b82 0x308c5fe87088b8f) (w 0x1dc0a28a8d193e 0x6540ed8191031a 0x14ac523873a83b7 0xf940ed8e070896)))) (q (q (q (w 0x2d043c841db832a 0x22c42e0844b0d57 0x2ff450f877a8deb 0x6e43d887d1194e) (w 0x65437a81db0376 0x5c40c941db8b8e 0x14ac03b873b148e 0x23dc1f2844b151a)) (q (w 0x65c0ed88f1116e 0x196c2fc84e9027a 0x107420a83970a4a 0x3d425285290a46) (w 0x3ab44bb413d8ca6 0x5c629488a51126 0x93c7048de11da9 0x6a41f341978552))) (q (q (w 0x23c445b881707ca 0x351c1548171032e 0x101432d84e90bbe 0x12942948523082a) (w 0x5c609e865301ea 0x65e4528ead1e45 0x3c3a0edceb90a69 0x3c541aa833d01c2)) (q (w 0x203c41c813b1222 0x1a3c4cd878b03b6 0x1cec39e891b0d72 0x29120edc52d0e8e) (w 0x6a4408844b0d56 0x2674295424f86aa 0x107622583e795c6 0x1bd40ed824f1e35))))) (q (q (q (q (w 0xf9420e41db8a52 0x23c445b88f7102e 0x4f40b8819703b6 0x196c32985f909d2) (w 0x204207ac0f50a52 0x302a09ec8b11ace 0x12e429b8a590ca6 0x29a420d84b716ca)) (q (w 0x1e4a0b8c65f10e2 0xc940b88ef3157e 0x21ec3e18f050fc2 0x12e425d84b716ca) (w 0x21f4438865b09d2 0x5020b8c65f0ca6 0x11346a98af900f2 0x1e474587a080f3))) (q (q (w 0x3940b0883110e6 0x272c4cd84db024a 0x13a42968b890e76 0xf94433881d094a) (w 0x21d40b8886d0302 0x296432d865302d2 0x207a03cc65f10e2 0x6340c58bfd028a)) (q (w 0x65474481bb0f42 0x14cc0df8ef881cb 0x1cec43b813f0896 0xe5c072852d00f2) (w 0x5c4292852310da 0x21d443584a509d2 0x3d443e88690cb6 0xe0203cc65f0ca6)))) (q (q (q (w 0x1f841928af50e5e 0x2d9443d87c31e0a 0x39643884b90976 0x4fe2578547062d) (w 0x38620a0c2c10039 0xe0418d813f1062 0x2e243a3847f1236 0x39443681a90a5a)) (q (w 0x2a5c6a383dd0552 0xf944388a5909d2 0x21a432d887510d6 0x3d43ff865310fa) (w 0x2bd2072c65f00f2 0x21d43f08ef3134a 0x19f4151416190fa 0x7403b873b0552))) (q (q (w 0x2b3c5468c450a66 0x88c43681a90896 0x39443b85bb02c2 0x21c427480790ffe) (w 0x21ac1f2865310fa 0x3d4434865b10ea 0x251447740798cbe 0x3d612380f681cb)) (q (w 0x58612383551b59 0x14ba0b8c2471b59 0x65e22680831832 0x3b443e581b50f51) (w 0x23bc6ec8d6083b7 0x1ee41588d96849f 0x229a1eec3351906 0x1abc6bd441b9e5a)))))))))) (q (q (q (q (q (q (w 0x2ba220ec01d0df6 0x20da292c44d1326 0x23400e452b882a 0x29144d28c548a67) (w 0x14de60288108a6b 0x6622e3cc290039 0x395446d41998336 0x1aae73888c08cfb)) (q (w 0x22c237aca1f1cc1 0x23aa38bc8930896 0xf94547413d827a 0x229c6bd88068e53) (w 0x6a45548ae28eb7 0xd4c31d87f48efb 0xd4c41d479193ca 0x4c41a987c0904b))) (q (q (w 0x1fa40cd8806906f 0x6a448a49459d56 0xb1c152499d9bda 0x1e4619a8790934b) (w 0x1e5a4e1c12d1a91 0x6b40d887bf1dfe 0x3a4453f8eee9467 0x60451987bb0ee2)) (q (w 0x1ef40d687da8ee3 0x64404a8eec9467 0x28ca3b8c9bb0ee2 0x66c3fb41998332) (w 0x1ffc59682ee9467 0xbbe435887d0fc2 0x1a0251ec9951a09 0x135c62a804100fa)))) (q (q (q (w 0x1cec4e5899b084e 0x1f61f2844d0a5e 0x2e6a340c21316e1 0x29e2523c2c90596) (w 0x7542554a71842a 0x29fe0a48a1894ef 0x23aa546cca70f7d 0xddc5284a9f8896)) (q (w 0x1e544c1876b188a 0x15e21bbc44b0ec2 0x2a7a109c3bd0426 0x2a7e215842907ca) (w 0x2912355c6ab118d 0x5240c94a3d947a 0x2be612d81e29553 0x2cb61cf83a10a45))) (q (q (w 0xa4a5a0c1a515d1 0x1e6a5b8c2b31c02 0x20525bbc7db0362 0x203a5cdc8c50352) (w 0x24140c94c0598a2 0x164c2f64905831a 0x2dde7858b769817 0x288a60cce2b1029)) (q (w 0x2ea418c831b05ae 0x8c45f54a238422 0x20c151801c9847 0xac18b4c5180ee) (w 0x2ed61f28bb49913 0x21a443a8a950fc1 0x2040c34a9590d6 0x179413a8b30993f))))) (q (q (q (q (w 0x11741e04d298bce 0x195c47d4d3b9352 0x13c42808d499166 0x358632c88fa9a9b) (w 0x1d2a6b3c06102ed 0x6440c680f100a2 0x381646b82229b2f 0x23ec703c65910f1)) (q (w 0xa546d084289c57 0x133a6d0c9291396 0x7272ac95b1216 0x39c618d8e579752) (w 0x22cc43c89e7163d 0x21e273ac6570cb2 0x3aae4598e918cca 0xd84768cd6113cd))) (q (q (w 0x39c41be4ed58fe6 0x33c414a4e719a0a 0x3bbe0ff821110c2 0x22846788d830851) (w 0x28046a0857b1dde 0x1bec38089291396 0x1ed415d8cc31142 0x3bce33088b29987)) (q (w 0x317419d88ed0262 0x143c18d82d710f2 0x262c0ff83170632 0x28c05488610e96) (w 0x21044468077015a 0x6541bf86fb0dda 0x70415887f31daa 0x2a46cb88611ba6)))) (q (q (q (w 0x242455080ad013a 0x12e4712855b11ae 0x15cc2d585ee9df3 0x2fec2da897a8b57) (w 0x16ac4798cc3003a 0x3be471282390462 0x6425fdc4b9062e 0x21840e3898b00ee)) (q (w 0x38940ff82111dde 0x3982661cef90972 0xcca777c1c717fe 0x3bbc18b82fb17f6) (w 0x1bec4948cc30632 0x12ec3ea83250702 0x30ba5fdc4b911f2 0x6343da87f3028a))) (q (q (w 0x6540da81ad0322 0x2fee25d87d517f6 0x1ddc17d858b17e1 0x2ea425d83190b56) (w 0xac4479801d0422 0x12e471288d70576 0x305447945ab8552 0x12bc15984b10a8e)) (q (w 0x259c7778d9710c2 0x16ac3da81c71642 0x16ae25c88d70552 0x398450f89bb13cd) (w 0x8447334c15838e 0x3102661c00917fe 0x330c3a58e3302ba 0x38940c8818d00a2)))))) (q (q (w 0x12e42d58bfb182a 0x30540e08ed4982b 0x81a2d5c5ab17f6 0x1b2c3bb8cbf0432) (w 0x7fc34283170632 0x61414a8293008a 0x42408586af1252 0xac41c08d110df6)) (w 0x5fdc1a500fe 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4036862325767564787853464871448045751810342926),(1,36271648864107700828045351),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(14,1425454),(24,125359426347153),(29,75262938014921055301386375),(33,747805852612901954708832616486),(53,71334740861516989502693515),(60,133605495619790),(61,940939013525403965817992208413),(62,1193221912967721508610925180425908607009390609),(96,176478126473248),(114,136355147202666),(116,8117414157133615882380),(122,309517351981630540618521763869),(123,309517351981630540618521722909),(144,309519165923789295375412863002),(145,6789217058629136621704),(154,122407096840658888262115334),(158,7018308004812538888719964559761467),(159,136355079930040),(160,132503030833198),(168,6899793937529641377825),(176,37782879822005744863281169),(177,1026944424327389391),(184,32341680530503392922173457),(185,62871116281940435107168392),(197,716158662683533451),(203,29319845682389375690997777),(204,86871888822305),(207,8633913992795529773222),(209,616566985867709923647262515232),(213,279806791223248854758038175773),(219,2271877479334687806636249575604240),(231,1026944424863801489),(237,123155504037921),(238,5821333838919515698717910129434638),(239,194621209362531),(240,91819019944070),(241,94018043199622),(242,98416089710726),(243,124804368777350),(244,36573953943844320935542831),(246,14905419600110310195234),(247,99515601338502),(254,16242262243),(258,1324083581899038726),(259,1324114368224616454),(265,127008761045127),(267,1035923583082487942),(269,747786512751789650465547075598),(273,125359426871453),(274,16616688727486171559200521059907477510),(278,126455515504777),(279,74962256293718159898493070),(285,128103306305670),(293,17780452848009533727295386665674227718),(294,9187564032779745624237),(295,337598991677406690229001257338119525982234),(296,10994736881380184383498),(304,1053944579064430763),(305,1053937981860438154),(306,1053944578930204810),(312,981871590654828571),(327,129357276573792385525563407),(332,828760199850746027),(350,932325396946477102),(360,131953275027600),(361,1058442130840871051),(365,1378164161628233746),(372,1089973376486105234),(375,41875103893079899000691297442077204512),(377,4427745561524495081490),(379,114859759342606276786298912),(387,9150679559528296947890),(389,1121523863249158325),(420,842269348727054478),(427,136904835916003),(440,138551150198940),(441,9335151509361906786461),(443,898782251622495135889449672765),(457,932332544577454225),(458,123155906691105),(460,1008923428546789520),(468,981871590655082529),(470,1468216364308684806),(471,1837524727892598790),(473,127007486189734),(477,127558852665479),(480,16711975116),(486,1558361475654434842),(487,113813011112078),(488,1117015867118993560),(490,109412682498185),(493,435805674616520401644369838214),(494,5111746641952664380945541043281967),(496,932341339932188702),(499,29319845736435871566487583),(501,2535581007247792759327057645002784),(502,262473514573395310948597170186),(503,12175328519691929477130),(509,76171182131349388753494155),(510,113263389532298),(517,307042076882487431396084695084),(525,1008926173902356513),(526,97022716900882642953830431),(536,8117553796213210562703),(559,8486285988213157945478),(560,9298244509316563935374),(561,1026937277300465809),(566,1026944424327389329),(568,1085492869623087313),(569,8892141388779454971934),(578,8892393620597372199057),(579,1522279351851835410),(597,465519862336850895076083253388),(609,9187564041576979857568),(610,8892357587952867737753),(611,136904500150425),(612,133055538421906),(615,1441220604195176480),(618,76171514199765411257778348),(624,1085495067303846033),(641,1026944424931451080),(642,126455783997574),(643,1139534415481405600),(645,1139536064883155144),(646,1026942225773822109),(647,12550717587),(650,626471413208890032881357258924),(651,8301994203254759858316),(653,75264524628598619060306077),(655,1139536064882999453),(656,2744641),(658,29319845682366284873023505),(659,1585329197751205905),(661,132505983885488),(665,95662813470735),(666,309519165923766794971609792538),(667,8855491084563197567006),(671,9334975834338937225364),(673,15705358563),(674,16242229475),(675,136355079839911),(693,1135039612953878729),(704,623996742093032377856596467912),(705,7627077364375599745628965194629160),(706,13282196222757367775272),(708,1085494517279621265),(714,1080992019110232232),(715,623996742093032377854448730280),(716,1117024664621220008),(718,91277921253052160548397094),(725,133056007757938),(728,130305752514731),(730,16242204843),(736,940906974040123966614305194043),(737,2974049),(738,1058442681200550027),(739,11946483758),(747,1135039063399415980),(748,1080994218401956011),(749,1135037413930541228),(750,1932106369059119136),(752,34155991763780352463994912),(773,134702658117778),(775,134704335896755),(776,9298244509318241714379),(781,616566985867709923647262523424),(786,584376614251204040031361687691),(787,76473745663680668939780263),(792,1135043461982863572),(793,136355885498548),(794,138554908754100),(795,132506722082992),(799,224308426063974),(804,1117024664419352673),(826,9335174030106943537182),(829,14351864145614343323654),(830,16644882661),(831,14499438098204019736582),(832,1040428282691068039),(833,14315123789751604543522),(834,14942159955973048975366),(835,15089733908562725388294),(836,15089887040847405711394),(837,202863922315312),(838,3514655),(839,3547451),(840,309519165923766794971811274812),(843,3318025),(844,3481873),(845,3547409),(847,3318039),(849,3449113),(850,3547417),(851,85771571437601),(853,9298240005718076661856),(854,3547421),(855,3383583),(859,74957828291418468139728920),(860,3547423),(861,14499591230488700059682),(862,14647165183078376472610),(863,14794739135668052885538),(864,215512333041766),(865,222109402808422),(866,788217906391629963),(867,3186983),(870,3350823),(871,3186987),(872,3219755),(873,193520556703769),(874,4169216388078565064718),(877,3481903),(879,3547439),(880,9187564044322335940742),(881,34458075442046894512341010),(884,1085463728873529489),(886,3383611),(887,32340979549718945017839630),(888,32644945066126123295170586),(890,87971601817745),(892,80273610948675),(898,4169432579003828797472),(899,3187043),(900,131953073455153),(901,3219811),(902,14647165200672710262850),(903,14942313105852063088706),(904,15052993570294320398402),(906,1445724207648178236),(907,8855419053355559501905),(908,73751411801025943633633427),(910,3023183),(912,3481935),(913,2974031),(915,3187027),(916,109412398870107956041179215),(917,80273610948709),(919,2842945),(920,264946977058585738679398121486),(922,3514715),(924,711649014735487006),(927,235851754373152),(929,3023201),(930,1558330689396105298),(932,1035908187906162790),(933,1089951383434608754),(934,797232803033186448),(935,16308961461),(936,3383655),(938,1585329197751590944),(941,5801323809674264364125649811922976),(942,2973999),(943,32342381650910976496189482),(948,1080944184179867760),(950,8265127720761850642528),(951,4169450606595873783822),(952,68008977156269820473442337),(955,136351858401432),(956,1116972981198831736),(957,1053922586415644778),(958,3579082731498116702239),(959,436892596644823057),(960,3449209),(961,1026942225236975816),(962,11585118278274758623261),(963,16308961427),(965,3416445),(966,1418702609883955260),(968,1117019161894559803),(970,3383659),(974,9298212975316300472413),(975,4169450602747650113553),(991,684627416971264024),(992,27808651491857247890653210),(1006,11946549383),(1007,1139543211507310793),(1021,1026919683100868776),(1022,1945599024791339022),(1036,127558852821199),(1037,1121528813870399695),(1039,837749804301860922),(1040,1441184320109936669),(1042,1927573078255312922),(1044,981864992377716826),(1046,1008886590141939808),(1048,623997044324487282064988283088),(1049,7822338331537795268742),(1051,3394610777814538207261),(1053,1927573629823090714),(1055,126457998590099),(1057,4169450593402606714912),(1059,133053390569618),(1061,1135006073687965820),(1062,114363102224523),(1064,1117024664487215302),(1065,72846340947973834312122568),(1066,1121528813870399686),(1067,13355924648406880313355),(1068,127007485812883),(1069,1121523315976560841),(1070,127008761307271),(1071,9298280542513306992820),(1074,4169432588351288246304),(1151,13429788191944845393964),(1152,15089945614031377539106),(1153,12322934001327489499206),(1154,8264929562378313613464),(1155,136355549855856),(1156,127008895525006),(1157,2629919),(1158,1418702609883824188),(1159,157783945510944),(1160,10551947470165694996502),(1161,126454038732824),(1162,136354878718048),(1163,1058459725644046478),(1164,932357836364963985),(1165,3547457),(1166,194075681030176),(1167,157783677075488),(1168,8264979067335235330075),(1169,1117015867118985368),(1170,133606435250377),(1171,15302492313),(1172,3383599),(1173,193520556703775),(1174,8486484160886587252763),(1175,2535581004225145997741678519263246),(1176,8855473062466563088465),(1177,8855148803293056737310),(1178,1085463728873414795),(1179,720663361889640587),(1180,126458870571104),(1181,2213825487468602114080),(1182,166579770097696),(1183,34458075464564892649193490),(1184,4169432588349073522705),(1185,1026937277166174350),(1186,123155906789409),(1187,3481963),(1188,1058448728514674830),(1189,87971601817739),(1190,1441214006924009504),(1191,8855419025868775497821),(1192,2482463),(1193,1080949679992578107),(1194,96722109052197495193927712),(1195,136354878406714),(1196,1585329197751148561),(1197,10551947470165694996494),(1198,10551974509357457203214),(1199,11142315338119512449038),(1200,2312459644815663563120083462258719),(1201,3579082725449796026397),(1202,1013423728900579470),(1203,123706803478673),(1204,282270278151781429998077952006),(1205,125359158288584),(1206,8634116677870720508108),(1207,1441220604195176496),(1208,109962371203209),(1209,1364608281359892494),(1210,1445688469694529562),(1211,4612122917622981722144),(1212,14508844000472858901004302),(1213,127558852821167),(1214,2213825479221526577166),(1215,3121505),(1216,11621863147636018077725),(1217,3514721),(1218,2892097),(1219,1445708812874547232),(1220,125359426871515),(1221,2213825487468333629454),(1222,3579028681705249832974),(1223,264946674421302480245042307086),(1224,31738103154494604124217358),(1225,1292586425543950368),(1226,3121473),(1227,1932159145617358880),(1228,436899745416740896),(1229,3383643),(1230,1117019166458757153),(1231,4612122917623048831008),(1232,3416379),(1233,2580767),(1234,1085463728604979342),(1235,1134987379708313724),(1236,127007553347786),(1237,1139536065151606984),(1238,8043496567099238236206),(1239,8264857495984155508782),(1240,1414221546486456346),(1241,15503605935),(1242,103915594293390),(1243,16711565465),(1244,14315123807345938333762),(1245,102815075917971),(1246,1589797059895279630),(1247,9799024774),(1248,1058448728581857449),(1249,264946977058585738679398146065),(1250,96217939001483),(1251,102816082550923),(1252,113811198828698),(1253,3383631),(1254,2892111),(1255,3416411),(1256,9298280537558256320614),(1257,127007553347726),(1258,24181431311140196295327758),(1259,24181431293125797785845777),(1260,62871780463815627174445190),(1261,564568667813843078033297686688),(1262,1507367),(1263,127558852591791),(1264,127005338452110),(1265,138548934582331),(1266,1035930179346415677),(1267,1089973374874959933),(1268,2066251526631850164238),(1269,68725986754589),(1270,842269899086741643),(1271,932347939015483531),(1272,1085495067303862445),(1273,2170465435547780508135207559380998),(1274,138553901154425),(1275,8486340030308973068315),(1276,16711983288),(1277,12550865043),(1278,16174882992),(1279,8855446075509857976462),(1280,3481969),(1281,1135030266030686301),(1282,1080987070167130256),(1283,1040445877024571527),(1284,6369275849254661976053983750774815),(1285,1441182670238515217),(1286,2066251534878657216526),(1287,96218677321870),(1288,70730204160228680669446282),(1289,8634058125027579117706),(1290,34156139382775536758947882),(1291,76171219020309195453202601),(1292,87421711761561),(1293,833263249520951440),(1294,1058460275534078091),(1295,87971601817747),(1296,1135037413930401964),(1297,8523183924977911201818),(1298,2089335797133173826439968242941962),(1299,23879015370781403396653070),(1300,132506990542897),(1301,11142315338119445266446),(1302,2213825487468602064910),(1303,8633913992245169733770),(1304,34458075586179676921987090),(1305,1134992876326101023),(1306,9150422825756194070571),(1307,1085492868750647503),(1308,936862535503716487),(1309,113810192195719),(1310,37783101309053561758670880),(1311,3416427),(1312,1950091627960090666),(1313,131951059410991),(1314,14020088508102268911676),(1315,8892168412026620747834),(1316,1026944423991804051),(1317,126457931743375),(1318,126457931743366),(1319,125359426756812),(1320,13577366650333239574576),(1321,127007486197902),(1322,14094229639),(1323,125359158345932),(1324,15302631633),(1325,126458467917914),(1326,936862535503896711),(1327,132505044336841),(1328,792729752087675019),(1329,1080963428250878096),(1330,74962293209726508034818248),(1331,134705476894920),(1332,15302664396),(1333,14094557319),(1334,1013430876397363357),(1335,136904500322508),(1336,133606166454407),(1337,417831),(1338,2351385),(1339,37222197420689303460929253647274082444),(1340,16308986022),(1341,123709823721632),(1342,1950091627960090650),(1343,102815008792729),(1344,13577312604388663763017),(1345,1720521),(1346,264946977058585753522872246294),(1347,18136064199188913963876366),(1348,1292566082363932698),(1349,1441220603993653277),(1350,48060594291948071934803992),(1351,13356005721448725102666),(1352,1121528813870252208),(1353,1026944424126046361),(1354,38884340952089902338576044580126580750),(1355,76171219020335037466517712),(1356,1085495067773632685),(1357,3579028655864109285398),(1358,3579028655864109285390),(1359,827016490425324027076103684110),(1360,15503868111),(1361,12765709902292852490266),(1362,62871780463815627778539664),(1363,114363102093451),(1364,102815008792718),(1365,3579082731498653351962),(1366,96217938993297),(1367,3579028681705518579744),(1368,13577312604388730871887),(1369,37782510941179011878223904),(1370,14020088505352482938909),(1371,132506655146153),(1372,1585320400450560032),(1373,130872714015405558066536474),(1374,37782916774041237999452192),(1375,1950127361886519325),(1376,125358218264711),(1377,614091105900292572028834799814),(1378,114363102478471),(1379,9298244509318241714380),(1380,1121528813870244045),(1381,1058460275534569670),(1382,123709823778849),(1383,34156139337732942140399648),(1384,11843372707404541722672),(1385,11879653542),(1386,127008761127081),(1387,136904701657257),(1388,1445681871819456526),(1389,14020088512500382269497),(1390,936862535235461255),(1391,94904624852840169098043423),(1392,1080992019110232231),(1393,12765561280205473407007),(1394,3579082724901046706193),(1395,1121528814205984976),(1396,10551893412126692425745),(1397,1292583126337929242),(1398,15089999657227509891106),(1399,4612172457219889520669),(1400,175933739204640),(1401,37783101295536165739692064),(1402,104576695564619044209549341),(1403,15503868039),(1404,842269349062525062),(1405,123708816728209),(1406,194067560792096),(1407,8117414157133615824923),(1408,282280554205720108030715330578),(1409,126454441336862),(1410,24181431311140196295327761),(1411,981886983818403975),(1412,34155069322960886986653713),(1413,123615100291544634567647238),(1414,1589839391898402848),(1415,4612208486017445355549),(1416,1441220603993825312),(1417,9298244509318174605513),(1418,1441220608355901472),(1419,14020966716625668972576),(1420,2213861508018545573910),(1421,34156139369251542462447686),(1422,792729753094414482),(1423,55613945279942773631615007),(1424,87971601719431),(1425,37782916796570231252451357),(1426,113811266068615),(1427,13577366650333239771216),(1428,4612203982417885093917),(1429,14020088509201847386163),(1430,1135033015212941530),(1431,544757697290793403921059741836),(1432,297137347494716228791800496162),(1433,1720391),(1434,14094033031),(1435,209463475404832),(1436,7383693401798483610300883088785451),(1437,436899745416740893),(1438,4612208489316651335712),(1439,127558852821031),(1440,1288072926217846801),(1441,264946674421302474197661204494),(1442,34156102444244244965670944),(1443,60148007565958772289036320),(1444,1441205211099496473),(1445,132506655146185),(1446,1117019161760940129),(1447,136904701657289),(1448,176486448111648),(1449,15503999111),(1450,4612231007314788188192),(1451,127008761258150),(1452,436899195593818141),(1453,12349300883),(1454,8892357587952868163744),(1455,1085492869623152800),(1456,14315123789751940145186),(1457,4611951757196500664346),(1458,1026944424931295389),(1459,133056410632327),(1460,139104932921525),(1461,1441184319908610073),(1462,14905419600110645796898),(1463,3579078222949680152605),(1464,747778050270980265728945807402),(1465,1441253593973219360),(1466,1441220604195110944),(1467,86871888756769),(1468,10883876259756947619846),(1469,37782510941179011878215697),(1470,1085463729074946190),(1471,932356186829086859),(1472,1622099),(1473,34458075581661781965504552),(1474,1013397337870123150),(1475,1589821252104241226),(1476,3579082731498653696032),(1477,3579028681705518268430),(1478,8117409665079062012051),(1479,1085497266528559277),(1480,94905289007702009469853725),(1481,10551947455322220896270),(1482,114363102011527),(1483,8412701701392563749003),(1484,1657454962584191024),(1485,1117015863494377505),(1486,2213875027614258954266),(1487,8633913992245169840270),(1488,1035948324644085894),(1489,16616688737389691836617105506075492358),(1490,9150593983438124425377),(1491,37783101309046964621672465),(1492,15503655087),(1493,788210208669253766),(1494,981868288160776225),(1495,1008926719497068587),(1496,1441184319573041169),(1497,14295883911),(1498,267427390608980068933149515790),(1499,4612122900030191558685),(1500,127008761307302),(1501,8929260061855977717894),(1502,13289087122),(1503,15369437304),(1504,72543814313632103021019278),(1505,15369625702),(1506,125358487232654),(1507,936862535705018507),(1508,1630414672719790122),(1509,127558852665510),(1510,8929260061855977717903),(1511,127008760782983),(1512,11806479189566281744401),(1513,1089999768187879590),(1514,1121528813870399654),(1515,1040445877024710791),(1516,1121528814205796553),(1517,927828394320977935),(1518,13577312602188029493265),(1519,4169401053257889218574),(1520,102815075917981),(1521,1914091971288039472),(1522,8855274911783164182555),(1523,1585335794820972573),(1524,12322934001327489499150),(1525,1089970077414260850),(1526,1089973376150290567),(1527,96218006151303),(1528,8412526042313250930856),(1529,810742502202261534),(1530,623997044324487282614945054891),(1531,102815008710798),(1532,815247750492995727),(1533,2765602773210216745720988602969546208137388049),(1534,87421443252359),(1535,91270203826323),(1536,6862977020473640075402),(1537,1080977169931051089),(1538,8634058098081557733406),(1539,8264857502583775559738),(1540,115462546514055),(1541,1121528814205796521),(1542,1013411633064902808),(1543,6826106047575243325584),(1544,7748560344300135768202),(1545,9150625515233055670424),(1547,8265123232005697019962),(1548,5111781306086415294320222111416352),(1549,12322906976431257542726),(1550,12322906976431257542670),(1551,8301958174457740894356),(1552,1094501167113855110),(1553,8929057396574412701810),(1554,73146911921158291570516114),(1555,96217939001479),(1556,11946811527),(1557,1121523315976560825),(1558,72845455256518530608226440),(1559,87420973490319),(1560,564566853982301698837080866956),(1561,109412078534791),(1562,62266099893248066233385094),(1563,1040455770549117063),(1564,127558852501670),(1565,1062978720112394410),(1566,9187577558973266985127),(1567,623997044361407791257462669479),(1568,133055537864839),(1569,932325396946477086),(1570,12987016787981905813536),(1571,132502896582795),(1572,1053944579802652841),(1573,8892141388778314014750),(1574,9298244509318174744777),(1575,1121528814205984944),(1576,792726998207307791),(1577,9335174027362191507637),(1578,12765628834750780792858),(1579,1139547611097571556),(1580,1085492868750647441),(1581,16108036281),(1582,18943669410322359421730862438394748962),(1583,1121528812594897041),(1584,13355929156955920621615),(1585,9298140884736309698590),(1586,8043694749126906568850),(1587,1013423729169260689),(1588,1117024664621293736),(1589,8929260072851899613364),(1590,986380138286637190),(1591,9298212923638247186507),(1592,134702523916454),(1593,96768768655499),(1594,15101141145),(1595,129203220398110),(1596,129203220455454),(1597,102815008669830),(1598,37782510941179011878223901),(1599,4612208486565456117789),(1600,235851754471456),(1601,9298086833846011830353),(1602,72846414644858892733243558),(1603,11843372707404541820988),(1604,13356171399),(1605,9039994569494434668686),(1606,126457662718035),(1607,73148498426729669305155752),(1608,16175112368),(1609,1548469),(1610,309519165923789313519502458912),(1611,16308813971),(1612,792729752087707787),(1613,9150666051479267508390),(1614,101165808476307),(1615,10551893412126692392977),(1616,673463562802440916150167601159),(1617,101166815002762),(1618,8265069165717538734161),(1619,87421711687819),(1620,16712007861),(1621,564555066033151200969620537478),(1622,932346289680801930),(1623,8929260079450311245958),(1624,12765628834200420999194),(1625,13355924648408021327914),(1626,9298244509318241714317),(1627,1058442681200779430),(1628,62871780364736984255660168),(1629,8486204904174586142811),(1630,124806650757288),(1631,1026923531391565992),(1632,1026919682631073959),(1634,9150566931049000927325),(1635,2515266397298923014271456770277404),(1636,73148498525821505893679250),(1637,1012654900665982928595003260938),(1638,1085463728873414798),(1639,842272647530389658),(1640,6936818042713054355603),(1641,16308986040),(1642,8412557571908487667847),(1643,18777373921608059924081185396179214370),(1644,16242204859),(1645,12349202567),(1646,842272647530389643),(1647,1040456870799016108),(1648,133601266843678),(1649,86869069873182),(1650,1026919682631098536),(1651,927840490828922958),(1652,981870484633411611),(1653,86446239585456102966550542),(1654,8265123242997524987979),(1655,96218407903275),(1656,8929151952371149299727),(1657,1008905284121591904),(1658,711654509138894875),(1659,225322920576877649162462814222),(1660,810742502202146832),(1661,1035926881885814886),(1662,225322920576877649162462814225),(1663,1085495067438088337),(1664,12322780866295170981919),(1665,3367548648892260790728930442054176270729756678),(1666,1441214007192444960),(1667,1621361843598065703),(1668,8265069139324829949967),(1669,23878056036510077672480790),(1670,138555110105330),(1671,41875225666782005104206695762565955729),(1672,252227419736555537),(1673,75264155693717694021492940),(1674,86441553675605619815735313),(1675,264946673646399610962649014289),(1676,122408351372412926619615298),(1677,123315045737123898500644930),(1678,91284746525813397331984424),(1679,1585329197751541792),(1680,117579178250336761234669608),(1681,50180425894263872336332128754988285986),(1682,5276039047450007519264),(1683,1040445877024596103),(1684,500915584819723041118006952914951292125218),(1685,842269899086766219),(1686,106390084321065885076029457),(1687,932341891634380939),(1688,623997044361407791257462661287),(1689,986402681496125579),(1690,1085487920612253835),(1691,117570471193471488694116358),(1692,1121530463808970936),(1693,9187519005579498045585),(1694,1085495068646047889),(1695,1026944420635943057),(1696,1657386792259280913),(1697,96218677100593),(1698,7708172341677700124820318760296474),(1699,132505983910064),(1700,133049229394010),(1701,11584825526706189361181),(1702,1089933788496764957),(1703,3579078221850168655901),(1704,9298276025712023183453),(1705,12322861933837510909966),(1706,9335137999114659856584),(1707,76473745672688417816322255),(1708,1360184397399375886),(1709,122406174417886809864421391),(1710,1139543212648169648),(1711,1085491220019667089),(1712,133053457334386),(1713,3568289393054962089273142158938154826444587040),(1714,63145348290970494991996903881989120026),(1715,66496823744058005491163275),(1716,11585037196439035723823),(1717,6368958896100940945220405467365416),(1718,127008761045097),(1719,936862535503831185),(1720,1067478468093370536),(1721,131957033582760),(1722,9335174029561080225960),(1723,13577348635934797013040),(1724,15503581241),(1725,86441553765684210439553055),(1726,12349464745),(1727,13577312604388663779376),(1728,11142306355109513519118),(1729,127558852329543),(1730,14206428078128464511811598),(1731,96768164479022),(1732,2213820981119524413454),(1733,932341341543014539),(1734,66497856824778177679360139),(1735,14020088509750865256508),(1736,1121528813870096557),(1737,932341341542989959),(1738,1002758937318736161087940681743),(1739,8929174479168399786098),(1740,833262149673730190),(1741,1121528812259319953),(1742,788225053955334286),(1743,842269349196734606),(1744,1022608598670017849016742961166),(1745,10551893420373096783894),(1746,96218610016398),(1747,16644874355),(1748,8892357563211104788625),(1749,16617195810009183742623961019127652358),(1750,2914855805465093472273),(1751,101164868780166),(1752,1035908187906162803),(1753,126458870521952),(1754,264946674384368444856428871694),(1755,34156139369260889183739936),(1756,104576695564622343550132250),(1757,9298140877039728304144),(1758,8265136755452319170704),(1759,1135039057962598461),(1760,34155733486838174024327200),(1761,123314123386407213708361757),(1762,309517351944682983435171766286),(1763,616566985867709923647262294045),(1764,37782510941178462122401809),(1765,8043708243427744768027),(1766,15503655081),(1767,11807276320653012369422),(1768,136349106462736),(1769,136355683368976),(1770,981886983952621703),(1771,32342123247850964247633937),(1772,9150639005139001606187),(1773,136355683876942),(1774,4612231007314721079328),(1775,166029410197518),(1776,16308936857),(1777,14905784418068741873698),(1778,136354475171936),(1779,1053967118582825098),(1780,136355213721630),(1781,8855491110951476633678),(1782,136354878177310),(1783,1080962878159519856),(1784,539769061058762446553242501160),(1785,5111711970866114490478215791067284),(1786,9187573055923462537397),(1787,9335174030110903369933),(1788,1026919682966642856),(1789,9150639005135377129515),(1790,6369300612288459074867893543829551),(1791,8855491099955487432747),(1792,7600896314764337471503),(1793,128658296430698),(1794,1089994819714130034),(1795,139104462192698),(1796,86871619936289),(1797,981883686357368922),(1798,9298275991627162722397),(1799,9298239962829606887517),(1800,46528334586882875688620297865438298118),(1801,9298240005716868702286),(1802,8855139800492855271457),(1803,940910601039015841510602686524),(1804,126457931743416),(1805,9298140900131283918875),(1806,92369178402950),(1807,16175112400),(1808,1117015866649149592),(1809,16242229369),(1810,16644980966),(1811,8117553796212875042955),(1812,8929151952371149709393),(1813,133049229393978),(1814,136355684155504),(1815,1117024664487215311),(1816,9298212957725321977899),(1817,1089998115900113034),(1818,1657386792527921199),(1819,136355548913776),(1820,131956831314032),(1821,133057014972528),(1822,133056343687246),(1823,138553901154419),(1824,5801308950768048777592174132060182),(1825,1040456872476926094),(1826,72846414748459278496555184),(1827,8043618171433854951451),(1828,111527207249060129654824974),(1829,279805884750195533073965260814),(1830,76171514204273412018733236),(1831,1035937327380496551),(1832,111225787599529899735777297),(1833,14508844018487257410519054),(1834,37782289436121743336136718),(1835,15503654958),(1836,12349341855),(1837,1094475875259506845),(1838,986376289995858059),(1839,127005942235274),(1840,87971601727633),(1841,136354878668890),(1842,1040456872140988555),(1844,120407261962387),(1845,9150512881256066572303),(1846,113810125045899),(1847,136354878062608),(1848,1441278881935360032),(1849,1040432679731060874),(1850,626470806679593547506395643935),(1851,8043618171438351753274),(1852,8855148809893817745441),(1853,8929264564356496326770),(1854,8486484144393913065499),(1855,102816350814342),(1856,9150666051479267565736),(1857,584378731421040985658298343599),(1858,8929264565454665670813),(1859,1360149213027319846),(1860,837753100084658209),(1861,87421711761553),(1862,1035930730310557830),(1863,16644882619),(1864,133055604736058),(1865,1117019160418656353),(1866,842260551761551505),(1867,842270998262923325),(1868,4612208489316584226848),(1869,133055068455078),(1870,6899798441129268748321),(1871,8486290487963554725918),(1872,4464621025927287398432),(1873,120407194820742),(1874,470970237928200221631537325737655631298570),(1875,125904685375521),(1876,111232981865750740873904160),(1877,133048558108730),(1878,1008919576832491553),(1879,1035914782559707169),(1880,11585361481450796834863),(1881,5829828728713110102049),(1882,87421510361227),(1883,4612231007314788180000),(1884,4612231007314721071136),(1885,16644923622),(1886,126455515234355),(1887,8634008573885262413959),(1888,136355750314104),(1889,133055538389127),(1890,73451099019191629240647846),(1891,132502896591017),(1892,14161477779),(1893,8929260075600678600838),(1894,8892357580805170086086),(1895,1117026313418981554),(1896,1089956880053059645),(1897,10671570977),(1899,7637740263871517638790),(1900,936862535571259531),(1901,4462655056206179551408873255616652),(1902,1094500068877803727),(1903,38884381549102805915778324874065657998),(1904,15503999145),(1905,8523179476360577040518),(1906,1058471271858823371),(1907,123709286875256),(1908,8634116679520659046607),(1909,37783101309046414865858577),(1910,85772108693537),(1912,1080947483117223969),(1913,133056678477914),(1914,5387097863744825597977),(1915,8855279415932480438384),(1917,1080980472493310064),(1918,954879131560116373),(1920,127005002678318),(1921,37782326473734976247775258),(1924,1080961228623446157),(1926,123705729720474),(1930,12765561280206010277919),(1931,9297807599670978142223),(1932,136354878570574),(1933,1053965468711075873),(1936,34458075464564892649193495),(1939,1562782060006080538),(1942,981871586695659553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522499,get4 s2522499 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522499 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c456a89c103f9 0x2ea418c8777197e 0xc945fd801d0422 0x210444688d70faa) (w 0x12e4712855b11f2 0x374c25d85ab1026 0x1ddc0cf49c18972 0x23ec5d482110caa)) (q (w 0x282c26782a9003a 0x389435786fb0702 0x21e42d58813034a 0x12e447c87d5064a) (w 0xccc0588d9897f7 0xbec004800d1542 0x2ea418c88471d36 0x19844764c158422))) (q (q (w 0x1bec494895f1987 0xac468a8a0b1166 0x389460a886100fe 0x21e42d58813034a) (w 0x2fec47c87d5064a 0x270425d84b91ba6 0xacc69e88f29383 0x22840468a0d0552)) (q (w 0x6844e083b70a8e 0x23e419285ab1026 0x3894108886103fe 0x1bb450445478972) (w 0x2a2c00686fb177a 0x3344d488fb016a 0x10442e785cb0fe6 0x23cc2f98afb083e)))) (q (q (q (w 0x204c0d082a90566 0x85447c83250b56 0x29a4712821110c2 0x235c4e084b108da) (w 0x1f542a384b712e2 0x22822a3c4bb0972 0x283403b808d1212 0x204c0d088d70a8e)) (q (w 0x12ec3ea83250b56 0x84443081ff11f2 0x22822a3c4b91c4a 0x259603b808d12ca) (w 0x3b42504c0930871 0x2fee3f9837d1516 0x6145c9812b1d55 0x1fcc5fd86fb0d5e))) (q (q (w 0xc942d588130342 0x14ea60ac4b911f2 0x30544e081cd1c0a 0x11b260ac4bb0faa) (w 0x1dc60acc150962 0x305269ec9c111ae 0x228260ac9c111ae 0x25960468965076e)) (q (w 0x97c71982df0631 0x326c5f581fd1292 0x278415282c7057e 0x30544b2801d1b4a) (w 0x12e471285471a7a 0x97e4e085ab1026 0x1dc04689d31141 0x16ae46b83c08a8f))))) (q (q (q (q (w 0xcac2608971062d 0x107c2e980cd17d6 0x164c2c885f30b56 0xb7c189441f8bea) (w 0x1b8404881e10b57 0x317c66d8beb062e 0x17d42c984b30c9e 0x32a45f54965883e)) (q (w 0x25c42ca80cd00e2 0x16566d282a50422 0xf942dc85b711d9 0x22cc2a28ab1053e) (w 0x12542ad855f0632 0x1a1c257863f01e6 0x10a4023810b074a 0x272c5008185030e))) (q (q (w 0x1d1c39d87410d72 0x2f7c06a853107c6 0x204c450874b0896 0x26c04f8091012e) (w 0x12f43ea859500ee 0xacc00e84c10782 0x223446b896511e6 0x65412f88c31082)) (q (w 0x2a9c73645458c82 0x16562778d608abf 0x10dc50383f90e95 0x259633288b28b6f) (w 0x23ec4e0c65511d9 0x281e046842893a7 0x2bb2035c5d300d5 0x10bc1264ab18642)))) (q (q (q (w 0x3b2470c84af0966 0x30563328cae97bf 0x2f7c0f082e913de 0x8245f5820f0626) (w 0x1fca5efcba90546 0x1dfc0ea812b02ea 0x32fc17f88790982 0x1ed4450831305fa)) (q (w 0x24d405280491026 0x235c0f08b1d17f2 0x83c104825f1186 0x16ac5ef81f70546) (w 0x260c41d4b1d97be 0x4ac5fcc52d17bf 0x5f43f989e71a9a 0xbf417f83c10a56))) (q (q (w 0x230c0d4887911ae 0x64c409831304be 0x78412d804d00ae 0x2c7414f820f0b56) (w 0x1fcc5db88fa9a7b 0x2964325817d0cf2 0x3ac16b81931026 0x21e40f0831301de)) (q (w 0x9e412a85f30bde 0x2fac6b8825304f6 0x83c58e829f1a7a 0x97c46188d70412) (w 0x103423c4b1d862e 0xc061808c3c88f3 0xc5c58e8bb785d2 0x27b40068ba90626)))))) (q (q (q (q (q (w 0x2edc0068c1493db 0x2c7400689ed014a 0xc5c1078ba90626 0xb7c58e8e4c93db) (w 0xc4c10789ed03c2 0x39d25dbc3171752 0x1ed41e082bb0a7e 0x2c7447988d7013e)) (q (w 0x3bc12f88c30352 0x78416f8beb01d6 0x824189820f13da 0xb7c6358bb7062e) (w 0x27b40f089fb0626 0x2ede5d48317041e 0x149c21e8cb90f69 0x305612f88c30a62))) (q (q (w 0x4ec4f38c311165 0x1d1c347833f0672 0x130425e83d5182a 0x8f413d8c6b095e) (w 0x2fac5db82a3136a 0x3bc16f80eb10f2 0x27b40f089fb1d92 0x97c46188d70352)) (q (w 0x83c1048b1d11e6 0x2ea418982d7062e 0x2b453089c887ab 0x3a8c4e249b5995a) (w 0x2934764874b195e 0x83c1ea8813136a 0x353a1eacba9062e 0x51c55387f3087a)))) (q (q (q (w 0x3a8c3a588b3195e 0x31ec0c9887916b6 0xc5c5d4820f053a 0xf54154825f1186) (w 0x235c1fa83c0936b 0x298606b8e1093db 0x23ec034851f02fd 0x235c1bf8b7513ce)) (q (w 0x27b421b4b1d90f2 0x1c0c4c185311c52 0x13041e081d5163a 0xbfc3a585910bd6) (w 0x32fc2d58ca905fa 0x235c16382c117d6 0x26d440981a90552 0x824189825f1186))) (q (q (w 0xf5418b829d041e 0x2ea4180831685ff 0x34c2180c2ff0626 0xc4c00682e90cb2) (w 0x2ea417f83170602 0x5d426081d493db 0x27ec07780eb13ce 0x3041bf89ed03c2)) (q (w 0x9fc14087b508ae 0x23cc1808beb057e 0xc4c104820f05fe 0x26d440981a9062e) (w 0x97c46183d50552 0xbfe32785ee82eb 0xdcc33c8b5117f5 0x2fac18d84bd0c9a))))) (q (q (q (q (w 0x1f540dc832f0656 0x97c46181750662 0xc042ea83c08603 0x5d4197832b17d6) (w 0x115c39f430191ae 0x14b21eac7b50e06 0xdb43f981b91a9a 0x260c197832b17d6)) (q (w 0x1f541a68b490e06 0x230c0ba831b0662 0x23ca180c30104be 0xb0415f838107aa) (w 0x2fac18d82a30552 0x1f540dc832f0656 0x97c46181750662 0x26d6095818487ab))) (q (q (w 0x27b622b8b7d11e5 0x230c4f68d9d0f69 0xcac5f5825504be 0x230a4f6c175065e) (w 0xcc43ea825f0da6 0xe024f6c9ed02ea 0x27b43a3891b1a86 0xcc43ea81b90636)) (q (w 0x2fac12a825f1186 0x27b60ba832f0656 0xdf43f9834d0955 0x230c3ea81b91516) (w 0x75471480c104be 0x29402880490142 0xc6c00689ed0122 0xcc43ea81b90656)))) (q (q (q (w 0x23ec12f88c302ea 0x38a429849ed8602 0x6e40558097163b 0x1c0c4c1825f1186) (w 0xb04259824c9693 0x24ac293843d11e6 0xcbc1958beb1026 0x5d419887d50372)) (q (w 0x1c0c4c1825f1186 0x272458e4b518f6a 0xcc43ea81b916a2 0x260c12f88c302ea) (w 0x156c5d04b1d8e06 0x346427786c31166 0x204c495852d088a 0x235404f809b1142))) (q (q (w 0x230c0dc8641111a 0x1d2c381898304be 0x1f5418088fb1692 0x2ede4f681750662) (w 0x55c7148a030a5d 0x2d4458e80ad028a 0x260c5a4874b176e 0xcc43ea81b90e06)) (q (w 0xc0412f88c302ea 0xb8c6684b1d93da 0x1d2c01382a09693 0x21e41a682531692) (w 0x133c1be82a90fe6 0xc6c58e83811516 0x6e4197832b17d6 0x230c0ba83310faa))))))) (q (q (q (q (q (q (w 0x27b418088fb04be 0x23cc7148ad0963b 0xaa416082bf0702 0x25241518d9311da) (w 0xcac5f5831b04a6 0xcc43ea81b9065e 0x23ec12f88c302ea 0x25261078b1d0602)) (q (w 0x5d419582e90631 0x1d2c4a4874b041e 0x2c741ea494993da 0x305454c88f287ab) (w 0x2e8470e84b30c9e 0x64c409813b1166 0xb5c09283190422 0x1bb44c18339067a))) (q (q (w 0xd5426786fb0e06 0x9dc129827b10f2 0x252400483d5047a 0xc6c18088fb163a) (w 0x6e4197832b17d6 0x230c0ba83310faa 0x8c46be417584be 0x5d45d48e248603)) (q (w 0x115c060838087ab 0xafc47987b50376 0x8c417d8beb0582 0xaa41ea831b0632) (w 0x84412f88c30542 0x308a1eac1751c4a 0x147c47d494984ee 0x279c1aa89ed82fa)))) (q (q (q (w 0xce407580ef16ae 0x9e443c884703fa 0x235c129825704f6 0xc6416b83d5047a) (w 0x2a660ba8e250422 0x10f422585f111e5 0x16b41db85311142 0x2b5411c81fd13be)) (q (w 0x1bb44c18a9917d6 0x97c46186fb0e06 0xc5c18c82fb1292 0xf540ba8e250422) (w 0xf542da8ad48be3 0x5d47128211062e 0x3bc5ab89ec8b6b 0x279c0fe84cf01d6))) (q (q (w 0x95c13d8879108e 0xd342da8beb04a6 0xf5446b85f106fa 0xc5c18c82fb0636) (w 0x9ee0ba8e250422 0x6ec409809b0f69 0x2524152827b0352 0x230c18b831905f6)) (q (w 0x5d4712821104be 0x31c469c417587aa 0x315c26a427b8656 0x7c42c9832f0bde) (w 0x135632b88b287ab 0x331a2dac21d0521 0x340c1358337024e 0xdfc1488a5105ea))))) (q (q (q (q (w 0x246c36f8a010702 0x1d1c3a085610afe 0x49e2988a9b10ca 0x22434b8a611ab5) (w 0x16fc6bf85a48be3 0x13ac6a442418482 0x135627584d48b7f 0xfc13980170449)) (q (w 0x2e405d818501ba 0x5e17a807f030e 0x11400f821d1745 0x61414a829301ba) (w 0xbd435c86df030e 0xc9c4848e22807f 0x1aec33d86eb0212 0x223446a88d70d06))) (q (q (w 0x277414840b99082 0x5d4430826b044b 0x2dd412389d284e7 0x18424a4c17510c2) (w 0xc5c727856d0cb2 0x10e44a488790cc6 0x86410e8291086e 0xc6c36f817510c2)) (q (w 0x3aaa308c91b0702 0x2a6c4a4cd37026a 0x184405c868303da 0x214450846904e6) (w 0xfc03b8089011a 0xc6c17a80170f6a 0x223446a838106fe 0x246c0ba88611082)))) (q (q (q (w 0x1d1c34d86b90dbe 0x5e12f88c30a62 0x3a343a58093083d 0x11a41548e25172a) (w 0x5d443082b10f6a 0xdf411e8e96883f 0xc4c0ff831b052e 0x1d2c09282e30a1e)) (q (w 0x1dc04c8093030a 0x107c484817510c2 0x218415887b511ae 0x131c11d441f82ea) (w 0x33fc2f980d10822 0x38945ca84370a8a 0x11a415488d71212 0x5d443082b10f6a))) (q (q (w 0x12546a384308477 0x27b624a8aa093a7 0x1d2c09289d31165 0x264049818512ba) (w 0x107c43c823b00ee 0xaa412f88c308d2 0x5d443082b10f6a 0x45c1e38032883f)) (q (w 0x43418e837d05f2 0x143498b610d3a 0x37401080470cf6 0x368c5038427030a) (w 0xab420f88a1011a 0x1a944e580170562 0x1cec48d86df0d72 0x223446a85310e8e)))))) (q (q (q (q (q (w 0x218412f88c31082 0xd74715401782ea 0x273421542f9869e 0x81c68d85670a5a) (w 0x4a40238297198e 0x23469b8685008a 0x1ae46d180dd0dbe 0x4fa023c6c70d12)) (q (w 0x32bc2c38d0f023a 0x19642fa81c90932 0xd2c1718bfb0cca 0xa5c11e833710f2) (w 0x54085801f0faa 0x2d84387849b008e 0xdf41a682f916da 0x10f4420888d11aa))) (q (q (w 0x10fc222808d1c52 0xaa412f88c3002e 0x1b7c09282ab055a 0x5d443086b91b46) (w 0x346c5aa40479142 0x17cc2c48d54823b 0x235c711811d11f6 0x97c461888d11aa)) (q (w 0x1144ee8296823b 0x474193810b0d0a 0x1aec38786eb0936 0x223446a8b6d0d12) (w 0xaac15682a91082 0xc6c06e817510c2 0x13043ea411d86ea 0x47418f831d11f2)))) (q (q (q (w 0x1b7c35c8da3008e 0x21840468e29087a 0x228421f844502ea 0x11e12f88c3002e) (w 0x2fac3ea8071124d 0x47646b82eb063a 0x21e43f9806d19a9 0x2d843448d371b86)) (q (w 0x5401380cd023a 0xc6c18b82170046 0x210444688d511ae 0xaac156825f1186) (w 0xaa4548817510c2 0x1bc1e0411d8b26 0x85c0118027019a 0xc5a011c17511ae))) (q (q (w 0x1fcc01181298c9e 0x164c08e837d02d6 0xaa42fa82a91522 0x2fac3878de28047) (w 0x173c1d1858b0936 0x17cc2c485f50ba2 0x23e46b188fb023b 0x1d1c29680231c4a)) (q (w 0x223446a88d7008e 0x10f40ba88611082 0x228421f84451c52 0xaa412f88c3002e) (w 0x235446b811c8047 0x5d44308841111a 0x188c2c140478552 0x34643448757063e))))) (q (q (q (q (w 0x156c02388fb1a36 0x223446a8e2511f2 0x177c12f88c31082 0x5d443082ab055a) (w 0xa24143817a823b 0xaa42c98beb0a8a 0x1fcc1758a290bea 0x235468d8be70d12)) (q (w 0xaac1568841111a 0x14b4274817510c2 0x4fe154825f1186 0x4fc47d8c570be5) (w 0x1e044c1852d023a 0x49401186ff0e06 0x1114714843d11ae 0x230c00b88a1087e))) (q (q (w 0x315a011c2a904be 0x2bb417b413f91ae 0x4fc47d8d1b0d12 0x210444688d50b72) (w 0xab42f9825f1186 0x14b40ba88610556 0x474154825f1186 0x1e0437d873b0a5a)) (q (w 0x1ac435986af0f16 0x38a421e8023030a 0x11140ba8861011a 0x230c00b88a1087e) (w 0x1354388402384be 0xbd412f88c30d12 0x2234420838106fe 0x131c47c411d91aa)))) (q (q (q (w 0x235c19083230faa 0x4741a88e06827f 0x4761c0837f027e 0x1c446e184eb0285) (w 0x4fe00286870d52 0x257c06e801f008a 0x368c0c282950526 0x47437d86af1252)) (q (w 0x23542e485cf11da 0x97c4618841111a 0x4760ba8861011a 0x37400f80450d0d) (w 0x368c0c282950526 0x11604686af1252 0x11437d8b751d21 0x23ec68d84ef1166))) (q (q (w 0x210444688d5023a 0x10fc222817510c2 0x97c46180171142 0x2dd4755411d8046) (w 0x97c461814389de 0x36a416f860a8513 0x19e432c85f30626 0xbdc14488fa85ef)) (q (w 0xe041bf831b069a 0x16fa144c4e911ae 0x1bec02287111a36 0x223446a811d0512) (w 0x2184714843d1082 0x228421f844502ea 0x8c12f88c3002e 0x246c01f8380823b)))))))) (q (q (q (q (q (q (q (w 0x47429689990e8e 0x2354450808d0046 0x97c4618841111a 0x60a011c17510c2) (w 0x2e434181ed1292 0x1dc04480850c22 0xc6c17a803f04e6 0x1ae420f89990702)) (q (w 0x14b43a3891b0dbe 0x230c420888d11aa 0x10f40ba886104be 0x344a08ec023002e) (w 0x23ec2e485cf03fa 0xa0c66f887916ea 0x2b9c69c8a91094e 0xa261c0831b11ae))) (q (q (w 0x13bc4ec82f711f5 0x10441f888b31d86 0xedc19287d5124e 0x235c14488f91352) (w 0x10f40ba825f1186 0x4742748023002e 0xd341c0831b1026 0x192c33c428986fe)) (q (w 0x389446b8c570bda 0xbdc0a188fa85ef 0x230c1bf834d0512 0x13a400b843d04be) (w 0x35a20a1c813023a 0x332447680091d7a 0x199443c83550cc2 0x97c46184ef1166)))) (q (q (q (w 0xa26376817510c2 0x2faa17cc5d1171d 0xbe42f685931926 0xa2447d82f718ae) (w 0xa2627488d71c4a 0x2da40fe8ad717d5 0x2b9c2c385c90ba2 0x2ee42d981fc85ef)) (q (w 0x151c4d4829503fe 0x24a4144817510c2 0x5c21e81430df6 0x50e409811d0046) (w 0x13bc47d8d5d1c89 0x97c46189ed1166 0x85c09442f98e96 0xbe471283d50bea))) (q (q (w 0x8ec3da80930132 0x4740a182a90562 0x235c00b843d0046 0x5e409817510c2) (w 0x8e57382831521 0x12b441f8bbd1991 0x260c144852c823b 0x21e426786fb0e06)) (q (w 0x235c71284b3146e 0x1d2a0a1c25f1186 0x5d47468c7b0146 0xc5c37086508477) (w 0x50c16f831b0c6a 0x29ac282823b1992 0x5d446b8a37023a 0x19a471284b3002e))))) (q (q (q (q (w 0x2441f8a4c823b 0x260c5f387f28287 0x49424c883b0296 0x2f34423819314aa) (w 0x230c43c83551776 0x50c71284b304be 0x8ee0ba8017023a 0x38a418d80c11415)) (q (w 0x230c6178cdb0f6a 0x5c0ba886104be 0xc5c18d89ea8183 0x6445548c250fe6) (w 0x97c46180c10326 0xefc5de40c1802e 0x4740a1823b0182 0x30671284bd02ea))) (q (q (w 0x4760ba86591775 0x126211dc0c11ac1 0x8ec4238a550cae 0x23ec71284b3023a) (w 0x193c647411d8182 0x28dc16f85ed0b26 0x2474681430a0a 0x30447d85cf023a)) (q (w 0x235c71284b30782 0x33c44c740c182ea 0x10f462c88ed1166 0x235c17b86550cae) (w 0x476450817510c2 0x346438184450e7d 0x47447d81a316ea 0x18dc56482a91142)))) (q (q (q (w 0x161c1e084b30d86 0x223446a88d70c82 0x3042ad825f1186 0xac462e8cc2823b) (w 0x6fc3ea87b5064a 0x3a8c3f9818d1432 0x3ae45aa88b30a02 0x230c420888d06aa)) (q (w 0x156c0ba886104be 0x23e400b80c116ce 0x2d0a11dc879023a 0x304c4508e2919e2) (w 0x1fcc74281bf037a 0x91c12f88c316b2 0xa2643c817510c2 0x10f4222843f008d))) (q (q (w 0x22841d283e5155e 0x97c4618aa1095e 0x2d2c14482b10f6a 0x23b432b88b303fa) (w 0x47411d88fb0caa 0x218400b80c110f2 0x70c268404782ea 0x1ed402384a11b2e)) (q (w 0x22cc5a582890562 0x195432b81fd11da 0x2d9c08e823b11f6 0x5d4430825f10f2) (w 0x3a2a023c0170182 0x186c47c411d8292 0x230c1b0850116aa 0x26fa11dc0c104be)))))) (q (q (q (q (q (w 0x10f47148bd71cca 0x7fc4c1850f0a62 0xc941c08a0d0e06 0x97c46188d711f2) (w 0x64c03b8a7f0faa 0x4743da82b10292 0x196447d823b0fe6 0x218400b80470182)) (q (w 0x13bc03e428982ea 0x2b2447688b31142 0xa241e086630cca 0x8ec3f9811d0f6a) (w 0x11c19a865911f6 0x230c420888d11ae 0x30400b818104be 0x11e2e68c4e802f))) (q (q (w 0x1f61238b7511fd 0x348c43c87650722 0x9d466f86bd1662 0xdfc18d82f5044e) (w 0x1d1c48d86df0702 0x235c29389410f3e 0x97c461884111aa 0x218400b88f30566)) (q (w 0x2f2060c55b02ea 0x8f41e5828b00be 0x89c1a68d231a52 0x28041c0837f05ea) (w 0x16e448d86df0d36 0x25043cf87470e82 0x30413384570a4e 0x1ed416884571d42)))) (q (q (q (w 0x97c461884111aa 0x218400b88f30566 0x358202fc55b02ea 0xacc19a80430b76) (w 0x21e44ee817510c2 0xe44367876700fa 0x348c69486830d12 0xc6c17a822704ea)) (q (w 0x28041c0837f0bca 0x1d1c3a0891b0dbe 0x210446a88650a62 0x23cc159825f1186) (w 0x10e0ba8861002e 0x196447685bb11f5 0x2f600b88f3143a 0x178c060c2271661))) (q (q (w 0x854171874b017a 0xbd413983170626 0x218415988410636 0x114c21e805f02ea) (w 0x156c021844b1142 0x5c479825f1186 0x16dc2ca88b2817b 0x47612f88c313f6)) (q (w 0xa5411dc0771211 0x228415988d7043e 0x23cc2ad80430896 0x230c0ba8861002e) (w 0xd746b0428984be 0x114c42082891662 0x5c479855b0086 0x358217bc25f1186))))) (q (q (q (q (w 0x34843a942f98cd6 0xa2417b858504d6 0x260c29682f90bc6 0xacc05e894d0e06) (w 0x10c229817510c2 0x23cc12f88c30ab6 0x1dc08e40bd802e 0xc6c18b81ff052a)) (q (w 0x246c4c183810a5a 0xacc05e87750ee6 0x228421e817510c2 0x230c2ad80430896) (w 0x2f600b88f304be 0x337c11382671661 0xbe418d82f50bc6 0x1bec3b5852d0702))) (q (q (w 0x2f436e89291306 0x2184159884111ae 0x156c021845302ea 0x5c479825f1186) (w 0x3bc1c98812817b 0x195447682e915be 0x47616b887903ee 0x22cc08e862f1cf5)) (q (w 0x16e433c86570626 0xe0418d80c10bc6 0x1b5c49489a10df6 0x5c47982b31082) (w 0x17c2ad817510c2 0x91c112405f91f2 0x2184159865511da 0x257a08ec87902ea)))) (q (q (q (w 0x17c32a88ed0476 0x5d443082b311ae 0x10c22588a108a6 0x23cc12f88c30ab6) (w 0xd444f3834d002e 0x21e41aa88fb069e 0x348a021c4e9017a 0x91c4e0405f8b6a)) (q (w 0x246c36f838100be 0x210446a80430eea 0x156c0ba88610566 0xd3c1a8801711e6) (w 0x2f443c835511f6 0xe0418d811c8087 0x14b43a3891b0dbe 0x21e41aa88fb0086))) (q (q (w 0x5d443082b3017a 0x5c479825f1186 0x23ec4bb8ef28087 0xacc12f88c31382) (w 0x91c476801711e6 0x25a205ec17510c2 0x28b402080e30036 0x2f419e83391276)) (q (w 0x1bb41598841111a 0x5c4798d050df6 0x2de208ec17510c2 0x347402080e30036) (w 0xcf419c893b145a 0x223408e81eb017a 0x1bb449482b31082 0x5c4798d050df6))))))) (q (q (q (q (q (q (w 0x259200dc17510c2 0x21e432c88fb09de 0x230c02189990036 0x5c47982b304be) (w 0x6e2ad817510c2 0xc94020c1ff1419 0x12841d187d50766 0x7f403b8acb124e)) (q (w 0x38bc4848aa1076e 0x3a8421e844b1142 0x230c46b801b0c82 0x5c47982b304be) (w 0x26f200dc17510c2 0x25644a0807f0ac2 0xe0401f837e8087 0x1a340c1403f9236))) (q (q (w 0x1a0c05c86dd1a6e 0x235412383510522 0x23cc1598841111a 0x2f60ba8861002e) (w 0x114c071c5f10305 0x90429881ed0172 0x1a8c34689830ed6 0x1b6436e8929147e)) (q (w 0x210444688d50dae 0x6c472804300ee 0x230c00b88f30566 0x2184042808904be) (w 0x476190831d02ea 0x14b40b58d1b198d 0x1a9435787470306 0xcc07c81130d42)))) (q (q (q (w 0x1a5c09384530e22 0x340c34481ed0172 0x7fc05e811d04e6 0xc6c18e8321062e) (w 0x223446a838106fe 0x21404484051082 0x10c3da891711da 0x23cc15988e50faa)) (q (w 0x230c0ba8861002e 0x389446b83c104be 0x38a05ec01b00ee 0xc7419081ed0172) (w 0x1dc420888d11aa 0xacc00d88e50086 0x97c461801711e6 0x5d443080850112))) (q (q (w 0xcc07d811681c7 0x1a1c0f686950e22 0x2140448d5b0cfe 0x45406b81828067) (w 0x16742f140d78212 0x15fc10083ad0ad2 0x35c33f80330e26 0x904298845301c6)) (q (w 0x1e543518a011306 0x1c0c35789290ea2 0x2f437d86ff0e02 0x2143da891711da) (w 0x223446a80430112 0xacc12f88c31082 0x5d4430801711e6 0x10143ea842311ca))))) (q (q (q (q (w 0x6c71288d70782 0xfc451c403380ee 0x1fcc27888b31d46 0x149c21e87b5037e) (w 0x97c46185310a5a 0xba2021c01711e6 0x2d6c5708c251952 0xe0418d83170626)) (q (w 0x64402187471236 0x1dc01988130326 0x218400b88f30566 0x235c1e084bd02ea) (w 0x373a019c01b1c4a 0x64205ec91b0dbe 0xf0404e81930086 0x1ed400d8e2511ae))) (q (q (w 0xcc05e87470a4e 0x23cc0ba88610566 0x10e12f88c3002e 0xdfc17c85610bc5) (w 0x1b6c37d8879052a 0x394c35a86af048e 0x5c47982b3030a 0x6c472817510c2)) (q (w 0x42c09b80b881af 0x1bdc68d897906c6 0xc5c35f868903fe 0xc6c18e832102d6) (w 0x223446a838106fe 0x14c422987d51082 0x35c47287630482 0x235c1e0891711da)))) (q (q (q (w 0x6c29387b51c4a 0x1d1c29680431026 0x2f43ba825f1186 0x218400b88f30566) (w 0x4fa05cc03302ea 0x257c08581090492 0x1abc49481870526 0x23b406b80b90df6)) (q (w 0x210444688d5122e 0x235c1e084050faa 0x14b43ba801b1c4a 0x149c3da853108a6) (w 0xacc01980bd0e8e 0x5c479817510c2 0x10c409825f1186 0x28c41f684dc8173))) (q (q (w 0x33dc27580d7048a 0x10c443c88b30276 0x35441f8e8d01de 0x24c04c85050e96) (w 0x1ed402188130172 0x14b4293845309d2 0x1cdc3a387750a62 0xf042028033017a)) (q (w 0x97c46188d511ae 0x218400b88f30566 0x108c00d8e2502ea 0xce00d8e250982) (w 0xfc021c7470a61 0x223446a8813011a 0x112c43082b31082 0x23cc46180331142)))))) (q (q (q (q (q (w 0x2e612f8175002e 0xc5c0df8c2513cd 0x33c418d81930322 0x2f41c0837f00ee) (w 0x50c29887471236 0xcc450844b0172 0x5c47982b30036 0x5d4430825f1186)) (q (w 0x5145fe874a802f 0x1fcc3da818b1432 0x6cc0dd88130faa 0x230c00b81a90372) (w 0x2845be401784be 0xce0068c988037 0x2e60bb811b01a5 0x112c4c640d780de))) (q (q (w 0x3e60e08be081c7 0x141207dc4ef09ad 0x1c7421441138fba 0x4761b38b48822f) (w 0x15e2093c32f0625 0xd240c9413f8422 0x334c612831682d7 0x170c394417582aa)) (q (w 0x3c0058caa8317 0x7ac12b8b7c83d7 0x22fc68b8806844b 0x29402e42278f52) (w 0x8ee1fc8aa7109a 0xcf2120c1251391 0x10aa12fc27504de 0x25ea135c579074a)))) (q (q (q (w 0x9ce4718ba90c9e 0x317a144c4e918a9 0xbde2e883730c5a 0xbe609d8aeb12b5) (w 0x33ea191c0ef0325 0x28c69943278c7a 0xd2631e8872866f 0x211a1b1c5591aad)) (q (w 0xacc38243758012 0xe4e159889e8723 0x36721d6c2bb0bc9 0x11a42f943b384ae) (w 0x31d45b284c4877f 0xf2e277852c878f 0x6121eac3e515c9 0x1bec4a643ed923e))) (q (q (w 0x126e2c585f4883f 0x3702253c0fd02ed 0x305c54a44d58636 0xc2e181830a8a8b) (w 0xb3e0f981f7059d 0xacc4a6808d15b1 0x15e622b852e8a8f 0x39422c1c4f109b5)) (q (w 0x72c1e345858576 0xd9c1b28bf0878f 0x60c53a81148b13 0x36e24380e101b6) (w 0x45622384410e21 0x20822c1c1310b05 0x197c71d45958336 0x16ce18b859d8422))))) (q (q (q (q (w 0xf944e5826b1c75 0x23ac0fe88b10df6 0x69433186650702 0x244154889f0f66) (w 0xa9c1508077014a 0x271c408831b14f2 0x9ae2ce825b0b66 0x16d62ce8a791c59)) (q (w 0x7f471d8bcf13c1 0xcbc6f7825314f2 0x1da416e85b30b6a 0x198c2ce826b05c6) (w 0xca41968dee84d7 0x167413583188b67 0x1f9c57187e084d7 0xea44aa459d8fb6))) (q (q (w 0x4ec43b45b590d6 0xf5c23e45b79162 0xe242d188888b7f 0x18f400b45c3870a) (w 0x14740e5853a8b93 0x231c5f488a48b9b 0xaec4878ae88be3 0x184616087fa8c17)) (q (w 0x188e16e8ec70542 0x38243e581a1100d 0xdfc4ca8d8e8c5b 0x19ae1598a508c6b) (w 0x188a349cafb14dd 0xa9c00e462384b6 0xa2e12c828a8d2b 0x22ea34bcc63100d)))) (q (q (q (w 0x329446046a19d4e 0xf6423c46a39806 0x1c03183da87b3 0x22fc1f289d480c7) (w 0xf5627783d487b7 0x231c44a80f50fd1 0x280c43688a7117e 0x11e60e38e6081eb)) (q (w 0x77609d81dd0309 0x10a2352c2bf0039 0xf2406046a9889e 0xcac6fa43c98bc6) (w 0x1aee195874e8d67 0x1afe01980c7154d 0x67e5f88209033d 0x1b0e21d840d0871))) (q (q (w 0x1b3e10b8e4f15b9 0x136c2ce835b116d 0x1ac44d089cf0676 0x26aa2cecce919d6) (w 0x387c283853b0fbe 0x18046c7450788ca 0x1e2c19d86019e2a 0x4ec35889a1139e)) (q (w 0x2b8236cc4ef12b6 0x3b64766456d8ada 0x125c25746eb946e 0x9c53c46f7876e) (w 0x1c164fe83a28dff 0x64a389c3f10869 0x164c2fa471d8152 0x1d2e2ab8d708b27))))))))) (q (q (q (q (q (q (q (q (w 0x37fa3a7ca0913b1 0x82c36747538566 0x1d5e0d488c68417 0x3a323c0c4b11dcd) (w 0x514745479f8012 0x1f560048ba08f6b 0x3da00dc2550035 0xe5c49340f789ee)) (q (w 0x18e0f880628fbb 0x29923f9ce1f152d 0x8dc70e483f9c3e 0x21060c08e40846f) (w 0x149222fc00908bd 0x6543b841a7834e 0x1d3e003874e8a4b 0x392a06bc1c901ad))) (q (q (w 0x3b145504771889e 0x1f6137807c90c3 0x3a92137c64f0625 0x119c6b748798aa2) (w 0x22863208e92911b 0x39623eec39b0fb9 0x20c3b8417582ea 0x21861db88608ee3)) (q (w 0x612000c13b0001 0x22ce03f82b1121e 0x2e52461c14b1431 0x1d7414b48d588c6) (w 0x4c43f448e58b4e 0x13743048cb291db 0x33144e188ee8c13 0x23f43fa87b7116a)))) (q (q (q (w 0x235e32988d691e7 0x1b5c29d89cf0511 0xa264c7895f087a 0x15b247dc6391029) (w 0x3c5c40b43d387a6 0x23fe04187b28adb 0x2c12487c5bb1645 0x108c4538ced0276)) (q (w 0x11ac0fc8a6e922f 0x11ae143827f0be6 0x59a031c05100c5 0x12a40bb80631cb6) (w 0x9fc1d184c708f6 0x18e0fc8a59050a 0xa160ca8e5b0729 0x9fc1df846f00c5))) (q (q (w 0x18e0ca8285050e 0x14c41bf82b10f51 0x1bcc37689830df6 0x22fc5bd88ae850b) (w 0xefe6b488f10f62 0x1e8443582b1133d 0xa141df886d10fa 0xa142598c5e850b)) (q (w 0xd3432d865d00c6 0x9fc2f9843d05ae 0xb9c2358371050e 0xc4c0fb8c8f003a) (w 0xd042c88d9103e2 0x9fc2f740638626 0x323a031c063050e 0x7dc03183690ca6))))) (q (q (q (q (w 0x1ea2031cd9103e2 0x36445264285922e 0x9fc13c82a1041e 0xda405289be86d3) (w 0x17bc13782e70c2a 0x9e45be82a1041e 0x9be13f828700c6 0x2c21b4c3410625)) (q (w 0x7e41e0846f08b6 0x83c14385f316fa 0x18c13f82790542 0x7dc18982e9001a) (w 0x30421b8c26f06d2 0xa841b886e91392 0x9fc031827916fa 0xba40778ec9001a))) (q (q (w 0x9bc189836903ee 0x9be744886c80c7 0x5e213cceaf1179 0x258443e43699be6) (w 0x229440b88f1116e 0x1f0c192887a86e3 0x11ae6cf801c877f 0x1e843dc8ab30f4d)) (q (w 0x1ffc5598816898f 0x4ec43445ef900a 0x32c2374c8031126 0x2a24675491f8276) (w 0x391c0c2494199d2 0x8a4569494999d6 0x2566028816692ab 0x23c44b2c3e505f1)))) (q (q (q (w 0x229440b88b710fa 0x22fc142886c92d3 0x2c2142c807112a 0x22da058c009001a) (w 0x23dc2f8897998de 0x5ec4a245f1914a 0x36d4072498d832a 0x22524cac13b1e32)) (q (w 0xf6e40388a707b6 0x23043d48ca51609 0x22fc1f28807112a 0x394a4cfc8a7112a) (w 0x31424e0cbdb1486 0x10f401149c3847a 0x1ac451f8cb2939b 0x1ea460184c693a7))) (q (q (w 0x168c3918426898f 0x6146d5803e8b47 0x1ae4420808d0216 0xf2c5aa874706ba) (w 0x219c43787c309de 0x1c8e4358869103a 0x277640882bb0f35 0x342440345ef8bde)) (q (w 0x27ae27788a493cf 0x2876408808d113d 0x28a6545872f15e9 0x278c3f0836110f9) (w 0x27ae4f5889293c7 0x1e9a308c2c50c21 0x1bc0bd4a618562 0x6fc5904a658392)))))) (q (q (q (q (q (w 0x178c2258e1294df 0xd5455e4a758bce 0x20fe25b883e9517 0x214e2528a5910a5) (w 0x1ea254ac2b30039 0x6c635387e90362 0x164a353c44b10ed 0x172c6054593858a)) (q (w 0x14c42228d1a952f 0xc9440a4a998a5a 0x35dc1bd4a9b8f7a 0x1e4c3c7891b1402) (w 0x147453d8a668f1f 0x17b433b87f294cf 0x1e1c32686188cef 0x91c6c447f385ce))) (q (q (w 0x310c00e879b072a 0x3b3a53dc07707c2 0x125c37b85430fe6 0x12ec3de47f385ce) (w 0xac453d8a2d036a 0x310c00e879b048e 0x390c53dc07707c2 0x12c46f68ce10dee)) (q (w 0x197c3ff880b0972 0x1ffc4f18a7a9553 0x29ee407865f0fe6 0x1e255ec58710a5) (w 0x12e447d88131552 0x26ac40b850306c2 0x202e4058b650fb6 0x204e407898f1009)))) (q (q (q (w 0x1f82554c5c91159 0x26aa568c12d19ea 0x21aa4d5c51d0fd6 0x1f92568cce915a2) (w 0x91c44e4ad386a6 0x182e0d2860a95ab 0x290c3d981a5007d 0x2b6641e88d11116)) (q (w 0x66e408819b0fe1 0xeb2345c68b0bc9 0xacc2f243ad889e 0x2b8e39d852c95bb) (w 0xbc45804ae58d5e 0xdf41bf826d01b2 0x1ab448d816f02da 0x5b66108e2481b3))) (q (q (w 0x1eba0b7c0091841 0x9b63db863b1366 0x6b40d884cd0f2d 0x9b40b487ab01b2) (w 0x1e1433882d70bfe 0x1cdc4cd868f0f12 0x4c41238c55003a 0x3661b084f701ee)) (q (w 0x9b662784171521 0xbc60ca8b5d0729 0x1652356c2e71365 0x22ca3d5c35312ea) (w 0x26147384975834a 0xe044b7826e9603 0x1eec0d987ca84df 0x2c760d687e892df))))) (q (q (q (q (w 0x29b2486c90d0679 0x124c59a4a6d96ca 0x2cc626585029647 0x20425a1c66111c1) (w 0xf1a5a4c7b3034a 0x6840d287970f5a 0x2d5e0a5818c96a3 0x2de60ca8a3b0c59)) (q (w 0xfa5bdc13b09b9 0x1c725c7c2b100fe 0xd843f64ba182ba 0x23245c74ba391d2) (w 0x2ede3d78887106a 0x1fc4084bcf901a 0x197c66c4be18f66 0x2fee113886c97d7))) (q (q (w 0x22f443983eb11d1 0xeea5fec8871192 0x19840fe43bb8b0e 0x3b0a601c85d0cba) (w 0x300c605c21510c2 0x242c48843bb8776 0x245f6490b899e 0x82e105831697db)) (q (w 0x280c177859d14f5 0x41c18a817705ae 0x197c35d864f1baa 0x7426485ed0ca6) (w 0x2b2c208841316f2 0x9c0ea83e307e2 0x1e0c03b80a90156 0xf0426084bd08fe)))) (q (q (q (w 0x2ecc5608b95158a 0x2470f83b914d6 0xc6c48e42ef8972 0x27e46488b790a62) (w 0x12e41e084c11176 0xbbe177845b087a 0xc5c3138c8b0ca1 0xe04406831b0152)) (q (w 0x15ec3a3891b176e 0xa3438488650a62 0xeec177893111c6 0x23a448d8bd08b3b) (w 0x21cc298859d0e8e 0xeec17789310f5e 0x2e845e787468b3b 0x2ecc32f84990a62))) (q (q (w 0x24498859d14d6 0x19422cec3bb05de 0xc5c1898ae10c1e 0x1d1c48d83810636) (w 0xbbc38483bb0a62 0x197c53584bd051a 0x27fa307c59d0b92 0xee417784b90152)) (q (w 0x252432983688c4f 0x13a4367803b00ee 0x1c0c35789830a5a 0xcbc1c081070df6) (w 0xeec004831b0656 0x2ecc1dc82ef0e12 0x375425c84c103aa 0x197c53584930c4e))))))) (q (q (q (q (q (q (w 0x10f431389330416 0xbbc1dd85c90c1e 0x1c4a105c59d051a 0x172446583c108c6) (w 0xeec1dc8bb31d86 0x1cfa2cec20b0132 0x253451c8703087a 0x1c1cf88d30802)) (q (w 0x2ecc249865b11aa 0xbbc18d859d14d6 0x264560459d8416 0x183c2ce89f88c1f) (w 0x31421c420b8416 0xa941dc89ff005a 0xbbc25c80ab041e 0x82c45d860e818b))) (q (q (w 0x167625c80c5003a 0x229c32f862717f5 0x230415980090992 0x7417784b90416) (w 0x183e2ce8a6b018a 0x12e41dc82ef13fd 0x105c61d46278b3a 0x33f456583f3047a)) (q (w 0x124c43688a70c1e 0x2a440385c90cbe 0xf042ce87a90c4e 0x22f445d83b914d6) (w 0x82c46082b30776 0x31400e82ef0972 0x3142608b78818b 0xca409140c58972)))) (q (q (q (w 0x37b403f8e6e8247 0xbbe0038ebe8417 0xa821ddc2b310c9 0x167610782530582) (w 0x17264a284bb0331 0x172307c639002d 0x2a9c1fa8065109a 0x28400e40658126)) (q (w 0x1b3e6a1801c8c4f 0x298a389c63d0fd9 0x8e464d473f83e6 0x18e43fa42398ae6) (w 0x25344c287548f07 0x2616549853a923b 0x242251cc65d002d 0x93c43d4a63813a))) (q (q (w 0x29ae32d8016849f 0x5a53dc65f002d 0x12e43514a938ca6 0x324413683c0958b) (w 0x330465e8bd496f3 0x1b0e36183a29743 0x10cc774892512d5 0x2964492c079076e)) (q (w 0x23dc15d87b8976f 0x1dea5e7c4cf0702 0x1da439586f907d6 0x2e9c3d4472b934e) (w 0x2f0c3614bfb8d46 0x3643cc46c3876e 0x70450f40d98f4e 0x30460e2818c9807))))) (q (q (q (q (w 0xcea017c02f1941 0x13cc4d08a3101ce 0xbe435883a709ea 0x6544ad89950e62) (w 0x108c1f2807916be 0x2943bc40e78276 0x354439849958fe6 0x22d440a88c51736)) (q (w 0x1edc0188cc49827 0x39c47a860b0a6a 0x22d409d83551826 0x194c32e887b11fa) (w 0x236c46c88150cbe 0x228c03b88ef11ce 0x1de2073c8f9132a 0x265407380a102de))) (q (q (w 0x6944b240e791f2 0x21ec451847f116a 0x302459188150f6e 0x29c04b86ff0156) (w 0x23bc47c807701ce 0x83c53c8a2e81cf 0x39c15148e7800e 0xdfc11e8a350552)) (q (w 0x1abc4d086fb067a 0x39e19a88ef0d62 0x11fc249891f1169 0x239c41d8a4d0e6a) (w 0x2054451808d003a 0x2a9a473c07711de 0x341410588f508d2 0xaa402b8d2f10c6)))) (q (q (q (w 0x2f1c534420b86fe 0x82c5a688c51dba 0x236c19d86ed0df6 0xb5c767486380ee) (w 0xccc189486390c6 0xcf411e8a351b16 0xbac5b586fb0dda 0x1b9408682db021e)) (q (w 0xb5c06f80050d3a 0xf419a888f108a 0xf8c2568434800b 0x11fc46284dd1dba) (w 0x197445a8863169a 0x1bb439a86fb0416 0x1de4002833b0de6 0x6403b85f911b6))) (q (q (w 0x1dc47387f31582 0x17e407381850306 0x23bc40a854311b6 0x197445a40059c4a) (w 0xd5476040e78276 0x1640a80e7000a 0x1b6c19f8a73052d 0x61435886b51342)) (q (w 0x145c036851481cf 0x14ec57d846d14ce 0x26f42bc410f8a3a 0x140c262420b856a) (w 0x72405c443598ea 0x13160a386c48173 0x26ca28ac9a31369 0x16c509451785f6)))))) (q (q (q (q (q (w 0x161c5fa45798876 0x1a76108850e8cbb 0x1b165ba872f1545 0x2a442c3842f0ae1) (w 0x1b960408e54885f 0x8d611a82290aed 0xdba397c4591595 0x26a448948639b22)) (q (w 0x1f5c3e68a6907e6 0x1f5a473c7c70972 0x1f5a47cc4b91226 0x375a4b2c4b90c72) (w 0x743de879705e2 0xbbc5eb88d51816 0x197c37b87c30f7e 0x1f243e387d10f9a))) (q (q (w 0xfc42078965002e 0x29a447c89a907ea 0x12c43e687c702c6 0x1f343e3816311ce) (w 0x196c30742f18962 0x1efe25c87d70cb7 0x1f5c46ac65f0c1d 0x18e451c48e78972)) (q (w 0x259625c87d711f3 0x12e43eb86530c1d 0x265601887968ca7 0x91c07b8dad0f76) (w 0x1efc3e882f10f9a 0x246c57840f786aa 0x136c2dc87370be6 0xd5427b8aef0262)))) (q (q (q (w 0x26546bc86e489b7 0x136c3dd8a6d0f7a 0x2d7c0ca80f7003a 0xf9447387c3096e) (w 0x1f4417889650f92 0x11c432987d90f7e 0x183a07bc7cd0962 0x1f3423880f7124a)) (q (w 0x259425c87d70962 0x1e3c56d868a81ef 0x1e5c22783550576 0x16ec57787bb0062) (w 0x194c3ec80f70fa6 0x1f0c4b287c907ca 0x12e43eb87cd11ce 0x3de17887bf0fa2))) (q (q (w 0x1e3c48d83791ce1 0xbc6322866f0f26 0x19bc380864317c5 0x1916517801c86f3) (w 0x12e43eb80f71225 0xdfc3c7837881ef 0x194e2778f0286f3 0x13b627584ed1371)) (q (w 0x6545908a1f1519 0x76c3e5896f1c12 0x1e3e3308bd28d17 0x1eee3db80811145) (w 0x64a3dfc7470a4d 0x119421b48e79496 0x249632c88709227 0x15c421c85eb18d1))))) (q (q (q (q (w 0x197c4f08e248bd7 0x1de24b7c0a512cb 0x389405582110a1e 0x25964b7865f12ca) (w 0xb94614816d0ef1 0x3364109416d9c4a 0x197c108850f0ef2 0x326a0b6c96502da)) (q (w 0x188c108895519b2 0xa844d9821111b6 0x3a3c0b6865f0422 0x3892172c25d02db) (w 0x1de4171865f1366 0x1de2311c0a1014e 0x30da32fc0970122 0x389412d81e30536))) (q (q (w 0xa6e17281fd02da 0x5b412d86ff03c5 0x188c05b80b10536 0xa6e14f850e83c7) (w 0x78c3db865f02da 0x5be0b7801682db 0x2ac3bc829b12c9 0xc320b6c16d014a)) (q (w 0x73a0f1c11f1a1a 0x2cba14dcc751016 0x1e5a172c28104fe 0x1ef2311c79b0342) (w 0x188e31181b5034a 0x197e09d83550675 0x32da3cbc3550679 0xd5436c480b8582)))) (q (q (q (w 0x25be32b83fa92cb 0x389a4cac19d121d 0x1a2a4d1c3f90a1a 0x243c0d789951d3e) (w 0x25bc47089a30fda 0x199432b887311d2 0xf3c21e84630912 0x232c63388bd086e)) (q (w 0x34d447183f90126 0x238c0908b42835f 0x195c474866510e6 0x48425888bc8243) (w 0x4860d7801d1a6a 0x5a0d7c8ff113d 0x17e417444938926 0xb86170801685d3))) (q (q (w 0x5a315c62b002d 0x150400b46198c32 0x18c62fc86308a83 0x5a0fec5f903f9) (w 0x185c00b460d8c1a 0x184e30980168c2f 0x5a24cc5f90931 0x124400b448b8916)) (q (w 0x125e24b80168923 0x199a30ac615002d 0x18a400b46678bf2 0xb9e17380168c53) (w 0x5a319c5f90c65 0x17e45b347878f0e 0x25be2fc8bba91ff 0x2f32423c5f9108d)))))))) (q (q (q (q (q (q (w 0x17e461f49958bf2 0x284e6f08016937b 0x38f251ac5f91c49 0x17e46ed4a678bf2) (w 0x2a3672d801694f3 0x3b2a183c307002d 0x17e46204aa38bf2 0x2b6e2fc8e9a954f)) (q (w 0x5a57dc5f91d85 0x3b7400b486190c2 0x2d0e2fc8cae9647 0x5a03cc079002d) (w 0x17e41ba4a7194e2 0x1ace359801686eb 0x132242fc5f910bd 0x1bfc00b44c98bf2))) (q (q (w 0x1aee35d80168dff 0x2aa237bc6f7002d 0x1fcc00b4aa98bf2 0x2d365db80168fe7) (w 0x2fb2002c005002d 0x1ab400b4b678bf2 0x5e64b80168d5b 0x1e3a307c5f90c1d)) (q (w 0x17e40f1478f8bf2 0x73e59881ce83c7 0x3a1a2fcc95310ed 0x21ac45888af048e) (w 0x2ea46d987869663 0x2ede05380a1105a 0x5ba191c3230631 0x75c31e83b30fe6)))) (q (q (q (w 0x22f40c88193028a 0x2d6c198832b0022 0xc8c10882090326 0x18f40b74bbb9176) (w 0x4744824bcd917a 0x244368c0704a6 0x2f3c29086a8823b 0xe9429f89f11182)) (q (w 0x12bc482864f0782 0x26cc07780f301d6 0x26bc0568077179a 0x76c18d87a9051a) (w 0xcbc1958011023a 0x26c5db83311176 0x2b4484411d9776 0x5ac0158bbc935f))) (q (q (w 0xf7c016416b8012 0xb61e884d1095a 0x18220b5c0a702d5 0x7c450b43df87ca) (w 0x5640b589be8c13 0x32ec26b49f182aa 0x23a44cd83e50b12 0x299c37d88ad1196)) (q (w 0xd341be863d1c06 0xa7c23f834b0cb2 0x1f5418d88e7053a 0x143c53d86630412) (w 0x6544fd869d05c6 0x26fc4dd81931392 0x5ae4e389f102d6 0x4c427b835b1ac9))))) (q (q (q (q (w 0xb0c15f800e86b7 0xb0e4c08784857f 0x1d1a2c4c1471389 0x266429682a91576) (w 0x309c4e281e08d3b 0xcc4f18af08f0b 0x15c6c648e7828e 0x17ec3c683389303)) (q (w 0x2cac19c45fb8c0a 0x1d8c3ca868f0f12 0x23a41aa85fb0b4a 0x18f4332865710e6) (w 0x1c0068b428673 0x17f433645a584ca 0x12e445e84ef09ae 0x1e242d2865911d2))) (q (q (w 0x169c3b087950e6a 0x28d419c88ad07ca 0x16bc533827d0c7a 0x16bc70185b9047a) (w 0x3410888468673 0xce42d7827d04c2 0x32a22fdc6590b4b 0x18e447785fd8b0e)) (q (w 0x17ec2eb8ab70e96 0x16bc19c81fd04fa 0x3fe07f817c8bf7 0x181613183451365) (w 0xce413e85fb04ca 0x24f414845fb8b5e 0x17a418d8c3903fe 0x18c4066830d0552)))) (q (q (q (w 0x31ec25c81d1003a 0xd0c029804d047a 0x6543a5825b068a 0x105c70e855716ba) (w 0xce40fe8ab70bb6 0x3408280070bae 0x169432c8a21073a 0x78a082c5af04fa)) (q (w 0x2d7408284cd0232 0x176c1a283430aae 0x2adc3a58a21073a 0x19642eb833903fa) (w 0x41613e85af0b4a 0x1d2c1a283290625 0x175c19c81fd156e 0x9f42d785a50cb2))) (q (q (w 0x29e447988148233 0x26340e980cb0c72 0xe4332865918f6 0x41408c81fd156e) (w 0xd0c029804d00ae 0x1d2c2fe84170bb6 0x175c5108397156e 0x1c2d2827d0cb2)) (q (w 0x4162d781fd0672 0xf9440a808d11c9 0x18e453c88b518f6 0xc1418881ff003a) (w 0x1d2c2fe810502fa 0x96c2ed85d7156e 0x19643328343068a 0x15c02680530b4a)))))) (w 0x9f411e85b9000e 0x17ec19c85af03fa 0x9b 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,492781045625923436017268661065435272437774),(1,36271648864107700828045351),(2,614088990132209980782552768544),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,11141275762),(13,1085463729074856075),(14,1425454),(17,1121528813870252205),(22,74961665912306421380268167),(23,673463562802440916150704545799),(24,125359426347153),(25,96768768565387),(29,75262938014921055301386375),(31,8782530966338077492384473463119886),(32,6161464748589556432910),(33,237501021814816),(34,8377647825138995449960361045000223),(35,9187564045425672847533),(38,1067466372861223027),(47,50180425894265383641185104880162127906),(49,1121528811051483309),(50,936862535705043083),(53,72845898136035275971076235),(60,121510666289266),(61,940939013525403965817992208413),(62,7383589410300383433029353218596896),(88,927828394523099279),(92,544756487922148345432622899340),(94,1950085030084870158),(96,297137347494716231541116469282),(98,16711803015),(107,544756488992145071750031548561),(108,539789010548616072404778049552),(109,6855736721753726293639469788774425),(113,4169401053257620783118),(114,136355147202666),(115,17833390022427487640961038),(116,8117414157133615882380),(122,5111746643766496111482519551737903),(123,15100739608),(124,123707608785053),(125,12765709902292852555850),(127,66497856869814173953056908),(135,5132043911673302775957305420914833),(137,126455783997583),(138,123314603015258981840576578),(139,1661872248266997774),(142,9187487451241826639968),(144,4665496490960028693692161791860762),(145,815239504021627016),(147,16711565481),(148,16712016038),(154,122407096840658888262115334),(158,7018308004812538888719964559761467),(159,127008761233583),(160,132503030833198),(161,126457663045779),(168,6899793937529641377825),(176,37782879822005744863281169),(177,1026944424327389391),(181,12550791327),(182,1116995523670302840),(183,126457662824562),(184,32341680530503392922173457),(185,62871116281940435107168392),(186,102816686530715),(197,106692315775975040398090319),(203,29319845682389375690997777),(204,86871888822305),(205,1080950782457413665),(207,70730573000521916825854124),(209,616566985867709923647262515232),(211,3579082724898160984081),(213,279806791223248854758038175773),(215,8855364976076176875535),(216,123155772473377),(219,2271877479334687806636249575604240),(231,1026944424796692625),(237,123155504037921),(238,2312459644815663473041492838440974),(239,194621209362531),(240,91819019944070),(242,98416089710726),(243,124804368777350),(244,36573953943844320935542831),(245,8412526041763293757582),(246,14905419600110310195234),(247,99515601338502),(254,15705333875),(258,1324083581899038726),(259,1324114368224616454),(261,279803768724034196522601160718),(265,127008761045127),(267,1035923583082487942),(269,747786512751789650465547075598),(273,125359426871453),(274,72846451628415734097707150),(275,38884462527692584542482336373040078880),(278,126455515504777),(279,74962256293718159898493070),(282,127006882013353),(283,101715027239046),(284,9150666051479267647654),(285,8080610766818475344011),(288,113811198828571),(293,17780452848009533727295386665674227718),(294,9187564032779745624237),(295,41210814413745933865844880046157168666),(296,10994736881380184383498),(303,1414190210337841178),(304,1053944579064430763),(305,1053937981860438154),(306,1053944578930204810),(309,131953946124400),(310,1121528813870227632),(311,96722330548268457819308080),(312,981871590654828571),(313,9187559536874484531302),(316,1035951070201561121),(317,1121528813870031014),(322,38884462676264130927647717288361721888),(324,37387782831934017577006319188285014030),(325,71333560175304735051579531),(327,129357276573792385525563407),(332,828760199850746027),(333,8412728694399401336862),(350,932325396946477102),(351,8412526042863006523531),(353,37782326473739374294351901),(359,131953543487662),(360,131953275027600),(361,1058442130840871051),(365,1378164161628233746),(368,12148170866),(370,544757696995631995089851752600),(371,12013690994),(372,837768498751094899),(375,1053956124741853319),(376,69820078313760946794233913),(377,4427745561524495081490),(379,76473745654651475627057297),(380,27506087995559712257204238),(383,1121528814205608112),(384,11879702697),(387,9150602989536860848242),(389,136904768463029),(401,91270136619150),(403,1035926881885814899),(411,986402681496264843),(412,1067479569349828723),(420,126456320385082),(427,136904835916003),(429,940939013525403961419945697309),(433,9335174032310597722319),(436,623988277582909994478114914452),(440,343043510197258061073494111458076421120032),(441,9335151509361906786461),(442,102265722560627),(443,898782251622495135889449672765),(444,37783396483989134968750112),(456,4169432579003828789280),(457,1080977165501472815),(458,123155906691105),(460,1008923428546789520),(468,981871590655082529),(470,1657386792527716369),(471,1837524727892598790),(473,1058442131310518414),(477,4169432588351288238112),(479,1116994972370288697),(480,16711975116),(483,1085492869622636697),(484,500915584819737903047902408737638804979746),(485,1585335794821455904),(486,1558361475654434842),(487,113813011112078),(488,1117015867118993560),(489,131957033328807),(490,37782879903088132489469969),(492,8855486617253091852491),(493,38884462676264129894350790795062362126),(494,5111746641952664380945541043281967),(495,7343088965789655503642497999257626),(496,932341339932188702),(499,29319845736435871566487583),(501,2535581007247792759327057645002784),(502,2066251526631850197006),(503,12175328519691929477130),(509,76171182131349388753494155),(510,113263389532298),(517,307042076882487431396084695084),(525,1008926173902356513),(526,97022716900882642953830431),(527,1855545172642095136),(535,75264524642109966758838415),(536,8117553796213210562703),(538,8892357587952800628889),(559,1035923582545551507),(560,9298244509316563935374),(561,1026937277300465809),(565,842268247806033966),(566,1026944424327389329),(568,1085492869623087313),(569,8892141388779454971934),(572,123705729630353),(578,8892393620597372199057),(579,1522279351851835410),(581,14295916658),(584,117112149532786),(585,14698569842),(587,14161174642),(588,981901281160478835),(589,1085494517749383337),(595,66496823744058005826723980),(597,465519862336850895076083253388),(609,9187564041576979857568),(610,788217906391654539),(611,41875550200192758055287337251053502480),(612,119860928594035),(615,1441220604195176480),(618,55916988558237004380626976),(621,596749967690269139897831129117),(624,1085495067303846033),(630,117269494288334069109948482),(641,1026944424931451080),(642,126455783997574),(643,1139543211977072800),(645,1139536064883155144),(646,1026942225773822109),(647,12550717587),(650,11621714496409299034126),(651,127006009630895),(653,75264524628598619060306077),(655,1139536064882999453),(656,2744641),(658,8301877093721261146145),(659,1585329197751205905),(661,132505983885488),(665,95662813470735),(666,309519165923766794971609792538),(667,8855491084563197567006),(671,9334975834338937225364),(672,129208120270962),(673,15705358563),(674,38884462676264130927638662805811617806),(675,34155069241904340769439775),(687,114363102126219),(693,1135039612953878729),(694,9297870661063897899023),(700,8634058125027579355278),(704,623996742093032377856596467912),(705,12765583798203610259485),(706,13577366650333239713809),(708,96217939026059),(713,1121528812326477993),(714,1441184320109928477),(715,623996742093032377854448730280),(716,1117024664621220008),(718,1085470326278955143),(721,32644945174223510810738702),(725,12349513875),(728,130305752514731),(729,1080965626938466416),(730,96722109187342873920225336),(731,8855419042361449373723),(735,1080987069898653840),(736,940906974040123966614305194043),(737,199027308986435),(738,1058442681200550027),(739,11946483758),(740,10604478497),(742,1139534414742790297),(747,1135039063399415980),(748,1080994218401956011),(749,1135037413930541228),(750,1932106369059119136),(752,34155991763780352463994912),(757,614088083290492036487918715022),(759,41875550185327804406229248822024077342),(760,6774948801943641015287354764525582),(764,1080966175620202557),(768,517286689366230118061172669833153459150879),(770,8634116660825874063498),(772,9298244509315087335593),(773,4169319978016350355473),(774,134705409581170),(775,991347),(776,8892357563211104788655),(777,15235178610),(778,14161436786),(779,124808731189362),(780,1099002567986659442),(781,616566985867709923647262523424),(785,86871620321313),(786,584376614251204040031361687691),(787,87420772114478),(788,136905641074802),(789,136905640812658),(790,123155906756641),(793,136355884990579),(794,37783211944481457986469920),(795,132506722082992),(799,224308426063974),(802,8633913987295756763182),(804,1117024664419352673),(809,37782510941175713343291418),(813,1925241),(814,76171514199766513923522731),(815,11585118278274758623263),(819,1135035763589070963),(821,13577366650333239574575),(826,9335174030106943537182),(827,1085496168627806416),(829,14351864145614343323654),(830,16644882661),(831,14499438098204019736582),(832,1040428282691068039),(833,14315123789751604543522),(834,14942159955973048975366),(835,15089733908562725388294),(836,15089887040847405711394),(837,123155503128600),(838,3514655),(839,3547451),(840,309519165923766794971811274812),(841,1121521666641600657),(842,93469629595694),(843,9298167939323516395550),(844,3481873),(845,3547409),(846,433321934195562130005075165210),(847,3318039),(848,125909115060257),(849,1080987069696835665),(850,97318390079534),(851,8855274878243026100282),(852,12322933991431280402446),(853,9298240005718076661856),(854,127005338263666),(855,3383583),(857,1121528813870030962),(859,74957828291418468139728920),(860,3547423),(861,16711590002),(862,14647165183078376472610),(863,7637740264971633303691),(864,215512333041766),(865,8523350638987691802726),(866,309514329630111443708645998618),(867,3186983),(870,3350823),(871,93468018221102),(872,3219755),(873,193520556703769),(874,4169216388078565064718),(876,2535585955985303143781221217329166),(877,3481903),(879,3547439),(880,9187564044322335940742),(881,34458075442046894512341010),(882,309512515798592608351102951441),(884,8043708259925788049435),(885,8892357580805170053259),(886,3383611),(887,32340979549718945017839630),(888,32644945066126123295170586),(890,87971601817745),(891,127007485747314),(892,80273610948675),(895,102813934870642),(898,1085492868750606512),(899,3187043),(900,131953073455153),(901,3219811),(902,14647165200672710262850),(903,14942313105852063088706),(904,15052993570294320398402),(905,126454307119132),(906,1445724207648178236),(907,8855419053355559501905),(908,73751411801025943633633427),(910,113810125045895),(912,3481935),(913,296760455348854359558339797074114439807007),(915,3187027),(916,109412398870107956041179215),(917,41875550224929795667250472380984057888),(919,1058469621383405766),(920,264946977058585738679398121486),(922,3514715),(924,711649014735487006),(927,131953543487632),(929,3023201),(930,1558330689396105298),(932,1035908187906162790),(933,130304208887976),(934,797232803033186448),(935,7674777888649368551563),(936,3383655),(937,8855491099951259574315),(938,1585329197751590944),(939,1135030259721445407),(941,5801323809674264364125649811922976),(942,2973999),(943,32342381650910976496189482),(948,1080944184179867760),(950,8265127720761850642528),(951,4169450606595873783822),(952,4169432591649756012561),(955,136351858401432),(956,1116972981198831736),(957,1053922586415644778),(958,3579082731498116702239),(959,436892596644823057),(960,15101165688),(961,136349911769116),(962,788221754682327186),(963,12349235314),(965,3416445),(967,1040451923734741107),(968,1117019161894559803),(970,3383659),(971,1414199006430838810),(974,9298212975316300472413),(975,126456387977363),(981,2176968025368684634138),(986,87421711704209),(989,9150512881256066441231),(991,1945617167940845585),(992,27808651491857247890653210),(1002,126458535723155),(1006,1646745),(1007,1139543211507310793),(1017,128656753188978),(1021,1026919683100868776),(1022,1945599024791339022),(1029,1085496714558021798),(1033,38884340833215619192012538881155252238),(1036,127558852821199),(1037,1121528813870399695),(1039,837749804301860922),(1040,1441184320109936669),(1042,1927573078255312922),(1044,981864992377716826),(1046,1008886590141939808),(1048,623997044324487282064988283088),(1049,7822338331537795268742),(1051,3394610777814538207261),(1053,1927573629823090714),(1055,9150670557827942850768),(1056,708167596529302768272017711126),(1057,4169450593402606714912),(1059,102265722650739),(1061,1135006073687965820),(1062,114363102224523),(1064,1117024664487215302),(1065,1085495068847743176),(1066,1121528813870399686),(1067,13355924648406880313355),(1068,127007485812883),(1069,1121523315976560841),(1070,127008761307271),(1071,9298280537012527595635),(1072,1080990918054822002),(1073,76171514199764861837590708),(1074,4169432588351288246304),(1084,57491484122092335728539755907505143818),(1094,1013423729169129617),(1104,126452830773345),(1113,2213820975621899239441),(1121,120407194837145),(1130,1532025),(1131,16980418674),(1139,792357794332256110349766451232),(1142,8264843959346414444571),(1148,1794169),(1149,136350045986846),(1151,127006076362867),(1152,15089945614031377539106),(1153,12322934001327489499206),(1154,8264929562378313613464),(1155,136355549855856),(1156,127008895525006),(1157,37782289436121743336136726),(1158,37783211921946417352228890),(1159,309519165923789306921090285597),(1160,10551947470165694996502),(1161,1085491219147604110),(1162,136354878718048),(1163,37222805712219426084036016719066816529),(1164,932357836364963985),(1165,3547457),(1166,4169401053256681381920),(1167,104576031409769848825667615),(1168,8264979067335235330075),(1169,1117015867118985368),(1170,16980418618),(1171,15302492313),(1172,3383599),(1173,193520556703775),(1174,8486484160886587252763),(1175,2535581004225145997741678519263246),(1176,8855473062466563088465),(1177,8855148803293056737310),(1178,1085463728873414795),(1179,720663361889640587),(1180,126458870571104),(1181,2213825487468602114080),(1183,34458075464564892649193490),(1184,539789007449265794708884676622),(1185,1026937277166174350),(1186,123155906789409),(1187,3481963),(1188,86446239720617418101612558),(1189,87971601817739),(1190,1441214006924009504),(1191,8855419025868775497821),(1192,2482463),(1193,1080949679992578107),(1194,1450153),(1195,136354878406714),(1196,8043618172539877081231),(1197,10551947470165694996494),(1198,10551974509357457203214),(1199,11142315338119512449038),(1200,2312459644815663563120083462258719),(1201,3579082725449796026397),(1202,309519770017737199617038344206),(1203,123706803478673),(1204,41875428490876228158385511650449162254),(1205,125359158288584),(1206,8634116677870720508108),(1207,8486340039104395264115),(1208,109962371203209),(1209,1364608281359892494),(1210,270241818246070289),(1211,4612122917622981722144),(1212,9298212975317508284491),(1213,127558852821167),(1214,2213825479221526577166),(1215,3121505),(1216,8117414163180929843339),(1217,3514721),(1218,8412728728487885799577),(1219,1445708812874547232),(1220,125359426871515),(1221,2213825487468333629454),(1222,67707963312575267686416417),(1223,264946674421302480245042307086),(1224,31738103154494604124217358),(1225,1292586425543950368),(1226,8486340039104395337843),(1227,1932159145617358880),(1228,436899745416740896),(1229,3383643),(1230,1117019166458757153),(1231,39881586512057762335782982190780121114),(1232,3416379),(1233,68916852337807882366197899),(1234,1085463728604979342),(1235,1134987379708313724),(1236,127007553347786),(1237,1139534415615557660),(1238,8043496567099238236206),(1239,1040456872141119647),(1240,1414221546486456346),(1241,15503605935),(1242,10551803340134145040398),(1243,16711565465),(1244,14315123807345938333762),(1245,102815075917971),(1246,623997044287575753677314777203),(1247,9799024774),(1248,4868288383930469227183953877917722),(1249,792676968012324879),(1250,96217939001483),(1252,113811198828698),(1253,3383631),(1254,1121528813869965393),(1255,3416411),(1256,9298280537558256320614),(1257,10588913037351588585514),(1258,24181431311140196295327758),(1259,24181431293125797785845777),(1260,62871780463815627174445190),(1261,564568667813843078033297686688),(1262,1080950781651591198),(1263,127558852591791),(1264,127005338452110),(1265,138550948626493),(1266,1035930179346415677),(1267,8265069173412978876431),(1268,2066251526631850164238),(1269,9298140911124588765262),(1270,127008291545235),(1271,932347939015483531),(1273,2170465435547780508135207559380998),(1274,138553901154425),(1275,8486340030308973068315),(1276,16711983288),(1277,12550865043),(1278,16174882992),(1279,8855446075509857976462),(1280,3481969),(1281,1135030266030686301),(1282,1080987070167130256),(1283,12322785372643577421855),(1284,936862535235281035),(1285,1441182670238515217),(1286,2066251534878657216526),(1287,96218677321870),(1288,70730204160228680669446282),(1289,12147957874),(1290,34156139382775536758947882),(1292,87421711761561),(1293,833263249520951440),(1294,8855364983772758269967),(1295,87971601817747),(1296,1135037413930401964),(1297,8523183924977911201818),(1298,2089335797133173826439968242941962),(1299,23879015370781403396653070),(1300,309517351944682996629378424861),(1301,11142315338119445266446),(1302,2213825487468602064910),(1303,8633913992245169733770),(1304,34458075586179676921987090),(1305,1134992876326101023),(1306,16644882547),(1307,1085492868750647503),(1308,1794162),(1309,113810192195719),(1310,37783101309053561758670880),(1311,3416427),(1312,1950091627960090666),(1313,131951059410991),(1314,14020088508102268911676),(1315,8892168412026620747834),(1316,1026944423991804051),(1317,126457931743375),(1318,126457931743366),(1319,125359426756812),(1320,13577366650333239574576),(1321,127007486197902),(1322,14094229639),(1323,125359158345932),(1324,15302631633),(1325,126458467917914),(1326,936862535503896711),(1327,132505044336841),(1328,981863889644167215),(1329,1040456872140988561),(1330,66498484090637877469454481),(1331,126457662562382),(1332,15302664396),(1333,1925234),(1334,8412728721890346262685),(1335,87421711687815),(1336,127006143471730),(1337,417831),(1338,7464550728467797728579036809797680),(1339,37222197420689303460929253647274082444),(1340,136353267212366),(1341,1532018),(1342,1950091627960090650),(1343,102815008792729),(1344,13577312604388663763017),(1345,1720521),(1346,264946977058585753522872246294),(1347,18136064199188913963876366),(1348,1292566082363932698),(1349,4612172457768638611488),(1350,828750303037988978),(1351,13356005721448725102666),(1352,1121528813870252208),(1353,2072690),(1354,11677868081),(1355,9187564045424129581225),(1356,1010265462141132823406800551968),(1357,1116979579207491614),(1358,3579028655864109285390),(1359,827016490425324027076103684110),(1360,15503868111),(1361,8486452635694028341363),(1362,62871780463815627778539664),(1363,119856365101171),(1364,126458467868762),(1365,3579082731498653351962),(1366,96217938993297),(1367,3579028681705518579744),(1368,123617277192007762168791065),(1369,37782510941179011878223904),(1370,14020088505352482938909),(1371,132506655146153),(1372,1585320400450560032),(1374,9187564043226448634056),(1375,1950127361886519325),(1376,125358218264711),(1377,614091105900292572028834799814),(1378,1121528262436192337),(1379,9298244509318241714380),(1380,1121528813870244045),(1381,1058460275534569670),(1382,123709823778849),(1383,34156139337732942140399648),(1384,8043618172539943247899),(1385,927827290380279867),(1386,8634004010904221769771),(1387,136904701657257),(1388,130875075059018910893596686),(1389,116010960339059),(1390,1657386792527724591),(1391,94904624852840169098043423),(1392,1080992019110232231),(1393,226505905635360),(1394,157786428899360),(1395,1121528814205984976),(1396,10551893412126692425745),(1397,1292583126337929242),(1398,15089999657227509891106),(1399,4612172457219889520669),(1401,37783101295536165739692064),(1402,104576695564619044209549341),(1403,15503868039),(1404,842269349062525062),(1405,119860660068467),(1406,194067560792096),(1407,8117414157133615824923),(1408,1589897669638586400),(1409,126454441336862),(1410,24181431311140196295327761),(1411,981886983818403975),(1412,34155069322960886986653713),(1413,123615100291544634567647238),(1414,1589839391898402848),(1415,4612208486017445355549),(1416,1441220603993825312),(1417,9298244509318174605513),(1418,1441220608355901472),(1419,14020966716625668972576),(1420,2213861508018545573910),(1421,34156139369251542462447686),(1422,1008892084880678937),(1423,55613945279942773631615007),(1424,87971601719431),(1425,1026944424126046322),(1426,113811266068615),(1427,13577366650333239771216),(1428,4612203982417885093917),(1430,1135033015212941530),(1431,544757697290793403921059741836),(1432,747788327911604677265011892262),(1433,1720391),(1434,14094033031),(1435,209463475404832),(1436,7383693401798483610300883088785451),(1437,436899745416740893),(1438,4612208489316651335712),(1439,127558852821031),(1440,1288072926217846801),(1441,8486484171884657164403),(1442,34156102444244244965670944),(1443,60148007565958772289036320),(1444,1080950781652107297),(1445,132506655146185),(1446,1040456873080995954),(1447,136904701657289),(1448,8892344039765488967711),(1449,15503999111),(1450,4612231007314788188192),(1451,120407261962397),(1452,436899195593818141),(1453,12349300883),(1454,8892357587952868163744),(1455,1085492869623152800),(1456,14315123789751940145186),(1457,4611951757196500664346),(1458,1026944424931295389),(1459,102266326540403),(1460,139104932921525),(1461,1441184319908610073),(1462,14905419600110645796898),(1463,3579078222949680152605),(1464,747778050270980265728945807402),(1465,1441253593973219360),(1466,1441220604195110944),(1467,86871888756769),(1468,136905372786864),(1469,12765556771658043711519),(1470,1085463729074946190),(1471,932356186829086859),(1472,1622099),(1473,34458075581661781965504552),(1474,1013397337870123150),(1475,1589821252104241226),(1476,3579082731498653696032),(1477,3579028681705518268430),(1478,8117409665079062012051),(1479,1072086299601811589398001868817),(1480,94905289007702009469853725),(1481,10551947455322220896270),(1482,114363102011527),(1483,8412701701392563749003),(1484,1657454962584191024),(1485,1117015863494377505),(1486,2213875027614258954266),(1487,8633913992245169840270),(1488,75264524642111064458494120),(1489,1135033560404377661),(1490,9150593983438124425377),(1491,37783101309046964621672465),(1492,15503655087),(1493,788210208669253766),(1494,981868288160776225),(1495,1008926719497068587),(1496,1441184319573041169),(1497,14295883911),(1498,267427390608980068933149515790),(1500,127008761307302),(1502,13289087122),(1503,15369437304),(1504,72543814313632103021019278),(1505,15369625702),(1506,125358487232654),(1507,936862535705018507),(1508,1630414672719790122),(1509,127558852665510),(1512,11806479189566281744401),(1514,1121528813870399654),(1516,1121528814205796553),(1517,927828394320977935),(1518,13577312602188029493265),(1519,1589803657770303514),(1520,8855148803294063091727),(1522,8855274911783164182555),(1523,1585335794820972573),(1524,12322934001327489499150),(1525,1859771),(1527,96218006151303),(1528,8412526042313250930856),(1529,810742502202261534),(1531,102815008710798),(1532,3579082714454679617562),(1533,39881383643373516288566959917022797856),(1534,5111736740245000817941403268407328),(1535,91270203826323),(1536,6862977020473640075402),(1537,123705729720467),(1538,8634058098081557733406),(1539,8264857502583775559738),(1542,1013411633064902808),(1543,6826106047575243325584),(1544,123705729695897),(1548,5111781306086415294320222111416352),(1549,12322906976431257542726),(1550,12322906976431257542670),(1551,8301958174457740894356),(1555,96217939001479),(1556,11946811527),(1557,1121523315976560825),(1558,72845455256518530608226440),(1559,87420973490319),(1561,109412078534791),(1562,62266099893248066233385094),(1564,127558852501670),(1565,1062978720112394410),(1569,932325396946477086),(1570,12987016787981905813536),(1571,132502896582795),(1572,1053944579802652841),(1573,8892141388778314014750),(1574,9298244509318174744777),(1575,1121528814205984944),(1577,9335174027362191507637),(1580,1085492868750647441),(1581,16108036281),(1582,18943669410322359421730862438394748962),(1583,1121528812594897041),(1584,13355929156955920621615),(1585,9298140884736309698590),(1586,8043694749126906568850),(1587,1013423729169260689),(1590,986380138286637190),(1593,96768768655499),(1595,129203220398110),(1596,129203220455454),(1598,37782510941179011878223901),(1599,4612208486565456117789),(1600,235851754471456),(1601,9298086833846011830353),(1602,72846414644858892733243558),(1603,11843372707404541820988),(1604,13356171399),(1606,126457662718035),(1608,16175112368),(1609,1548469),(1610,309519165923789313519502458912),(1614,101165808476307),(1615,10551893412126692392977),(1617,101166815002762),(1619,87421711687819),(1620,16712007861),(1622,932346289680801930),(1625,13355924648408021327914),(1626,9298244509318241714317),(1627,1058442681200779430),(1628,62871780364736984255660168),(1630,124806650757288),(1631,1026923531391565992),(1632,1026919682631073959),(1634,9150566931049000927325),(1637,1012654900665982928595003260938),(1638,1085463728873414798),(1639,842272647530389658),(1643,18777373921608059924081185396179214370),(1645,12349202567),(1646,842272647530389643),(1649,86869069873182),(1650,1026919682631098536),(1651,927840490828922958),(1654,8265123242997524987979),(1655,96218407903275),(1657,1008905284121591904),(1658,711654509138894875),(1659,225322920576877649162462814222),(1660,810742502202146832),(1661,1035926881885814886),(1664,12322780866295170981919),(1666,1441214007192444960),(1667,1621361843598065703),(1669,23878056036510077672480790),(1672,252227419736555537),(1674,86441553675605619815735313),(1676,122408351372412926619615298),(1677,123315045737123898500644930),(1679,1585329197751541792),(1682,5276039047450007519264),(1683,1040445877024596103),(1685,842269899086766219),(1686,106390084321065885076029457),(1687,932341891634380939),(1690,1085487920612253835),(1691,117570471193471488694116358),(1693,9187519005579498045585),(1695,1026944420635943057),(1696,1657386792259280913),(1698,7708172341677700124820318760296474),(1701,11584825526706189361181),(1704,9298276025712023183453),(1705,12322861933837510909966),(1708,1360184397399375886),(1709,122406174417886809864421391),(1711,1085491220019667089),(1715,66496823744058005491163275),(1716,11585037196439035723823),(1717,6368958896100940945220405467365416),(1718,127008761045097),(1721,131957033582760),(1722,9335174029561080225960),(1725,86441553765684210439553055),(1726,12349464745),(1728,11142306355109513519118),(1729,127558852329543),(1730,14206428078128464511811598),(1731,96768164479022),(1735,14020088509750865256508),(1736,1121528813870096557),(1738,1002758937318736161087940681743),(1741,1121528812259319953),(1744,1022608598670017849016742961166),(1745,10551893420373096783894),(1746,96218610016398),(1747,16644874355),(1748,8892357563211104788625),(1750,2914855805465093472273),(1751,101164868780166),(1752,1035908187906162803),(1753,126458870521952),(1755,34156139369260889183739936),(1756,104576695564622343550132250),(1757,9298140877039728304144),(1758,8265136755452319170704),(1759,1135039057962598461),(1761,123314123386407213708361757),(1762,309517351944682983435171766286),(1763,616566985867709923647262294045),(1764,37782510941178462122401809),(1765,8043708243427744768027),(1766,15503655081),(1768,136349106462736),(1771,32342123247850964247633937),(1772,9150639005139001606187),(1774,4612231007314721079328),(1775,166029410197518),(1778,136354475171936),(1779,1053967118582825098),(1780,136355213721630),(1781,8855491110951476633678),(1782,136354878177310),(1783,1080962878159519856),(1784,539769061058762446553242501160),(1787,9335174030110903369933),(1788,1026919682966642856),(1789,9150639005135377129515),(1790,6369300612288459074867893543829551),(1791,8855491099955487432747),(1792,7600896314764337471503),(1793,128658296430698),(1797,981883686357368922),(1798,9298275991627162722397),(1799,9298239962829606887517),(1802,8855139800492855271457),(1803,940910601039015841510602686524),(1805,9298140900131283918875),(1806,92369178402950),(1808,1117015866649149592),(1811,8117553796212875042955),(1815,1117024664487215311),(1816,9298212957725321977899),(1818,1657386792527921199),(1819,136355548913776),(1820,131956831314032),(1823,138553901154419),(1826,72846414748459278496555184),(1828,111527207249060129654824974),(1833,14508844018487257410519054),(1834,37782289436121743336136718),(1835,15503654958),(1836,12349341855),(1838,986376289995858059),(1839,127005942235274),(1841,136354878668890),(1842,1040456872140988555),(1844,120407261962387),(1845,9150512881256066572303),(1846,113810125045899),(1848,1441278881935360032),(1849,1040432679731060874),(1851,8043618171438351753274),(1852,8855148809893817745441),(1854,8486484144393913065499),(1855,102816350814342),(1856,9150666051479267565736),(1857,584378731421040985658298343599),(1859,1360149213027319846),(1866,842260551761551505),(1868,4612208489316584226848),(1870,6899798441129268748321),(1872,4464621025927287398432),(1873,120407194820742),(1876,111232981865750740873904160),(1878,1008919576832491553),(1880,11585361481450796834863),(1881,5829828728713110102049),(1882,87421510361227),(1883,4612231007314788180000),(1884,4612231007314721071136),(1885,16644923622),(1891,132502896591017),(1892,14161477779),(1897,10671570977),(1899,7637740263871517638790),(1901,4462655056206179551408873255616652),(1903,38884381549102805915778324874065657998),(1904,15503999145),(1905,8523179476360577040518),(1906,1058471271858823371),(1908,8634116679520659046607),(1909,37783101309046414865858577),(1910,85772108693537),(1912,1080947483117223969),(1914,5387097863744825597977),(1915,8855279415932480438384),(1917,1080980472493310064),(1918,954879131560116373),(1920,127005002678318),(1924,1080961228623446157),(1926,123705729720474),(1930,12765561280206010277919),(1932,136354878570574),(1933,1053965468711075873),(1936,34458075464564892649193495),(1939,1562782060006080538),(1942,981871586695659553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522499 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13413286050671 0x2afa026c27d0b5e 0x169c0c987630b92 0x21d443487e107ca) (w 0x172467a8b62820b 0x26cc2cb82a90326 0x260408282fb0bae 0x1d2c18185db060a)) (q (w 0x14c1308a931892 0x29ec13e826500ae 0x16e411e85af009a 0x246c2e48820820b) (w 0x1fdc2d387630326 0x21f447888a512f2 0x15c11e85b9020a 0xc144c08a3900a6))) (q (q (w 0xc0c1328a930bb6 0x9f41308c490e96 0x4160268a7b0b5e 0x41417d89b314b5) (w 0x9f41308c490e96 0x13451c8a7b0b5e 0x165c17082988233 0x9946238ba90e96)) (q (w 0x2a4c2eb8a7b04c2 0x4640e8c27d0b5e 0xc6c0e84119809a 0x41208cc04d0232) (w 0x46445a81d10636 0x1d2a082c04d1472 0x105c08285930d76 0x2a4c1308a210bae)))) (q (q (q (w 0x9f42d7804d14f6 0x4163c58672809b 0x9941a2829f0631 0x21341318411086e) (w 0x16bc0268a2108b6 0x14c529411984fa 0x1964132804d0b62 0x7462d7827d0232)) (q (w 0x173c0e883c11469 0x4662ab81191526 0x105c32c884d04c9 0x13408c85d90bae) (w 0x5ea026c5af04fa 0x72074c0e902ce 0x4660ff82111662 0x2a4c0e8c6391169))) (q (q (w 0xf242f241d38cae 0x1f9c34987a683c7 0x2eb40d681b5114e 0x35d212dc7c91156) (w 0x18f4549426183e6 0x22b462d857284cb 0x195454981fd04ca 0x107c00e427d8cae)) (q (w 0x9f408c82111252 0x196418d833104b6 0x22b40e988b10caa 0x229a13ec65704ca) (w 0x206444984b90eaa 0x16e428f86790c96 0xd441a981e30fce 0x25346828b6b069a))))) (q (q (q (q (w 0x2d3c26087c904b6 0x260c37d876b0566 0x84436e8929003a 0x22ac54981fd0232) (w 0x21ac32a88b1104e 0x22b40e986410cb2 0x9f418b865704ca 0x75c04e81928233)) (q (w 0xdcc0778bff149a 0xc644238adb0baa 0xcbc1ba83a319f6 0x196431e88cb04c2) (w 0x12e426084bd1526 0x335a0e9c64d0966 0x17541b9425b88a6 0xa660dc868a84fb))) (q (q (w 0x743d783e31231 0xacc15d889b0efa 0x1fb45ac81ab09e2 0x9841978cfb04fa) (w 0x238c40688bd0746 0x99446588e110e6 0x130425e81190c5a 0x193432a84b30972)) (q (w 0x33ca0d5c1d30cb2 0x6ac18b41d38532 0x9962258aae8357 0x6ac2b98c5b062d) (w 0x6ae32a8a9303fa 0x32a14fc3971c41 0x9fc1b743038236 0xca6041898e861b)))) (q (q (q (w 0x2a2a19cc1c10321 0x1e21a1c2a90b72 0x11d424243458a12 0xdd64d5867886e7) (w 0x174417b859106e5 0xdce12a8d2e85ef 0x22d21e4c8ed114d 0x17ca20bc7f50262)) (q (w 0x34a20fc5cf08b6 0x76a036c2c900da 0x147431684758dea 0x6e458e4485832a) (w 0x6b43f545098d16 0x142428c8a690f9a 0x19343194485890a 0x4c0dd882c8b4b))) (q (q (w 0x16be6a888c48b4f 0x1e022d8cca71065 0x237a2eac39f11aa 0xd341aa835306ea) (w 0xdd62ab85590736 0xac42fb847719f1 0x7e40fa81fb0552 0xb322ecc5570aaa)) (q (w 0x25ec03c8c911abe 0x236c33e86391032 0x7e40fa85530972 0xbc462e45db8aaa) (w 0x29ac42588cf0b76 0x12e446d863911ae 0x21c41ba8885105e 0x17540fc81fb03ea)))))) (q (q (q (q (q (w 0x742ad85db11a6 0x2a542a9855512f6 0x234c25c867d1d02 0xbc60fa85530bb6) (w 0x175615985d911a5 0x4ec3778a6b119d 0x2264438808d06ea 0x236c31c881914f6)) (q (w 0x175445585550aa6 0x154c4bd801d0972 0x7d41788bf30aaa 0x19f2178c1fb03f2) (w 0x236c47c82f10972 0x25ec19342f18972 0x7e40fa85550aa6 0x2bf41e5432783f6))) (q (q (w 0xcc462782990552 0x18f446d8bbf1196 0xbc445d85570c72 0x7ec0fc81f51096) (w 0x2efa1bac6651156 0x29ec1ba831b0c72 0x175631e8a3886eb 0x6ec55988ab1786)) (q (w 0xaa416387ad08f6 0xe6c2f68c91087a 0x22ec2ab8555073e 0x7e40fa884b05e2) (w 0x17661ba887103f6 0xcc44c186d30f99 0x27e418d837b0e06 0xd5417888bb1b4e)))) (q (q (q (w 0x7ec0fc81f51096 0x1f0457f87ea8bb7 0x13bc63e83e5048e 0x29ac4558b2d119e) (w 0xbc445d85db1472 0x7e40fa884b06aa 0x31c061889903f6 0x10f415482cd08d2)) (q (w 0x155c2aa85ed1922 0x7d41ba887106de 0x176400e81fb03f2 0x7fc0dc893a8187) (w 0x232c19885730f9a 0x18e431e88db177e 0x233c1238c910552 0x15542a9801d0caa))) (q (q (w 0x31e06182f11176 0xb1c23d863d1785 0xe6c06385ed1922 0xbc42ab8555073e) (w 0x12145a38898818f 0x232c1988bc30ae2 0x18e431e88db177e 0x22ac21e85550aa6)) (q (w 0x1fac2898677119e 0xd341a986790caa 0x155c2aa8559018e 0x2a4c06182f11176) (w 0x30e06189250186 0x33e2063cb670c91 0x6ec35081d3155a 0x22ec0fc81fb03ea))))) (q (q (q (q (w 0xe945a241d385e2 0xcc42b888990532 0x236c5df88cb1786 0x15542a986390c7a) (w 0x30c46982f11176 0x2a4c32a8119119e 0x6e42ee43758186 0xdec3e688990e06)) (q (w 0x232c18d83311032 0x18e431e88db177e 0x154c00e82b314d6 0x234c17888bb0aaa) (w 0xdd442583550186 0x21c40fc81fb03ea 0x12141938a6a890b 0x74c59b8a44890b))) (q (q (w 0x22ec51c88ab09de 0xd5406188d305e2 0x7ec0fa83751096 0x1214467887103f2) (w 0x2c842d841d3864e 0x1a843f58cf9143e 0xfac0ca81b30376 0x121446781d3003a)) (q (w 0xe6c43883751096 0x22142a483a1073e 0x22ec0fc81fb03ea 0x74e06188d305e2) (w 0x1a843e68a7f0fd5 0xbc445d81b90366 0x249446f41f583a6 0x1d543a08a010cd6)))) (q (q (q (w 0x112c33188cf03ea 0x18f446588191132 0x22ec2aa855314f6 0x234c0e9833505e2) (w 0x29ea061c01d0186 0x30e0e980c3064e 0x24c0e9ceb31059 0x2e1c29741f5872a)) (q (w 0x7ee06186ea83f3 0x21cc33082471c05 0x4ec57542f18c7a 0x1640bb43279222) (w 0x7246b34059809e 0x1ea46dd852e8393 0x65402c894486eb 0xe6e18d831080b3))) (q (q (w 0x115c52887431a59 0x29ac2a18618873f 0x144424c80788743 0x30c1d14485873a) (w 0x152606189268747 0x293a2a9c0c313b5 0x30c28545558186 0x58e06181628a17)) (q (w 0x11c22abc0c314d1 0x30c4a144718186 0x15ce06188308ab3 0x3a008c0c30021) (w 0x30c005400f8186 0xf0606183c08017 0x2d722d8c0c316bd 0x30c52c45d98186))))))) (q (q (q (q (q (q (w 0x1436061850c8bb7 0x2e5a28fc0c30a3d 0x30c56045e58186 0x17ee06189088bd3) (w 0x2f122fec0c30ff5 0x30c23646058186 0x18660618a3688db 0x2fc2318c0c312d5)) (q (w 0x30c65f46338186 0x19de0618a568c9b 0x34fa312c0c30c49 0x30c672467d8186) (w 0x1b4e0618e648d43 0x2922375c0c31645 0x30c77246ef8186 0x1d2e0618da88e87))) (q (q (w 0x88a281c0c30a05 0x30c5b242238186 0x89606182248f1b 0x34ea3d6c0c318b1) (w 0x30c0f547c18186 0xf1e06183c683d7 0x118a3e6c0c31bf1 0x30c0cf44638186)) (q (w 0x1fae0618cc0833f 0x1a4a3fdc0c310a5 0x30c30846938186 0xc606180308c23) (w 0x2af2417c0c31699 0x30c5d048318186 0x21360618a6c9067 0x2612429c0c314c5)))) (q (q (q (w 0x30c21a48718186 0x43e061810e886b 0x73a261c0c30985 0x30c38241cf8186) (w 0xa6e061829a8e0b 0x268a28dc0c30a35 0x30c4d748858186 0xafe06182be9133)) (q (w 0x165a061c0c31311 0x2bb41be45978c12 0x226e32c88668c13 0x2a3c44885a9048e) (w 0xe241c286d7147e 0x22ee31c888e9157 0x226e455895f1135 0x178c2b088d50005))) (q (q (w 0x16ec54787950ed6 0xa54433889b1122 0xe241c288ab12be 0xe2e1c7838b071a) (w 0x26a42f984110a91 0xe3e56483c0871b 0x226e1c3838516f5 0x3ee1c3838501f5)) (q (w 0x226c26e82411001 0x220a120c387070a 0x6940d487a30d26 0x2242455c8010b92) (w 0x1cbc2ab48cb9526 0x4c45c287e2919f 0xd4c5ce48d3824a 0x235e31d888e91ab))))) (q (q (q (q (w 0x7e246dc63b110d 0x232a0fcc387070a 0x6ec0fc88df89de 0x11c43d688830f46) (w 0x6ee21e8a391102 0x11c651c88df1101 0x11c40fc84b50531 0x7e651c88810a52)) (q (w 0x29ec400889b10cd 0x1f8c39a8c4d109a 0x13bc27b87611106 0xe241c2875f0b52) (w 0x28e44408891070e 0x213c1238a6b1112 0x29ec4338a6b1112 0x1f8c426880088e3))) (q (q (w 0x3ec1ad889b1106 0x1bf4376899b0f16 0xc6c154837b0df6 0x11c41088ba9190a) (w 0x29ec589886706aa 0x222451c88811122 0x12c4441437b94d6 0xdec0dd843d03f2)) (q (w 0xa641e541bb9526 0x1cec46d888f0982 0x2a4c44880fb1336 0x220c0dd8a391102) (w 0x6ec44388d70972 0x200445582f88377 0xbe40d287a283f3 0x28c0fc42999002)))) (q (q (q (w 0x22041c3838500ee 0x21fc53d88671472 0x4940c9880083f3 0x1d8439a84dd1136) (w 0x91c37c85a903f2 0xe1453588890fe6 0x29ec43383870712 0x21fc0628a391102)) (q (w 0x1cd441287e283f3 0x9042c48125032a 0x29ec43389c50322 0x90643f8a391102) (w 0xe144448a8f1195 0x29ac0dd888b0712 0x226c1bdc733128e 0x29ec43382411002))) (q (q (w 0x7e44278a391102 0x11c653587f28483 0x11c437c80a50481 0x21fc06281f9109e) (w 0x18ec2fd888683f3 0x7e4447887f0483 0x28c04982988a53 0xe1c1c2852900ee)) (q (w 0x29ec4338a391102 0x12ec3e2429990fe 0xbe40d481a11106 0x28e44408387070a) (w 0x1412294ca7b10ce 0x2a437c82e70dee 0x1dc2948801015a 0x223c120829910fe)))))) (q (q (q (q (q (w 0x1e5a0fcc87f03f2 0x2a4c4f08891047a 0x213c39b868f0276 0x226c39987211a02) (w 0x29ec4338a391102 0x8f61c2838303f2 0x221c31d84b9111d 0x1c844818883047a)) (q (w 0xe141c1889b0e66 0x29ec4338a391102 0x8f60dd888b03f2 0x273c26e81250325) (w 0xe0c44189030e3e 0x28e44408387070a 0x20040dd888b03f2 0x234c44041bb847a))) (q (q (w 0x200453d88671472 0x13720ddc1bb047a 0xe1c1c281bb06f6 0x3c320ddca391102) (w 0x137409887e3024a 0x273c44d8801070e 0x6ec03b842b0e3e 0x22041c2838303f2)) (q (w 0x8f653d88671472 0x8f444180fb1195 0x1c7c4e78a391102 0x7e40dd80770856) (w 0x2aba07dc3850706 0x6540df87a3089a 0x6ee1c28383031a 0x1be40fcc4c914a9)))) (q (q (q (w 0x5240a38145108e 0x6ec11ec0fb0296 0x2b24293888a8377 0x18e4443888f0782) (w 0xac405e87470c7a 0x6ec43f80ad109e 0x6540c9807701f6 0x8f40c681bf0f46)) (q (w 0xe0c13241bb9106 0xc3c42f423d870a 0x222c2c386591872 0x90607d82dd047a) (w 0xf0405980bf04d9 0x3bc0c9818d120a 0x130465482e9001a 0x3ec47f81bb0b0e))) (q (q (w 0x240c2908e7084cb 0x219c1a982651116 0xe141c1887f0482 0x18e4447863d110e) (w 0x220c0dd87e30366 0x3cc37c424181f6 0x9040628aa10da6 0x18f431c8887111e)) (q (w 0xac450640f381f6 0x214c42780770f46 0xc4c18d89b30bf6 0x221a120c31903fe) (w 0x3ec12082658c7a 0xa6631e80fa8483 0x196444885011b8d 0x8f60d9823d1116))))) (q (q (q (q (w 0x240c21289cd1115 0x219c41086fb1396 0x223c19587eb047a 0x21fc14c88870c72) (w 0xc6418d822b0482 0xe141c180f30626 0x6ec3f181b301f6 0xd4c6a540f39106)) (q (w 0x8ae13280fa8377 0xbe411ec0770bf5 0x20040d48387070a 0x906115888301e6) (w 0x904132c6611101 0xbe4132424190ce 0x219c120887f011a 0x20040d48387070a))) (q (q (w 0x26a2120c88301e6 0x198c12042658bb6 0xa66159838a8483 0xa64445881b1175) (w 0x8ac44485fb00ee 0xb7612080fb03fa 0x16e40ff8d59189d 0x28fc44585c317aa)) (q (w 0x1c7c14c888f0dbe 0x340404686390e4a 0x22240fe82dd10fe 0x3ec1c283830482) (w 0x90611580f31002 0x1dac2d48cef0bcd 0x112c38f89cb147e 0xedc445887f1206)))) (q (q (q (w 0xe0c31c888f17aa 0x8444418389070a 0x7f44bd857b027e 0x90442780fb0b36) (w 0xd5c5e542998456 0xd5e10882dd9772 0x1dc44589a50f45 0x21fc21589030102)) (q (w 0x1c9431c888f06ae 0x220c07d83850706 0x213c10880f31002 0x32da1abc22b0482) (w 0xcbc1c085fd0552 0x26cc5d4831b05f6 0x6a407d8639111e 0x84444180f31002))) (q (q (w 0x22241158241109e 0x3ce1ab891b0532 0x8ae1db84b10ab1 0x3cc07d84b91175) (w 0x3ee3a189a881e7 0x612120c2111771 0x332a043c0870272 0x17ca09cc0f30212)) (q (w 0xcbc42f42998f5a 0x9ac43b42fb8b1e 0xdee04a819286af 0x188a1c1c0a90bd1) (w 0x18b40cc83858062 0xe262348b94870f 0x19da1c5c1bf0de9 0x60a212c5230946)))))))) (q (q (q (q (q (q (q (w 0x24cc2f744a39512 0x148609d84a289bb 0x3400487b51869 0x68440b4523828a) (w 0x15660d688208a53 0x269a2d4c1b51415 0x170e3da8a6f194e 0x60a2f4c9511291)) (q (w 0x17be07981871b2a 0x1b0a37aca9311ed 0x1f4a37cc55b0966 0xb0412647338982) (w 0x24c2ab85be8ebf 0x294a219c43b0866 0x130471b443b9422 0x1d862608e2e8b7f))) (q (q (w 0x92a3cbc9b30039 0xdfc5b5833d0442 0x3cc48d868f0b2a 0x16562ea88e28497) (w 0x1e8e29686571c1d 0x42c2fc824b0e8e 0x494468883d01aa 0x1fc40ce815f10ee)) (q (w 0x57e0ab8811029e 0x60c357873b0f45 0x67409288eb02be 0x55c408814f0fe2) (w 0x23e447a415f8cc2 0x1ccc0af88c10972 0x39a0afca391c6e 0x9cc00e8dff011a)))) (q (q (q (w 0x2a84330889f03fa 0x21dc51c8e37092a 0x8846b540e78ab6 0x246c347837f06fa) (w 0x2341548a2c833b 0x2d456280cd1bfe 0x9cc5578e1d003a 0xf8c209840d1dc2)) (q (w 0xe941aa84e703fa 0x14344608661113e 0xf0455084af11ee 0x195c25e84b90982) (w 0x2f9451c8e37092a 0x34004887701ce 0x6042ca855b02be 0x1d1c2ff8a40816b))) (q (q (w 0x1fc47078be7167a 0x230400e85231bfe 0x2a8425c827306aa 0x46424a81fd11ee) (w 0x204451c8e370cc2 0x16542ad84d3016a 0x18b205ac66510ee 0x38dc0c685bf0972)) (q (w 0x28e405a819502be 0x26cc4db8648816b 0x57e265878c81cf 0x92e44f8c1d11d5) (w 0x47c59d89fb0bf1 0x230405a894f0fe2 0x6340e189c90e12 0x29f2139cc111432))))) (q (q (q (q (w 0x1d1c2fc813105ae 0x14bc135835701ce 0x253c13986a30166 0x70c0c988c10fe2) (w 0x6346088a19032a 0x2d4458800d0012 0x253c0d98bf881cf 0x9ce2fc87f110ee)) (q (w 0x51413984bb1181 0x2d407381251dee 0x385429640e78012 0x261c2674273929e) (w 0x260c1e5435789de 0x132e44c8e38881b 0x1dc020c31b0081 0x3b2456d8ef10e12))) (q (q (w 0x38e455088530bf6 0xcd407384cb003a 0x16560ca8a1e8997 0x5ba265c4cb08e1) (w 0x9f447b45bf8d5a 0xd5c6f783c10b4a 0x2ea418d832b065e 0x16fc71b8e39097a)) (q (w 0x65405a88b10a46 0x6fc0e086a31182 0x230213eca1f0996 0x1c2462e44cb84e6) (w 0x29ac35688eb003a 0x241c71b83250c76 0x132c41e84b911ea 0xcd42fc883b1306)))) (q (q (q (w 0x1f4c3f881ad0262 0x2d4073827d1162 0x12e471b45a581e6 0x28ac4758a6b0b7f) (w 0x7fc1be86fb1252 0x2ffc00e80770636 0x71c4b38191193a 0x20ec4c184cb0b4a)) (q (w 0x39c3e985f9035a 0x9f43f88131066a 0x36fa13ec0b51162 0x132e13e88770cb2) (w 0xdf4381898304e5 0x283452187b50996 0x27ec287831b03fe 0x64c00e819500ee))) (q (q (w 0x39c05a816b1376 0x230413e887702aa 0x21dc2df8a7a81cf 0x21c2073c0e704fa) (w 0x11642ab415f82be 0x92a139c2230a76 0xd1429d8a6b087a 0x2045a086b50e42)) (q (w 0x29ec2db80310f66 0x2d44588273113e 0x227a125c0e71022 0x2d445886e508e2) (w 0x21dc37a80e71022 0x7343d9819514f6 0xb9c189831b0496 0xd5453d88768497)))))) (q (q (q (q (q (w 0x1ecc459801c84e7 0x204471c80311446 0x57a13ec24b01ce 0xd5413e415f8396) (w 0x39c40888770b6e 0xd9c0bc427d816a 0x53407e81cb0b66 0x5e65c68c0c829b)) (q (w 0x7343848be11419 0x88c18d814d02f2 0x14144fd81ff041a 0xb8c135801d0a1e) (w 0x536073800904fa 0x743848be107d9 0x312460641799022 0x5e44d9865505be))) (q (q (w 0x39c40885b70636 0x2b1401741cb816a 0x23d434c82450cf6 0xd4444f89c10d06) (w 0xbd419083250d6a 0x5e468a88b30456 0x2ea400e8709015e 0x20f406a80090396)) (q (w 0x16dc43b88b111a2 0x1f4c05a80e71022 0x38e4079800d0f66 0x53447b86590496) (w 0x133471b402f8062 0x92a017c24b005e 0xbc5a486931c6e 0x146429d402f81ce)))) (q (q (q (w 0x2ce4659414d8aae 0x21c09c417987ca 0x2bd437a41cb8306 0x39c01788110fe2) (w 0x22c42df8a6b11d6 0x1e5a122c89f016a 0x2e4c046824b85ce 0x22c412287370d72)) (q (w 0x16fc05a88110fe2 0x227c073802f1cf2 0xbe2df84bb02de 0xbc37b84b9120d) (w 0x9cc47b402f8b7e 0x1a3c179833a848b 0x3a645558747093e 0x23dc12284ef0796))) (q (q (w 0x190453d88771526 0x6a405a88b101aa 0xbc46080e71022 0x23dc1228ddc81ab) (w 0x22c406a88f51526 0x39c40881a9016a 0x27ca06ac02f1182 0x3cc342424581e6)) (q (w 0x9f6079868684e7 0x1c3a179c0f30e19 0x3cc4dc434581e6 0x132e0798710893f) (w 0x19fa28cc0f30cf5 0x3cc09a45a581e6 0x16ce0798b0a826b 0x31722dfc0f31449))))) (q (q (q (q (w 0x3cc68c467b81e6 0x7a607981e88cff 0xfaa341c0f31a35 0x3cc6ad43eb81e6) (w 0x1a1e0798d368d0b 0x370a205c0f30815 0x3cc01f469981e6 0x1160798044807f)) (q (w 0x96a08ac0f30229 0x3cc54c425b81e6 0x1c260798b8e8d5b 0x23aa079c0f309d9) (w 0x2943b444ed94d6 0x1c3e0c08ad08e1b 0x542388c1810b91 0x7dc17241519d3a))) (q (q (w 0x130e28d84c285cb 0x21d228dc4c91541 0x1e8e43b887d147a 0x1ece40788b30f61) (w 0xedc0fd84a10bc9 0x1e6c158821a83f7 0x2d445bb421b803a 0x1a411d45e5872a)) (q (w 0x12241d186191546 0x297c51c8007110a 0x25d400e47c587f2 0x20344fb80a50fc7) (w 0xcde1fc8337086e 0x1f1419b84b30c31 0x21cc3d788e906aa 0x34d451c863d146a)))) (q (q (q (w 0xbc20fdc66503f6 0x1ffc19bcb9d14a6 0x1440928a3907f2 0xcdc3d047c582b6) (w 0x49451c83f91166 0x7ec52187c500a2 0x2e9c474433793c6 0x38e431e8e030f5e)) (q (w 0x8ec1fd843d0692 0x28e419b801d13c2 0x12c028805703f6 0x1c4c31e81208477) (w 0x24644f083cf0746 0x15c0928a3907f2 0xacc5b1412180a2 0x38e4178887311d2))) (q (q (w 0x4941fc863d14a6 0x740fd8a3900a2 0x56c2e4823b0242 0x66426688fa8243) (w 0x1c440ca818f128a 0x24c0518b768477 0x1e3a11dca390476 0x28b417881ff076e)) (q (w 0x745218a391316 0x7ec03b8093014a 0xbc64f181210476 0x1ebc40689f71165) (w 0x278c31e8a530326 0x95416a8c72866f 0x2784108822f15ae 0xb5618082d4845f))))))) (q (q (q (q (q (q (w 0x67c5708ca91469 0xc0612a82d518e6 0x1745078f091a5d 0xfe41e7822f0602) (w 0x8be51c866103fa 0xfe411783370039 0xbc411d81fb1472 0x1294273422f8242)) (q (w 0xfe421b84630912 0x486117812105e2 0x2dfc1e784ad1109 0x8be09083f9014a) (w 0x22141cb83b10865 0x1c551823b87f2 0xbf417442f19472 0x316c0ea831302f6))) (q (q (w 0x58c0fe88190ec2 0x12405184a10cc2 0x9944d4823b0126 0x54c11782f114a6) (w 0x28e41fc800d0242 0x48632b866503f6 0x231c3f48ab510d9 0x6a440b41fb8d56)) (q (w 0x12ec3ec422f918e 0x8ee40b87570a52 0xbc62a1861715ed 0x18540038b35145d) (w 0xbf65358c29041e 0x25a2180c47f05f1 0x289a19bc47f0926 0x2e2a1cbc9791c36)))) (q (q (q (w 0x1ee464189790106 0xfe645285c314d6 0x205c0468a6b066d 0x6e45b787f707f2) (w 0x7446387d9116e 0x12e4260847f0926 0x29ec257887d05fa 0x2aba1fcc0c5114a)) (q (w 0x17b446381db087a 0x212c16482830972 0xcc419789790c6e 0x22946448a391952) (w 0x10ce1d280c50782 0xfe4219864f1911 0x84413d43f994d6 0x212c16082fe84f7))) (q (q (w 0xf0217fc32b065e 0x18ec47e82ff0ba6 0x23f4197884b11d2 0x1c1217fc8e90c76) (w 0x2df431284b30ba6 0x3c12a82c100c6 0xbfc3c38daf188e 0x18ec47e83f90d76)) (q (w 0x26442f3406391d2 0x6540c842ff9c92 0x5640a389e287f3 0xafc60783128867) (w 0x23f419d86bb05ae 0x239c37d863b0dda 0x21f409283f90322 0x283c4748433028e))))) (q (q (q (q (w 0x56c0ac86670066 0xce02b80a113c2 0x23a4019863d14d5 0xce02b80a113c2) (w 0x23f2050c1c50869 0x10d6474863b0972 0x8861108269127d 0x684519867d0fb1)) (q (w 0xb1c642426986e2 0x9a400e44a58422 0x205c53d8477094a 0x1f62134ca6b0ab6) (w 0x12ec18d872701b6 0x7424e8ba9093e 0x1cc417c84490886 0x15b40d28b0506e2))) (q (q (w 0x23c44bc82690f72 0x21f446e855b14d6 0x205c53d8e1b116e 0x11c40b740db914a) (w 0x9a66b4801c834b 0xa9418b823103d5 0xfa61f488568887 0x684460867d0fa5)) (q (w 0x20440cd8b490352 0xd6412f86728337 0x6a60d487fe84bf 0x256a1acc5bb1b6d) (w 0x1d5224ec4ef1326 0x145c5d444a58e76 0x133622980f2895b 0x2ea24dc2cb0935)))) (q (q (q (w 0x395a05dc3810222 0x424139411196da 0x14a638487468a2f 0x10a654f87170851) (w 0x13042a1c6391735 0x170e07b87ca8adb 0x26ec60389371059 0x21ea19acb21066a)) (q (w 0x185418c46258c72 0x230c0138aa7166a 0x185625d80950362 0x64233ec4c9095d) (w 0x32230ac1950c2a 0x23fa064c0d10832 0xef4004867d0cca 0x76c0a4852481a3))) (q (q (w 0x18540ca8b21031a 0x1c46227898e8e0b 0x1e943d382890f61 0x7452181b50f42) (w 0x1dc05380f70b62 0x28ec0c881db00f2 0x1c1430a81951642 0x124c53581b5824a)) (q (w 0x63406883bd095e 0x12e451a40d1832a 0x185404a81db0513 0x2560ca819101a2) (w 0x65453581b50319 0x25604a8a39012a 0x18b44a287dd0a19 0x30e56680c3012a)))))) (q (q (q (q (q (w 0x346316856d1471 0x2a061c0950186 0x34c0bd823104fe 0xb2c091800a836b) (w 0x65401a80d300da 0xe544a2854900de 0x336a005c0950976 0x1c37f8167036a)) (q (w 0x25c06982cf0012 0x251403781950196 0x6a4436406d872a 0x1214005806c812f) (w 0x30c0048b35154e 0x65401a80cb0132 0xe544a2854900de 0x2541c380950976))) (q (q (w 0x1b625d83948017 0x34e04a80c38c46 0x18b4091c4b108d9 0x2c04a80d3006a) (w 0x2540918622806b 0x8c43e640d38016 0x34a0d4c2a5054e 0x18ec5cd40d38976)) (q (w 0xef413c81b58982 0x8c604a80d30c5a 0x25406981b50c59 0x2a4c32b84c8836b) (w 0x33b41f28f2c854b 0x16642ba853d0b46 0x3240f88077004e 0x4042dd830d06de)))) (q (q (q (w 0x59c53581771e36 0xd421e81950932 0x106426083d7128a 0x1eb40cd84631d5a) (w 0x1c11d8395096a 0x176c15281b504f2 0x8c425780090016 0x254069862d0a92)) (q (w 0x18b42608b9b11f2 0x9e201ac09501a6 0x13045cd863b14e2 0x25406980350c5a) (w 0x59e2648af68193 0x199431d80c904f2 0x13045cd8009006a 0xd604a80d30c5a))) (q (q (w 0xef4257849914f5 0x24332863b04f2 0x18b425a84c11736 0x3a2064c09501a6) (w 0x106401a80c911f2 0x176c26085491736 0x2c069862d128a 0x2e0ca8007012a)) (q (w 0xd624a814f09cd 0x3441c284bb01a1 0x6640e78b76812b 0x3b4a04ac0d1012a) (w 0x25604a800b1d46 0x130431c81b30fe9 0x15bc18340c98a12 0x3462578bff193a))))) (q (q (q (q (w 0x130406480d382de 0x14240d88195013a 0x2540b280f101de 0x34a064c1950322) (w 0x13046f280f101de 0x59406483f9013a 0x14240d88095032a 0x10da064c195031a)) (q (w 0x23c0c840d388c6 0x3260ca81b10192 0x8cc01c41b38716 0xe8a0dac0cb019e) (w 0x16542d341cf9506 0x6540d9894b0016 0x18e403c40c98192 0x3dc4a58ef48367))) (q (q (w 0x2c0ca8a1f0976 0x8c425d8eec8463 0x8ce25d80f68463 0x14ea118c2310191) (w 0x1e0a11dc19500f2 0x12e45668223035a 0x6b625d80f70476 0x12dc2ab84130369)) (q (w 0x274446800b032a 0x25409184bb035a 0x662064c2310192 0xc42e441998062) (w 0x12ec31141ad8192 0x12620d6c0c9035a 0xe7420a8419094e 0xdb41b5800e836b)))) (q (q (q (w 0x2c9c321866e8463 0x8bc1aa819b0b76 0x1e2c3b58a931736 0x306c38f89cb0c72) (w 0x25420d8097087a 0x12d43d683a51d5a 0x18b42608b9b072a 0x3c6a11dc0c9035a)) (q (w 0x13045cd823b0cb6 0x8ee06481ad0c5a 0x1262081c1030391 0x31ca0dac1b501e2) (w 0x742568211057e 0x1a4434b813b0de2 0x3c6c0e983e50b76 0xe540058a6b092e))) (q (q (w 0x9e4117847f0836 0x8bc1aa819b0c76 0x2a4c31684c11736 0x25140ca84af036a) (w 0x152425a83950f5a 0x3ab404b80950c5a 0x66e06481ad0476 0x18b41ca845d0a91)) (q (w 0xe820d6c0c90336 0x8be24581b58c52 0x119c311815f16ed 0x57e064819b035a) (w 0x26720cdc09f0039 0x18b20d6c0c90976 0x32406181ad0332 0x12e4260862c8187))))))))) (q (q (q (q (q (q (q (q (w 0x1e2061c0c30192 0xe8c20782650ada 0x12d406480950f1a 0x1bc412541998186) (w 0x100c1f284210b72 0x4940068a6b1e36 0x2e6c31c8ead0836 0x130442c834d012e)) (q (w 0x1bc0bb817f0976 0x65425f83a30332 0x12d40af80c9012a 0x32403680fd0186) (w 0x72036c0c90b92 0x66637880fd858e 0x26340bf89590605 0x6b61ca8945032a))) (q (q (w 0x6b431882650365 0x25425f80c302be 0x74c03084c11736 0xe544a2800b00da) (w 0x2ed20d6c0c90976 0x35c78d85b90552 0x18e403c8a6b0842 0x2444ac8ead003a)) (q (w 0x57c03b81f500aa 0xe8c04a841b012e 0x13045cd84b5097e 0x2c03681d300c2) (w 0x32425d8395128a 0x16e40cc85d681af 0x3c6c092842107ca 0x1e453581c900b2)))) (q (q (q (w 0xe544a280610836 0x9fc11886391d5a 0x32c06780370236 0x6b41a680d70d86) (w 0x74c1d18b9b00c2 0x13044a28395012e 0x1b425d84b5097e 0x32404a800b032a)) (q (w 0xe1c061855b02be 0x16653d80378192 0x16602c856d0c59 0x16602c84bb070d) (w 0x1492036c03701f2 0xdc02c806d0976 0xcd40a8818c80db 0x16400581950362))) (q (q (w 0x11d2005c06d006e 0x164036800b14fe 0xf6a005c195006e 0x1440be403793ce) (w 0x3401c8107019a 0x18142574059800e 0x25609a8b6c80db 0x7204bc2530039)) (q (w 0x2c341e540c38b3a 0x32e2bd83ba8193 0x229a067c5930039 0x3b8474040d79242) (w 0x35c5b188c68237 0x57e05a876882a3 0xa520ccc1a91751 0x720d6c2970ea6))))) (q (q (q (q (w 0x2b946bd81b39446 0x21ec3fa835309e2 0x251431c88b5118a 0x6620e9c70f0302) (w 0x15120ccc211095a 0x29ac0cc8a2300ee 0x6044a289e30e1e 0x7d60e984231526)) (q (w 0x2b92118c3250ab1 0x43f788bf09e2 0x1ac451f89a10a8a 0x25144a486b50db6) (w 0x742ad8a6b0302 0xd14088837e8003 0x6ec18d82ed09fe 0x2b9455c84fb06a6))) (q (q (w 0x229c43587e70b6a 0x1cec6ef80011152 0x1abc4d086db0df6 0x2344a486b10d6a) (w 0x251421181f5003a 0x1eea000c1d30302 0x289a088c077134a 0x23bc09f83e5074a)) (q (w 0x259447e41bb83fa 0x4440dd81d38caa 0x7d609d84230422 0x23bc6ec83df15bd) (w 0x8ee00e887b0276 0x26844e78a3f03a6 0x740468d7b0d62 0x23145cd887b03ea)))) (q (q (q (w 0x74e0c08639116a 0x1a046398017137d 0xf543d082c7002f 0x386c1088a6b10ea) (w 0x26920fac0d70276 0x21d43d0873100ee 0x8442778a6b034e 0xe5a129c86d10fa)) (q (w 0x60472a83371666 0x662132c31b0846 0x29ac132827980ee 0x2a4c0fa82531752) (w 0x74c54941f583a6 0x1e84532854884a7 0xd34535887507aa 0x13bc5aa872300f2))) (q (q (w 0x35c09d8e1b10f6 0x21d2132c423024a 0x3ada13fc86d1b72 0x258445f88ef0f3a) (w 0x273c535837104fe 0x94c13281850d62 0x6040fa801d011a 0x74c00084230ab6)) (q (w 0x31cc0f240018016 0x26cc25682e70c22 0x2c6200ac211002a 0x16cc28c833b01be) (w 0x1c1c0ef83e9002a 0x260c55c849f0d06 0x1bec38186ed0f2a 0x29ac18d88af06fa)))))) (q (q (q (q (q (w 0x22a4413855b1752 0x13f427c886b06aa 0x1a1c19e4015916e 0x1bb44208a2b003e) (w 0x2c5437d86af1252 0x1d1c55c849f1be2 0x28b415682ab033a 0x23453588af048e)) (q (w 0x13e427e8015003a 0x2a4c45b835516aa 0x21ac45488270846 0x4453841b116a) (w 0x6ea000c18103a6 0x108c32a82110222 0x195411d40158c72 0x1ac44d089cf147e))) (q (q (w 0x18e400a801d1af6 0x1fd200ac6250276 0x273c3c5803100f6 0x25d43588dd11342) (w 0xd54511801d1af6 0x5409d863911fa 0x5600580010c4a 0x7e1e384ad0665)) (q (w 0x28a43f041bb9892 0x21d45d4831b0376 0x1141e183ae8377 0x1bec0858d01183a) (w 0x16a41588d110e4a 0x1f0c1df87a10e12 0x37143f083c70062 0x21f40dd801d011a)))) (q (q (q (w 0x207443a83e51526 0x54535855b10de 0xd5451141bb8002 0x4ec0c080db03a7) (w 0x8ca06dc4231526 0x2a4c1b88e55064a 0x74046896111de 0x156c0c081bb01b6)) (q (w 0x400a8a6b0846 0x14742b5878c81b7 0x17942e484770a76 0x5453580db032a) (w 0x1f2200ac0010302 0x6041d481a1078e 0x6863878a2281b7 0x36c5d48c49003e))) (q (q (w 0x2a4c45b835514d6 0x21ac00088b50c72 0xc43d3401f802a 0x23412389411b5a) (w 0x22dc1aa801f003a 0x22bc06d886b1526 0x445a863914d6 0x2c44234001802a)) (q (w 0x7e09d81d2802b 0x5e1638211002d 0x13c4572823d1369 0x6ee0008a7881b7) (w 0x282403780bf01d1 0x25b47228ee90bd6 0x2e72074c469076e 0x3a4722834d0552))))) (q (q (q (q (w 0x1fd46eb8dd108d2 0x23144778dd901b6 0x740fe81810c72 0x90455b86250276) (w 0x36e32a81fd0376 0xedc72280bf1549 0x3a6232822b1772 0x6ec12080db0a0e)) (q (w 0x36e0c0865503fa 0xf2c0e9c983051d 0xd5400e81f58db2 0x21ec47e813b003e) (w 0x36c119c639118a 0x8ec23280fa8477 0x3ba42ec40fb8376 0x3a623284b101d2))) (q (q (w 0x36e06d80fb0ccd 0x7845dc40fb9526 0x22944f58b548377 0x91c19287aa8477) (w 0x12ec44e87e501ee 0x8ec44a8a6b0062 0x7c00e88b30f4a 0x1ba445283551146)) (q (w 0x36c000818110d2 0x15e44f0424181f6 0xbbc40f8253814a 0xe24504881e84cb) (w 0x1ddc166427f88d2 0x2a941788315046a 0x3a425d8e4513b2 0x1d1c1e5886d08ca)))) (q (q (q (w 0x7413f87a10e12 0x6041db86f704ca 0x29ac43e881d10de 0x3ee06d80fb0482) (w 0xbbc09f825303cd 0x1dc18084ae84a7 0xedc4d4843907c6 0x18642458aa084cb)) (q (w 0xbc418a427f84ca 0x2fc16680af0eee 0x39143a78de7046a 0x8ac07484bb0b62) (w 0x1bdc1db8a6b08ca 0x9fc12040e9905e 0x74406dc0fb01b6 0x1bdc12940fb9526))) (q (q (w 0x7445358235876e 0xe2453042419126 0x1d3c03b8829145a 0x1e9a129c01d0872) (w 0x10f423485310a52 0x1bdc07488a704a6 0x22a44138181076e 0x90400e8247003a)) (q (w 0xd540e88a6b115e 0x444980fb116e 0x600580db10d6 0x36e08d865503f9) (w 0x38dc07dc6af0949 0x29e406d801d1af6 0x18e447e40db9bca 0x112c24e4241803e))))))) (q (q (q (q (q (q (w 0x23431c8e3711fa 0x94c120801c84a7 0x36c6f2800114f2 0x36e000862503a2) (w 0x302087c655021d 0xd3c5008d41078a 0x182c35a83ed06a2 0x256c15d844f13ae)) (q (w 0x211409d87bb0f6e 0x35ec0d0801c8183 0xd4c73886fb0d5e 0x23d406080310fea) (w 0x189453c86390ab6 0x3060e880db0002 0x2a7206dc1cd021d 0x27fc22b810f80ee))) (q (q (w 0x6620d0c8c50f6e 0x13ac205409f813e 0x1d1c3ba852d03c6 0xacc54e803f08a6) (w 0x7441a78e7083a3 0xfb4357823f0df6 0x17ec03b895b19ee 0x68404f801d0566)) (q (w 0x8cc0fe86690b36 0x23141db8e2f0276 0x38dc46c8845116a 0x304000855b0c72) (w 0x1cbc0fe409f8c4a 0x18e41db8e2f0f02 0x304000809f0343 0x3061db88ce813f)))) (q (q (q (w 0x27a0e8c0930ed1 0x2440f3409f8016 0x7c37a423385e2 0x23ac2ad8961003a) (w 0x227c43b88b114d6 0x8e2120c09f0002 0x8445d489b30c26 0x112c129cea1003a)) (q (w 0x9fe434887b10da 0x2754147c2790039 0x4ec2ad83e512c2 0xb2e0cc801c854f) (w 0x112c1538a6b11dd 0x31ca167c8a3118a 0xbc40f286790506 0x3124173860d0bfa))) (q (q (w 0x26cc478834d0472 0x7c5118ba9095a 0x3a84153801d0422 0xa0e535813b0896) (w 0x66411c82e70465 0x741088ba91366 0xa0c45f899f12c2 0x4ec2ad818114d6)) (q (w 0x8ce13f82cf00f2 0x8e60f684eb0689 0xd54141ca931149 0xc0637d8e7105db) (w 0x37c16d82730dcd 0xacc0428adf03d2 0x29ac44e8199003a 0x256c48880770032))))) (q (q (q (q (w 0x208c18086af0dda 0x6613f82cf0466 0x22d4453871704a5 0x90404f80010032) (w 0x7a6018870e8033 0x12b462484bb0665 0x7a41e642339752 0x113c1d287a1095e)) (q (w 0x1c9439b84271a02 0x7470082b3007e 0x207443a83e50466 0x29ac120818110de) (w 0x1ee20f4c09f0032 0x39c458489e30062 0x90400f8a9312f2 0x4ec04f801914d6))) (q (q (w 0x17343f7425383d2 0xd4c718843d0fa2 0x2dd467b8ea9064a 0x2344a68d0511de) (w 0x94c00e89610566 0x1ad43578a010df6 0x6453582410ab6 0x256a129c1e9013e)) (q (w 0x7a41298d7b051e 0x94e119801c83d3 0x1bec376833d048e 0x1ba444e82ed1ce2) (w 0x9040c081e910d2 0x7a604f801914d6 0x1e9a119ca6b0465 0x191c45b8bdd01b6)))) (q (q (q (w 0x1dd41a683550e1e 0xfc5168e530a8e 0x74159808d048e 0x21ac45a88af0466) (w 0x7a441388a91126 0x6453580010482 0x1dc0364019813e 0x23ac11a801d03ba)) (q (w 0x21dc1db88510a82 0x26440f406d8ab6 0x115c21c874f0f42 0x8d400e8ea1087a) (w 0xedc37b88510a82 0x23f206dc87b10da 0x27c53541e99526 0xacc02f894c8467))) (q (q (w 0xd3c11a801d1bb2 0x1b6c37d8e7106a2 0x23642ad86b50d5e 0x8f44ae4241908a) (w 0x1b406d88c50482 0x604000809f0032 0x5f43f442418466 0xd341a98c65009e)) (q (w 0x1dc5ce8a530876 0x118c0ee82470952 0x3a842ed8227117e 0x99400e843d0566) (w 0x9041db86f7046a 0x1b406d813b0466 0x27c000855b0302 0x77400e406d8032)))))) (q (q (q (q (q (w 0x8ac11a807701b7 0x29ac2ad887711d6 0x1b540ff886083bb 0x12ec03b801d077e) (w 0x89e535822b046a 0x3762119c35503d1 0x256c19e80770332 0x39c437d86af0dda)) (q (w 0xfb2119c13b0466 0x7407b82b3064a 0x8ac11a84bb00ee 0x774113813b0466) (w 0x27c000806d14d6 0x264414406d8032 0x115c3a784390f4e 0x26600e8ea1087a))) (q (q (w 0xfc4d487631791 0x8ac258807702c6 0xacc1238099114e 0x15044578235003a) (w 0xedc37b88510a7a 0x22a443588b51162 0x40c0806d104e 0x1c32000c019013e)) (q (w 0x4040e440198156 0x6005800080db 0x5610880150331 0x1ab204cc6610001) (w 0x2ae18e809f8d12 0xc741038b6d1315 0x260c35641018642 0x1b2408084cf0e06)))) (q (q (q (w 0x42c09c85a504e6 0x2ac35b410186aa 0x2ea45b988fc82c7 0x46c00e41c98cae) (w 0x43e21e810e83bb 0x89e0fe8b4b0a15 0x17fc5118dd91219 0x23f43fa8c190256)) (q (w 0x278c095c1810c72 0x2640008625044e 0x4fc299422789d2 0x1fd41da8ae5136a) (w 0x8ce31c8a79118a 0x112c285890f11f9 0x8cc46288ef0fea 0x189431c8a791c6e))) (q (q (w 0x13a404c81fd044e 0x7f45a542278002 0x4fc00e42338132 0x23bc47e83b507d6) (w 0x18e471b88d9118a 0x1434119862503fa 0x26400082270a26 0x2113c1810a86)) (q (w 0x383446242338cae 0x8cc4f186390256 0x9a2095c0990c4a 0x19c418d85ff1752) (w 0x246c347878b099e 0x23bc29687470e7a 0x195c31c88fd06aa 0x1c9448d81c88467))))) (q (q (q (q (w 0x2b6c27383e30856 0x84409283a50222 0x133a088ca23027e 0x72637d873b0156) (w 0x33421e84271396 0xe8c08187d70072 0xfdc02a804f07c6 0x211446c81531c4e)) (q (w 0xa7c23780b88207 0xd40a783ff0826 0x4040c340b98ef2 0x2a743a381330d72) (w 0x111403687d71256 0x3c1758b6d0cfe 0x138c1d187ad00d6 0xf40a981030912))) (q (q (w 0xab41558b530172 0x36b45168dd10552 0x44400e8dd9011a 0x231447e83550466) (w 0x18e453c88d9108a 0x7f455b86570ab6 0x16c517406b8c4a 0x1ac095406d93c2)) (q (w 0x2d2c0008099044e 0xa4a035c09903fa 0x23415984a51252 0x228c46288f51bb2) (w 0x7f408d8639003a 0x1ae005806b0132 0x7f442e89ed0ef1 0x2e604c80010242)))) (q (q (q (w 0x4845dc89ed03c1 0x18e405c410390ba 0x451c806b0173 0x4ae2498aa080d7) (w 0xfa0a7c75d1455 0x89e00e808d0566 0x72119c4110be5 0x14546fe4017802e)) (q (w 0x36b46e881cd0fea 0x44400e8dd9011a 0x195c2d888fd06aa 0x7f40c08b4b0a06) (w 0x44631c887b14f2 0x28b41aa865711f9 0x746ec808d0566 0x21ec08888f50236))) (q (q (w 0x40fe863914f2 0x451c809900d6 0x451c80b90016 0x1ae5b3801c8003) (w 0x228204cc4f1106d 0x197a05cc01d16ce 0x1bb44cd878b0c02 0x4461aa86fb0dfa)) (q (w 0x28d208dc71506f9 0x42c28b42418002 0x9a6000895684cb 0x6a213fc13b1cc5) (w 0x83c614831705c2 0xacc04682fe8353 0x6a60d4801c851f 0x2a4a0f4c24103d1)))))))) (q (q (q (q (q (q (w 0x9f439642cf8482 0xb3c4fa427d890e 0x120f4c00103d2 0xbbc00e40058302) (w 0xb6e1208a38859f 0x133c5ba80df0441 0x268437d865f067a 0x4ec1aa86b10d5e)) (q (w 0xbae1208a6a8443 0xbb61aa8ddd1271 0x244a17fcb250039 0x1b943d743018b02) (w 0x170c3f683250062 0x16c425d853909b6 0x1ebc01887ec8607 0x241c2dd860b15de))) (q (q (w 0x108c1f280790606 0xc0e31d88ad06aa 0x1d2403b80a501b5 0x2b0c1d883b90602) (w 0x2eaa06dc8ad08ca 0xbbc63382a300b6 0xacc3d7801d057a 0x16ec1bc82a90576)) (q (w 0x3c643f980db120e 0x22b41768ddd0606 0x19a407280050c76 0x4134827f06aa) (w 0x612082eb03d2 0x1623284610601 0xf2a000c2db0001 0x36e357805b8e76)))) (q (q (q (w 0x17f20f4cae50309 0xc4c18b82e10412 0x1bac3a184368413 0x600580008483) (w 0x9a657385cb0781 0x22943dc8e1b0efd 0x2ec64f427f918e 0x2dd43d087c30102)) (q (w 0x2ee48d86b90d36 0x35c00f83550fc5 0xdd4495886d114e 0x2ec5ba8868857b) (w 0x9fc15e87471236 0x11ec13682a90982 0x1954134843d07ae 0x12cc3d640bb8002))) (q (q (w 0x2ec0008269057b 0x2cbc2f482948177 0x130400e81d517b6 0x314c3f58d910582) (w 0x105420c82a90452 0xe741368df70b9e 0x7fc2c381810782 0x7f4333800117aa)) (q (w 0x2da441942298176 0xaf42c380230936 0x278c4cc80f484d3 0x2341cb42c19406) (w 0xd544c542db914a 0x8a4134866685d7 0x41205dc0010176 0x5fc37e8a0313c6))))) (q (q (q (q (w 0x194418d830504de 0x72082c62b0616 0x20cc59785930582 0x8c0ea810510c6) (w 0x2a441548cb50ae6 0x2b1c1ce8ae70b72 0x13042c38a9314d6 0x4549818104fe)) (q (w 0x21a41ea8874820b 0xaa45ba87a110d6 0xe8c3a3826d1236 0xa142b5827f1256) (w 0x2a4c082843d0732 0x405d8a6b0302 0x126c3598832820b 0x41400080bb0046))) (q (q (w 0x278c30d80f48177 0xaf405d417f9406 0xfa05dc001020a 0x2b7a082c6df1bbe) (w 0x1ac417c89a10c0e 0x23ac50e8d7b07ca 0x8a60c0889f10ee 0x9b635e876500f9)) (q (w 0x8a20d5c2110355 0x9b40f142298caa 0x1bec11f8321063a 0x1abc72983ed1402) (w 0x256c22082b30d6a 0x229c06b88c10b86 0x21b441588b9112a 0x8a438b426d93ce)))) (q (q (q (w 0x1464079852c8453 0x1abc4c189110212 0x1bec38180850112 0x208c37487c707da) (w 0xacc4a6889710d2 0x3ce0c0844b08a6 0x2e744cc823f0471 0x12042758aaa8473)) (q (w 0x8e41a886890996 0x1f1c0798321063a 0x225c43488230dd2 0x112c22884530566) (w 0x9b438b82290302 0x19040c081ab003a 0x426080bb0ab6 0x35c32a803681e7))) (q (q (w 0x16dc50e8a9c806f 0x1d9c03e42298302 0x208c3e3813900be 0x414700808d010a) (w 0x2b742a682f504ea 0xacc1dd894d1a0a 0x21041e084050452 0x246c36f86b91402)) (q (w 0x60449587470e82 0x6ac00e80370982 0x1a8201bc55b0302 0x3cc01b407d84ae) (w 0x1b6201bc0010176 0x21dc1aa801f0a66 0x39c2079c44b11ee 0x22944f583550222)))))) (q (w 0x3cc0d5c89f10d2 0x107473840f38e2e 0x231c4608355003e 0x8a64368895114e) (w 0x2ea4150832b00f9 0x179c59382a910ea 0x1f6108857b0b1e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,36271648864107700828045351),(2,623996742093032377857737351310),(5,33),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(10,69823066979068951737270387),(11,1085494513521016878),(12,8855369496720516964464),(13,1085463729074856075),(14,1425454),(15,69821923006170618342408223),(17,1121528813870252205),(22,74961665912306421380268167),(23,131956496031856),(24,15100780689),(25,9297947230505981272188),(26,990912328102027411),(27,5132021625729912069624814656290847),(29,75262938014921055301386375),(31,1072086298937728802744458010638),(32,6826047434801738416142),(33,237501021814816),(34,1022662088029581465168818470943),(35,9187564045425672847533),(38,1941675),(44,20098011675439123163007810833927713608538002653323),(45,1855551772463685664),(47,50180425894265383641185104880162127906),(49,9298244507115392565362),(50,936862535705043083),(53,102263642021934),(54,70730683757550851216162958),(60,121510666289266),(61,940939013525403965817992208413),(62,61149538703047320055557634658100969530),(67,10551947481160811274251),(74,2028466281170160629202035841130502),(75,102815948431406),(76,3579078218551633723421),(79,58488567363354082089591988814730248224),(80,1085491219952558233),(85,479138343840596640478122039811007288967193),(88,927828394523099279),(90,131956093378672),(92,8486340009965256450094),(93,596756922666759280339043221535),(94,1950085030084870158),(96,129208120254671),(97,1085470326144426030),(98,16711803015),(99,74962256289192570038149217),(100,4612122917622981787680),(101,8596691698438226960416),(103,1121528812326428718),(104,614088082700065600848090259570),(105,954876934013198478),(106,1080944732324888602),(107,8265123232001669980187),(108,539789010548616072404778049552),(109,1292601819042373664),(113,4169401053257620783118),(114,136355147202666),(115,131952066846832),(116,5030634338628317917907953732796530),(121,343044507381955941214475429150813180919839),(122,5111746643766496111482519551737903),(123,15100739608),(124,123707608785053),(125,1292595221972508704),(126,132503030603822),(127,66497856869814173953056908),(128,766324105029919325252477713650162229626105352857483067402),(129,127008761405647),(130,130869909538296972857040910),(135,7711383090885768241178),(136,794795288396265130347641397279),(137,126455783997583),(138,15053052125886106181711),(139,1661872248266997774),(140,16980508762),(141,4612208495361817772064),(142,9187487451241826639968),(144,14698537099),(145,15101206673),(147,16711565481),(148,16712016038),(149,127008291545202),(154,14942272545964605792262),(156,15089589791725851959306),(158,7018308004812538888719964559761467),(159,127008761233583),(160,132503030833198),(161,126457663045779),(166,139103322112160),(167,13392818115112010563598),(168,41875225666774143691723367617107591199),(175,1080984316354281584),(176,37782879822005744863281169),(177,32155801483845605906637766829781402243802780155936),(179,1040451370489012339),(181,12550791327),(182,1116995523670302840),(183,126457662824562),(184,32341680530503392922173457),(185,62871116281940435107168392),(186,102816686530715),(188,7383693401798483610300884095459404),(191,23021427558810024340741826355375743807255386382368),(197,106692315775975040398090319),(203,29319845682389375690997777),(204,15503581326),(205,113809185431598),(206,1072090532096617398152219410464),(207,8633913994994620162220),(208,9150666051479200718963),(209,616566985867709923647262515232),(210,15436243058),(211,3579082724898160984081),(212,78074386202670),(213,2810220604472983070428982715603467078740475935),(214,91282754872004453815599118),(215,8855364976076176875535),(216,123155772473377),(217,8522666010470135365658),(218,9187514493733734596722),(219,2271877479334687806636249575604240),(221,8523413689378851078278),(228,560806111901621871709405732570926497923097),(229,8296213657101981575848109505986585),(231,14228799692),(232,72543186786529536023511152),(233,106689917456018088499822607),(237,123155504037921),(238,1117024664487215150),(239,194621209362531),(240,91819019944070),(241,61146921975065661993044060364001869858),(242,98416089710726),(243,124804368777350),(244,3579082699059637731342),(245,810744151738220686),(246,14905419600110310195234),(247,99515601338502),(250,20771520151431603353855772458764984346),(252,981876537786687603),(253,7707939643711617854771332781965404),(254,15705333875),(258,1324083581899038726),(259,1324114368224616454),(260,101166815215730),(261,279803768724034196522601160718),(265,127008761045127),(267,1035923583082487942),(269,747786512751789650471989526542),(272,5821361075715926374433263121063959),(273,15101304989),(274,8892389088408227872910),(275,1072108666463707118485828272159),(276,41875550217525732436824035897945358367),(277,127008694198414),(278,126455515504777),(279,1121522765348094066),(280,1441218405171699737),(281,1085481873164558512),(282,70730683825116391237083250),(283,101715027239046),(285,623987673857604203093976121376),(286,15503843343),(288,1058469621382889586),(290,264949393471234821048244518918),(293,127003458945070),(294,9187564032779745624237),(295,41210814413745933865844880046157168666),(296,10994736881380184383498),(297,9150639029881436323886),(301,279804675603033005058632851490),(303,114859537981668596111482906),(304,1139547611030405301),(305,1053937981860438154),(306,14942015839136175546378),(308,1139547611097522321),(309,131953946124400),(312,981871590654828571),(313,1823976541990764550),(316,15503581199),(317,1121528813870031023),(318,34457485285838776661262342),(321,113258020094030),(324,15436882035),(325,71333560175304735051579531),(327,4169428075405744922655),(332,1085497266796888209),(333,1013396787845799966),(335,136354475909272),(338,16980271250),(339,4685518901114616277078642467799071),(351,810745251450986635),(353,37782326473739374294351901),(357,15503310894),(359,1053956124741525550),(360,131953275027600),(361,1058442130840871051),(362,1080961229093437584),(365,41875428490876228158232359573955805215),(366,136904701501606),(368,12148170866),(370,66498742295524109997809816),(371,12013690994),(372,837768498751094899),(373,37781108794956482624094222),(376,1053967119388041330),(377,1787984033285242952),(379,9335174030107010637969),(381,9298280536462503256179),(382,102266326540402),(383,113811265740846),(390,1135011022429913265),(401,91270136619150),(403,27506087995559712257204246),(404,264946674421302480245042307089),(412,123705729720462),(417,8744553896798023278624),(420,126456320385082),(427,37782510941179011878289440),(428,309519165923820841466545692704),(429,940939013525403961419945697309),(433,9335174032310597722319),(436,623988277582909994478114914452),(441,932341891634405515),(443,898782251622495135889449672765),(444,37783396483989134968750112),(445,87421510361223),(449,13892837511),(453,10671595665),(454,8892371089405028728985),(455,136905372786895),(456,4169432579003828789280),(457,1080977165501472815),(460,1008923428546789520),(461,11946737721),(463,309519165923789312967666040849),(465,14228750536),(470,1657386792527716369),(473,1058442131310518414),(479,1116994972370288697),(480,2040012),(483,132506251927705),(484,8265123215508995792923),(485,1585335794821455904),(487,113813011112078),(488,1117015867118993560),(489,131957033328807),(490,37782879903088132489469969),(492,8855486617253091852491),(494,5111746641952664380945541043281967),(496,932341339932188702),(499,29319845736435871566487583),(501,309519165923802827065821356064),(502,2066251526631850197006),(503,12175328519691929477130),(509,76171182131349388753494155),(510,113263389532298),(518,1932112966128984096),(523,9150566931048664883227),(527,1139543210769096880),(530,1135030266232520908),(532,6774919089568719059797132448415758),(535,75264524642109966758838415),(536,8117553796213210562703),(537,1134994527674785853),(538,138553901981820),(545,810744151738204302),(559,1035923582545551507),(561,116562259992721),(565,842268247806033966),(568,13892739186),(569,8892141388779454971934),(572,123705729630353),(581,14295916658),(584,117112149532786),(587,14161174642),(590,309514329630138465305336471566),(591,1747451636638908488),(593,18136064199188913963876374),(594,1855545175393820704),(597,465519862336850895076083253388),(598,15503630511),(609,1121528813467205789),(610,788217906391654539),(611,41875550200192758055287337251053502480),(613,1837523629186318408),(614,117269973917192983598030929),(615,1441220604195176480),(618,55916988558237004380626976),(622,5111761497232397998807281349951518),(624,1085495067303846033),(630,131949046661226),(642,126455783997574),(644,123155772538913),(646,121510733349021),(647,12550717587),(652,1751918947952836614),(653,1040451374582743155),(655,139103053611165),(656,27505276271257128777539606),(657,927837191421534355),(659,1585329197751205905),(661,132505983885488),(665,95662813470735),(666,309519165923766794971609792538),(667,8855491084563197567006),(671,9334975834338937225364),(672,129208120270962),(674,38884462676264130927638662805811617806),(676,1671321),(681,68009899709672679297040544),(682,15101190348),(683,1843404),(687,114363102126219),(705,12765583798203610259485),(706,13577366650333239713809),(708,96217939026059),(713,1121528812326477993),(715,623996742093032377855052742828),(725,12349513875),(727,9298276029017134923869),(728,132506252443808),(729,15089702383366206349318),(731,8855419042361449373723),(735,255045873156951779398740230154),(736,940906974040123966614305194043),(737,10201333784),(738,1058442681200550027),(739,11946483758),(746,1794151),(747,1135039063399415980),(750,1932106369059119136),(752,34155991763780352463994912),(759,1002817873374779577945752330262),(760,6774948801943641015287354764525582),(764,1080966175620202557),(765,15503843470),(766,98968060395688),(772,1012731670813146644380595273760),(775,991347),(776,1085466478256726191),(779,124808731189362),(780,132505379938511),(787,87420772114478),(793,810744701695393960),(794,37783211944481457986469920),(795,132506722082992),(799,224308426063974),(802,8633913987295756763182),(804,1117024664419352673),(806,102816351092904),(809,37782510941175713343291418),(814,76171514199766513923522731),(815,11585118278274758623263),(819,1135035763589070963),(821,13577366650333239574575),(826,9335174030106943537182),(827,14832779468),(829,2312459644814519774913871722438690),(830,119860056178803),(834,14942074387581001416719),(835,14351832620417824284678),(836,15089887040847405711394),(837,123155503128600),(838,3514655),(839,3547451),(841,136904298438801),(842,93469629595694),(843,9298167939323516395550),(844,15052993577442286829597),(846,433321934195562130005075165210),(847,3318039),(849,1080987069696835665),(850,97318390079534),(851,8855274878243026100282),(852,12322933991431280402446),(853,9298240005718076661856),(854,123323420671525002857275424),(855,3383583),(857,1121528813870030962),(860,3547423),(861,16711590002),(863,7637740264971633303691),(864,215512333041766),(866,309514329630111443708645998618),(867,3186983),(870,3350823),(871,93468018221102),(872,3219755),(873,127007485845643),(874,4169216388078565064718),(876,2535585955985303143781221217329166),(877,3481903),(879,3547439),(880,9187564044322335940742),(881,34458075442046894512341010),(885,123709085573234),(886,3383611),(887,123708951330963),(891,127007485747314),(892,1121523314701435022),(900,130869909533786226404089873),(901,3219811),(903,981886983817388059),(904,2292177231887023076820097089806350),(907,8855419053355559501905),(908,73751411801025943633633427),(910,113810125045895),(912,3481935),(916,109412398870107956041179215),(917,41875550224929795667250472380984057888),(920,264946977058585738679398121486),(921,136905304703000),(922,3514715),(924,711649014735487006),(927,131953543487632),(930,1558330689396105298),(932,1035908187906162790),(933,1085466478256726161),(934,797232803033186448),(935,7674777888649368551563),(936,3383655),(938,1585329197751590944),(941,5801323809674264364125649811922976),(943,9187564032779745616045),(948,1080944184179867760),(950,8265127720761850642528),(951,4169450606595873783822),(952,4169432591649756012561),(955,136351858401432),(956,1116972981198831736),(957,1053922586415644778),(958,3579082731498116702239),(962,788221754682327186),(965,3416445),(968,1117019161894559803),(970,3383659),(971,15503605806),(974,9298212975316300472413),(975,126456387977363),(977,5111761502068100979982040536834080),(982,132505379938449),(985,579403696268572454282546380826),(986,87421711704209),(991,1945617167940845585),(992,1121523314701451409),(998,98967926169768),(1002,126458535723155),(1007,1139543211507310793),(1013,98967590600871),(1017,128656753188978),(1021,132506722214088),(1022,1945599024791339022),(1029,1085496714558021798),(1033,38884340833215619192012538881155252238),(1036,127558852821199),(1039,837749804301860922),(1040,1441184320109936669),(1044,981864992377716826),(1046,1008886590141939808),(1048,1121528813870358728),(1049,9187564043223227007144),(1053,1927573629823090714),(1055,9150670557827942850768),(1057,4169450593402606714912),(1059,102265722650739),(1062,1013424278790725789),(1065,127007485845649),(1066,1121528813870399686),(1069,1121523315976560841),(1071,9298280537012527595635),(1072,1080990918054822002),(1073,76171514199764861837590708),(1074,4169432588351288246304),(1084,57491484122092335728539755907505143818),(1130,2176931996571732779034),(1149,136350045986846),(1151,127006076362867),(1152,15089945614031377539106),(1154,8264929562378313613464),(1155,136355549855856),(1157,37782289436121743336136726),(1160,10551947470165694996502),(1162,136354878718048),(1163,37222805712219426084036016719066816529),(1165,3547457),(1166,4169401053256681381920),(1167,104576031409769848825667615),(1169,1117015867118985368),(1172,3383599),(1173,193520556703775),(1174,8486484160886587252763),(1175,2535581004225145997741678519263246),(1176,8855473062466563088465),(1177,8855148803293056737310),(1178,1085463728873414795),(1181,2213825487468602114080),(1188,86446239720617418101612558),(1190,1441214006924009504),(1191,8855419025868775497821),(1193,1080949679992578107),(1194,1450153),(1195,136354878406714),(1197,10551947470165694996494),(1199,11142315338119512449038),(1200,2312459644815663563120083462258719),(1201,3579082725449796026397),(1203,123706803478673),(1207,8486340039104395264115),(1208,109962371203209),(1209,1364608281359892494),(1211,4612122917622981722144),(1212,9298212975317508284491),(1213,127558852821167),(1214,2213825479221526577166),(1215,3121505),(1217,3514721),(1221,2213825487468333629454),(1223,264946674421302480245042307086),(1226,8486340039104395337843),(1227,1932159145617358880),(1228,436899745416740896),(1229,3383643),(1232,3416379),(1234,1085463728604979342),(1235,1134987379708313724),(1236,127007553347786),(1238,8043496567099238236206),(1240,1414221546486456346),(1245,102815075917971),(1246,623997044287575753677314777203),(1247,9799024774),(1249,792676968012324879),(1250,96217939001483),(1252,113811198828698),(1253,3383631),(1255,3416411),(1256,9298280537558256320614),(1257,10588913037351588585514),(1258,24181431311140196295327758),(1262,1080950781651591198),(1263,127558852591791),(1264,127005338452110),(1265,138550948626493),(1266,1035930179346415677),(1267,8265069173412978876431),(1268,2066251526631850164238),(1269,9298140911124588765262),(1270,127008291545235),(1271,932347939015483531),(1275,8486340030308973068315),(1277,12550865043),(1278,16174882992),(1280,3481969),(1281,1135030266030686301),(1282,1080987070167130256),(1283,12322785372643577421855),(1285,1441182670238515217),(1289,12147957874),(1290,34156139382775536758947882),(1292,87421711761561),(1293,833263249520951440),(1294,8855364983772758269967),(1295,87971601817747),(1301,11142315338119445266446),(1302,2213825487468602064910),(1303,8633913992245169733770),(1304,34458075586179676921987090),(1306,16644882547),(1308,1794162),(1309,113810192195719),(1311,3416427),(1313,131951059410991),(1314,14020088508102268911676),(1315,8892168412026620747834),(1317,126457931743375),(1318,126457931743366),(1322,14094229639),(1326,936862535503896711),(1331,126457662562382),(1333,1925234),(1335,87421711687815),(1337,417831),(1338,7464550728467797728579036809797680),(1339,37222197420689303460929253647274082444),(1340,136353267212366),(1341,1532018),(1344,13577312604388663763017),(1346,264946977058585753522872246294),(1347,18136064199188913963876366),(1349,4612172457768638611488),(1350,828750303037988978),(1352,1121528813870252208),(1353,2072690),(1354,11677868081),(1355,9187564045424129581225),(1357,1116979579207491614),(1358,3579028655864109285390),(1359,827016490425324027076103684110),(1360,15503868111),(1361,8486452635694028341363),(1362,62871780463815627778539664),(1363,119856365101171),(1364,126458467868762),(1365,3579082731498653351962),(1368,123617277192007762168791065),(1369,37782510941179011878223904),(1371,132506655146153),(1372,1585320400450560032),(1378,1121528262436192337),(1381,1058460275534569670),(1383,34156139337732942140399648),(1385,927827290380279867),(1386,8634004010904221769771),(1387,136904701657257),(1388,130875075059018910893596686),(1389,116010960339059),(1390,1657386792527724591),(1391,94904624852840169098043423),(1393,226505905635360),(1396,10551893412126692425745),(1398,15089999657227509891106),(1399,4612172457219889520669),(1401,37783101295536165739692064),(1403,15503868039),(1404,842269349062525062),(1405,119860660068467),(1408,1589897669638586400),(1409,126454441336862),(1410,24181431311140196295327761),(1411,981886983818403975),(1415,4612208486017445355549),(1416,1441220603993825312),(1419,14020966716625668972576),(1420,2213861508018545573910),(1421,34156139369251542462447686),(1423,55613945279942773631615007),(1424,87971601719431),(1427,13577366650333239771216),(1428,4612203982417885093917),(1431,544757697290793403921059741836),(1438,4612208489316651335712),(1439,127558852821031),(1441,8486484171884657164403),(1445,132506655146185),(1449,15503999111),(1450,4612231007314788188192),(1451,120407261962397),(1452,436899195593818141),(1453,12349300883),(1456,14315123789751940145186),(1457,4611951757196500664346),(1459,102266326540403),(1460,139104932921525),(1462,14905419600110645796898),(1464,747778050270980265728945807402),(1466,1441220604195110944),(1468,136905372786864),(1472,1622099),(1473,34458075581661781965504552),(1476,3579082731498653696032),(1477,3579028681705518268430),(1480,94905289007702009469853725),(1484,1657454962584191024),(1486,2213875027614258954266),(1487,8633913992245169840270),(1489,1135033560404377661),(1490,9150593983438124425377),(1491,37783101309046964621672465),(1493,788210208669253766),(1495,1008926719497068587),(1496,1441184319573041169),(1497,14295883911),(1500,127008761307302),(1502,13289087122),(1504,72543814313632103021019278),(1507,936862535705018507),(1512,11806479189566281744401),(1514,1121528813870399654),(1516,1121528814205796553),(1517,927828394320977935),(1518,13577312602188029493265),(1519,1589803657770303514),(1522,8855274911783164182555),(1524,12322934001327489499150),(1525,1859771),(1527,96218006151303),(1529,810742502202261534),(1531,102815008710798),(1533,39881383643373516288566959917022797856),(1534,5111736740245000817941403268407328),(1535,91270203826323),(1536,6862977020473640075402),(1537,123705729720467),(1538,8634058098081557733406),(1544,123705729695897),(1549,12322906976431257542726),(1550,12322906976431257542670),(1551,8301958174457740894356),(1555,96217939001479),(1557,1121523315976560825),(1558,72845455256518530608226440),(1559,87420973490319),(1561,109412078534791),(1565,1062978720112394410),(1569,932325396946477086),(1570,12987016787981905813536),(1571,132502896582795),(1572,1053944579802652841),(1573,8892141388778314014750),(1581,16108036281),(1583,1121528812594897041),(1584,13355929156955920621615),(1585,9298140884736309698590),(1586,8043694749126906568850),(1587,1013423729169260689),(1590,986380138286637190),(1593,96768768655499),(1595,129203220398110),(1596,129203220455454),(1599,4612208486565456117789),(1600,235851754471456),(1601,9298086833846011830353),(1603,11843372707404541820988),(1606,126457662718035),(1609,1548469),(1610,309519165923789313519502458912),(1614,101165808476307),(1617,101166815002762),(1619,87421711687819),(1620,16712007861),(1622,932346289680801930),(1628,62871780364736984255660168),(1630,124806650757288),(1634,9150566931049000927325),(1638,1085463728873414798),(1639,842272647530389658),(1646,842272647530389643),(1649,86869069873182),(1651,927840490828922958),(1654,8265123242997524987979),(1659,225322920576877649162462814222),(1660,810742502202146832),(1661,1035926881885814886),(1664,12322780866295170981919),(1666,1441214007192444960),(1667,1621361843598065703),(1669,23878056036510077672480790),(1679,1585329197751541792),(1682,5276039047450007519264),(1683,1040445877024596103),(1685,842269899086766219),(1686,106390084321065885076029457),(1698,7708172341677700124820318760296474),(1705,12322861933837510909966),(1716,11585037196439035723823),(1718,127008761045097),(1721,131957033582760),(1725,86441553765684210439553055),(1726,12349464745),(1728,11142306355109513519118),(1729,127558852329543),(1730,14206428078128464511811598),(1731,96768164479022),(1735,14020088509750865256508),(1736,1121528813870096557),(1741,1121528812259319953),(1744,1022608598670017849016742961166),(1745,10551893420373096783894),(1746,96218610016398),(1750,2914855805465093472273),(1751,101164868780166),(1752,1035908187906162803),(1753,126458870521952),(1757,9298140877039728304144),(1758,8265136755452319170704),(1762,309517351944682983435171766286),(1764,37782510941178462122401809),(1765,8043708243427744768027),(1766,15503655081),(1768,136349106462736),(1771,32342123247850964247633937),(1778,136354475171936),(1780,136355213721630),(1781,8855491110951476633678),(1782,136354878177310),(1789,9150639005135377129515),(1791,8855491099955487432747),(1792,7600896314764337471503),(1793,128658296430698),(1797,981883686357368922),(1799,9298239962829606887517),(1803,940910601039015841510602686524),(1805,9298140900131283918875),(1815,1117024664487215311),(1816,9298212957725321977899),(1818,1657386792527921199),(1819,136355548913776),(1820,131956831314032),(1823,138553901154419),(1826,72846414748459278496555184),(1833,14508844018487257410519054),(1834,37782289436121743336136718),(1835,15503654958),(1836,12349341855),(1838,986376289995858059),(1839,127005942235274),(1844,120407261962387),(1845,9150512881256066572303),(1846,113810125045899),(1848,1441278881935360032),(1849,1040432679731060874),(1851,8043618171438351753274),(1854,8486484144393913065499),(1855,102816350814342),(1857,584378731421040985658298343599),(1859,1360149213027319846),(1866,842260551761551505),(1872,4464621025927287398432),(1873,120407194820742),(1880,11585361481450796834863),(1882,87421510361227),(1883,4612231007314788180000),(1884,4612231007314721071136),(1885,16644923622),(1891,132502896591017),(1892,14161477779),(1899,7637740263871517638790),(1901,4462655056206179551408873255616652),(1903,38884381549102805915778324874065657998),(1905,8523179476360577040518),(1908,8634116679520659046607),(1909,37783101309046414865858577),(1917,1080980472493310064),(1918,954879131560116373),(1920,127005002678318),(1930,12765561280206010277919),(1932,136354878570574),(1936,34458075464564892649193495),(1939,1562782060006080538)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522499 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe940cc807701c5 0x2804113807d13be 0x13bc29787470e82 0x2074435887d10ee) (w 0x7c299419990de 0x22c447b8227893a 0x4ec13c8a9c8473 0x7407d8d7a847f)) (q (w 0x260c49540fb847e 0x8fe1aa8e710e06 0x66411c80fb116e 0x3ec0d5889281f7) (w 0x401b822901e6 0x1a9c43440378176 0x744b084ec81e7 0x156c44f88f7003e))) (q (q (w 0xfac535889c81f7 0x225c452801f003a 0x1c5c07980fb0896 0x17846b6801c8333) (w 0x21d44808b710a82 0x1ca458b835f04a2 0x1e543c58e71010e 0x77c48d86df0d72)) (q (w 0x1b443a3873b0e7a 0x1b0431f852f0e16 0x21f4434887709de 0x19040c0886f103a) (w 0x23c20d5c55b0002 0x77e53582a7044e 0x7e00f8a951565 0x3ec00f81df1149)))) (q (q (q (w 0x8fc458401f8356 0x66400f886b116e 0x2ec01b8a930452 0x14bc4bf85c0803f) (w 0x2ee1f2877c806f 0x28fc48f860302f1 0x13043e740fb939e 0x1d9407d86b10396)) (q (w 0x2ec27582f30996 0x18f470188c9106a 0x10fc222813b0bbe 0x18bc1b586788177) (w 0x36946668633009a 0x1fb417b801d058e 0x13c43d78077011a 0xf9c58289d509d2))) (q (q (w 0x4ec31e8e0307ca 0x19541a48a670176 0x16aa05dc0010cd2 0x16ac0f740fb8656) (w 0x2d9c33382250b8a 0xc6c3d7801d1afa 0x133c0d3808d0552 0x1dc31e8a6716ea)) (q (w 0xd5427786d90222 0x2ec1a4813b1c7e 0x164c62f86328177 0x12bc012817282f3) (w 0x11fc0be8a4d1496 0xf045c4810700de 0x1cc4092816f0982 0x5e400e8e010a8a))))) (q (q (q (q (w 0x1aec43a8a4707ca 0x10f422687a114d6 0x1e443e84ef10d2 0x960c08a930966) (w 0xfc0c283ab0129 0x21bc0c08e01140e 0x25635c8869103a 0x1eb40b9c2c702f1)) (q (w 0x1aec43a83d50f42 0x2c5c04a801d14d6 0x1cf448d89cb0f16 0x9429787470e76) (w 0x13bc43488730966 0x274a012ca9310fa 0x38c416d8d7b0ac6 0x22944788063003a))) (q (q (w 0x2565498a6b11d2 0x5cc2c9875f19f1 0x97c05541738d76 0x26843c5873b0642) (w 0x130441c88cd0fa2 0x395439886b10d5e 0x5cc00e808d1af6 0x29ac277813b034e)) (q (w 0x164c3af8ce682f3 0x69e20686f28333 0x7412381ab867a 0x4ec0bc889d0332) (w 0x5e653586bb06aa 0x5e421e8bdf0a5d 0x2541aa84ef0966 0x7c05d80250276)))) (q (q (q (w 0x7c55440258002 0x11340b94095804a 0x1eb40b940bb887a 0x1c3a0bcc7a702e7) (w 0x41c54e812506d2 0x5e405b808103aa 0x1aec0c084c10176 0x13043e441798002)) (q (w 0x66645488270156 0x28ac10185b30d59 0x1bec3578929030a 0x6743a38199099e) (w 0x91c51682ad0556 0x5bc0bc801d011a 0x209c45680790966 0x22dc1aa88931152))) (q (q (w 0x29ac457886b1526 0x94000801f012a 0x25632a8e3e804b 0x35ec35784a51c71) (w 0x6665ef8c4482f3 0x2541aa84ef1c72 0x72e53383490276 0x12944cd8c8d123d)) (q (w 0xd2471c8e0303bf 0x299a0f7cb6714ce 0xd240f7801d02f2 0x2aa4012801f0396) (w 0x72e5358179803e 0xd64297855d0315 0x21d4549887d09de 0x21cc434887701e6)))))) (q (q (q (q (q (w 0x23dc17e81de8317 0x3c9c09e41df91e2 0x13bc0cc813b0302 0x4ec54981df06aa) (w 0x2584470413d8316 0x1c840d68a9f0ace 0x35ec04686b50db6 0x4f60c5813d003a)) (q (w 0x133c4888f210cbd 0xadc48d86b90d1e 0x291454587930572 0x22944f583551bd6) (w 0x2a4c44e889f112e 0x7c0e5818b027a 0x7aa09ec179004a 0x15a20c5c3b31b4a))) (q (q (w 0x1dac0ce87510b42 0x2a041028b1b0eea 0x127c365857d074e 0xae4147868704e6) (w 0x4cc09b8843056e 0x22c1d580e28267 0x4cc2ee883a8333 0x16ec27e84f90332)) (q (w 0x2a4c45b8355006e 0x1c5c44988b110d6 0x22bc45688271152 0x940bc813d14d6) (w 0x36cc5354025803e 0x245a01bc025003e 0x1a240db84cb0892 0x13d42798243163e)))) (q (q (q (w 0x128c18d831d0642 0x22e4415890b150a 0x1ea2099c355114e 0x4cc1108ae902e6) (w 0x21b414684c10f96 0x22fc06b88a71172 0x88429041338bbe 0x4cc00e875b048e)) (q (w 0x12cc54988c706aa 0x225445c886d0302 0x4ce00088bf114e 0x2c7c32f82b91705) (w 0x1ac418d82431342 0x244448584a3064e 0x38413e413d86aa 0x21c39a808b123e))) (q (q (w 0x4f4110883b12b6 0x231c1aa853509e6 0x225445c882b1526 0x4cc4608ced114e) (w 0x35c01b88bf1b66 0x7e00f802510da 0x1c945bc82a90209 0x1fac011843d140e)) (q (w 0x7456b8bd51952 0x7f42b883a512f6 0x7470080258b0e 0x21bc0c081fd12f6) (w 0x1984000858710d2 0x198400f40379472 0x1f41d28116810f 0x1dd203ec97b027e))))) (q (q (q (q (w 0x74159866b007e 0xfe40e886f00fa 0x15c1ac84e909cd 0x1b4517857b15b6) (w 0x74108897b13c2 0x21f401f80771c02 0x21c43a81fd0cae 0x21dc43480010302)) (q (w 0x28e400f803701e6 0x53c6304037803e 0x942a5854f119a 0x25ec0ff801d011a) (w 0x161c33081fd17aa 0x960008037003e 0x24ec01fc2a916f1 0x7fc00e824700af))) (q (q (w 0x7f444e8bd512f6 0x195c45283550cc2 0x400f80250b0e 0x2f940f44025806e) (w 0x22e32b801e80fb 0x143462289e31601 0x4143ba40f389d2 0xacc57985e711ba)) (q (w 0x2d44234117811a 0x1b476f40b58422 0x3cc071807713c2 0x4fc1d28adb016a) (w 0x42c681fd0422 0x13a4286807c816b 0x383c0f4407d8302 0x57a079c18117ca)))) (q (q (q (w 0x7dc02c413396a6 0x3bec21085d7050e 0x33402a84e70912 0x1c01c806102a6) (w 0x166084810080ab 0x139c56d81ff1b0a 0x13043e9805507b2 0x3cc099803d02a6)) (q (w 0x28b41548a4300fa 0x23444e88dff06aa 0x7f456b855b107a 0x7404680010b1a) (w 0x940458087016a 0x45a02ac01f006e 0x2d400e80550896 0x9401b801f0af6))) (q (q (w 0x72202ac0870116 0xab41558da30d5e 0xd5401e8a2d00b2 0x37fc47b81330fa6) (w 0x7f42ad883d11a2 0x1d1c3aa4059811a 0x153403ec10500c3 0x16422582b3022e)) (q (w 0x25ec00e84c1011a 0x22c043805503fa 0x9401b801f0002 0x13e430f825a80ab) (w 0x385c3378b2714ea 0x25ec3c58a010af6 0x39c400e86fd0e02 0x22941aa83eb0b76))))))) (q (q (q (q (q (q (w 0x19840fe889d0cae 0x154411889f112e 0x28e401b801f004a 0x27dc0f44025803e) (w 0x13414c40378302 0x1ebc3a48935058e 0x15626f8a4c809b 0x5ec0bb83091df9)) (q (w 0xfdc0a9806909ce 0xdc28087ec80b3 0x2dc0ea8058810f 0x1d24259804d0746) (w 0x134040808680b3 0x12cc0c088e900b2 0x130402a863d0002 0x195c25e87d516ce))) (q (q (w 0x136000801f004a 0x2654423822d0199 0x1ebc15487ad00de 0xd540438dad145a) (w 0x18f470188e9048e 0x12cc1d186610faa 0x13400e808d097a 0x9432b83490002)) (q (w 0x32a40f5404d803e 0x36941518d7304aa 0x210c3d782a90122 0x23a41aa85bb174e) (w 0x380c71c844b0cae 0x18f45b387490cc2 0xcbc6be40558faa 0xd2402a800080b3)))) (q (q (q (w 0x1560268025003e 0x311409b840707dd 0x6144af8be90e36 0x24a44e580450e8e) (w 0xacc25281050d5e 0x20d402a801d011a 0x134c31e8e391192 0x7c012804d0692)) (q (w 0x7c51c802514ce 0x2f641a185f4804b 0x136274850d0b22 0x161c4bd866103f9) (w 0x91c01f8a2c80ab 0x744f38661117e 0x195c463835500aa 0x21b4000801f0302))) (q (q (w 0x240408a403f804a 0x187430f8b270bc6 0x1aac4bd866f0af6 0x20ac33088bf03fa) (w 0x1bf43c588951172 0xd5473887011402 0x21b400f8657118e 0x156012803f1182)) (q (w 0xacc4af8661117d 0x24a402a801d13ce 0x231c1aa8e710df6 0x60401f88c10cae) (w 0x36cc012886d003e 0x7e00f8a39004a 0x2c3c27b85ff0585 0x22741ad87e4804b))))) (q (q (q (q (w 0x14c41e58716807f 0x2060f381ba80ab 0x1342045c12113da 0x2a842508619071a) (w 0x268401f409193fa 0x360a01fc78b139e 0x2f7435481ff0af6 0xfc45240b5852a)) (q (w 0x34b443b403f9126 0x2de43587a110fa 0x21ac3d082b5073d 0xfe01f886881e7) (w 0x1dc415a80831b01 0x45625e86f88203 0x22d208bc35b1159 0x1ee43d88fd00f6))) (q (q (w 0x72099c2230b61 0x97400e413784ae 0x4fe107801c827b 0x2ca053c0a70039) (w 0xa3405740b3851a 0x53e150801c815f 0x98a0a9c2c50039 0xa341664173851a)) (q (w 0x5e6108801c82ef 0x7204dc09b0039 0x29400e4181853a 0x2b6056801c814b) (w 0x720ccc28d05a1 0x27bc00e41bb84aa 0x72e14682168393 0x720efc28d1435)))) (q (q (q (w 0xa3455241e985a6 0x7de146896e83df 0x72101c28d0a09 0xa344ca42059756) (w 0x846239801c841f 0x7210bcc010039 0x319c00e42219892 0x896639801c8447)) (q (w 0x72113c3e10039 0x328c00e42299392 0x8fe656801c8473 0x72121c28d0dc1) (w 0x259c00e42519972 0x95e4bd801c84ab 0x1e7a12dce830039 0xa34551425d851a))) (q (q (w 0x98e146845e84bf 0x72136cec70039 0xa34771426f87f6 0x9d64e2801c84e7) (w 0x8b213ccc470039 0x241400e422d851a 0x84e109801c84fb 0x44a13fc28d0e99)) (q (w 0xa340a14113851a 0x7ae0f5801c8287 0x7200dc01b0039 0x1afc00e426b84d6) (w 0x67e0cf801c850b 0x72143c28d0e9d 0x184400e428f9a56 0x93e146824e853b)))))) (q (q (q (q (q (w 0x72150c9a50039 0x309c00e42a3898a 0x5b60b6801c854f 0x7215ac80b0039) (w 0x1e1400e42b795f2 0xaf634e801c8573 0x7215fc2bf0039 0x47400e42c186e6)) (q (w 0xb0e76b801c823b 0x720b5c16b0039 0x2e7c00e42c58b12 0xb361468522858f) (w 0x72168c2d50039 0xa3410d40338066 0x18e031801c8437 0x72169c2fd0039))) (q (q (w 0x110c00e427b84f6 0xb6e5f7801c85ab 0x3a2176c4ad0039 0x31c00e40e9851a) (w 0x2ee05d801c818f 0x7200ac0150039 0x62c00e40198032 0x16602c801c8317)) (q (w 0x72036c06d0039 0x8d400e42098412 0x8d603c85b0803b 0x17ca012cb290049) (w 0x172c22d83f304b6 0xa3603b811484b7 0x8a2177c01f0ffd 0x1374403415782ae)))) (q (q (q (w 0xbde27781a285e7 0x53217cc4d30231 0x78a091c1c70246 0x1a5a0a6c5bb06be) (w 0xbf664a81e39472 0x932180c1c10985 0x10b427343038282 0x2f52182c619091e)) (q (w 0xb520f3c1e703c2 0x4fc17f82170e7e 0x6440df81450586 0x37b210bc229015a) (w 0xb1410b42298002 0xb3c3248914842f 0x46f442d59d76 0xc1e05682ca85ff))) (q (q (w 0x772184c2d505fe 0xb54184830b83fa 0x29ac095801c8613 0xb5616a8309003b) (w 0x1dc5ba81370d9d 0x3ec36c81110022 0x22b43a4835509de 0x18f443988e9101a)) (q (w 0x1984062865500b2 0x36cc16a865504de 0xcac0c581d68613 0x85c137823f0662) (w 0xc2405686550322 0x1a94128418b85aa 0x1cc59781d508c6 0x130401c839d0a3e))))) (q (q (q (q (w 0x16406284bd0782 0xaf2039c36d04c2 0x1fb4278803700ee 0x24b467d807313ca) (w 0x18f443988bd101a 0x16413081190cae 0x2e9c3d7403785aa 0xfc421b80d3087a)) (q (w 0x23a433384b30782 0x24c45d3407390e6 0x22f4039819b0f5e 0x38e431e887311d2) (w 0x62c16a80371c06 0x118c0388250806f 0xe7401c81d70d4a 0x130425e8191042e))) (q (q (w 0x9840f580c50782 0x812039c059015a 0x199c056812102ae 0x62c062803700e6) (w 0x1ce535803785aa 0xaa415f839f0f41 0x62e160819e82af 0x21f4436815710d5)) (q (w 0x1fda0abc87510ee 0x75211fca0312c6 0xf9c274817b0a92 0xf8c632804f07ea) (w 0x13040ea8b2e809f 0x2f04502847d0832 0x8fc02783cf086e 0x13e45b87b908ae)))) (q (q (q (w 0x5ee45785850f4d 0x2dd43808a0112ee 0x2a2a027c2f3009e 0x13bc3628b630b3e) (w 0x23ac45888f70b6e 0x170a027c2f3009e 0x13cc2658b190272 0x115418d83310812)) (q (w 0xd5458f88431516 0x1aac46380d70f52 0x230441588b9114e 0xafc1798157009e) (w 0xf40c582a9061a 0x1aec54987f3040a 0xdc03980c51472 0x1fcc40f404f85aa))) (q (q (w 0x20b4497801282af 0x1dc00c8829134e 0x55c3f980a50336 0x29451c82f300e6) (w 0x314549804f0336 0x75a009c2d5006e 0x64410b82850982 0x2b423881930586)) (q (w 0xb5401b8013018a 0x660888b748027 0x361c3e6832b1cad 0xde0bc80591e02) (w 0xb54009817905b9 0x13e14480138016 0x12e4114407394d6 0xe6c72a41118026)))))))) (q (q (q (q (q (q (q (w 0x207c4d381e503c2 0xb3c3f98829044e 0x29403b8a391526 0xb0c375855e82af) (w 0xb3c027811108e2 0x4a027c0730026 0x361a039c04f0182 0xde415489dd0336)) (q (w 0x2a4c40b853706aa 0x20543ff88110616 0x1cc02781790002 0xb42088c0130972) (w 0x361c03681bb0446 0x44405686950c8a 0x13c009817900e6 0x447d40138016))) (q (q (w 0x1b612d83c0809f 0x26fa039c013009e 0x10dc0f583f501f6 0xf04259845b0606) (w 0x13a088c2cf0026 0x60409441bb8782 0x173c20f845b0bda 0x16403981110376)) (q (w 0x36c2094c04f0026 0x4a43338121059e 0x3ec008407380e6 0xf041ce845b0606) (w 0x4c027805900e6 0x164036811080e7 0x4c03980ad146a 0x3c0a0818a80db)))) (q (q (q (w 0x812039c01304f2 0x12440da41118fe6 0xc0c06780108253 0x1aec17381290c32) (w 0x1cc0ab8110819f 0x8a40628a6b0d76 0xa140eb412980da 0x64c5098191058a)) (q (w 0x140888073015a 0x4c5498a6b059e 0x1aec03940ad815a 0x3140678a6b0586) (w 0x4c0368129015a 0x1b4183804e80db 0x7f40a0804680e7 0x9ec02c8bd51066))) (q (q (w 0x1b40bc801300e6 0x4e005806d003a 0x761bd8a6f160d 0x64c10180ef03ed) (w 0x1b61738202808f 0x90448a4073937e 0x8a41c18a350c92 0x2a40518072815b)) (q (w 0x4c1148a35015a 0x51c3c88b9c80e7 0x11c44df8e6d024a 0x241c4ab82b3048e) (w 0x1cc0728a350452 0x100452e40ad8026 0x70414f8923005a 0x2ecc51c8165037a))))) (q (q (q (q (w 0x24054871d1476 0x8a451a80ad000e 0x1fa2016c00b00e6 0x1ce0ed882d194e) (w 0x11a422d854903ad 0x157c0a380050322 0x11c44df8e6d0146 0xb475d8a351526)) (q (w 0x1611483830452 0x24cc69382870101 0xedc4088ea1087a 0x11640f78860805b) (w 0x201c11585571886 0x18e41db87f3005a 0x318c75b402d902a 0x18e40958a93102e))) (q (q (w 0x400287ff102a 0x18e409580e88103 0xbfc0168081100e 0x440a80050026) (w 0x1efc3db402d8016 0x17ec03b809d017a 0x38dc31c82b3118a 0xb4002801314d6)) (q (w 0x1d464980fe8103 0x10940eb87770666 0x8340c68acb023e 0x2b6c76480f10c32) (w 0x128436988530a36 0x1432a83b71542 0x2045358661005a 0x3c45d2818c80eb)))) (q (q (q (w 0x12bc28d8ec9091a 0xedc7178b4b0206 0xb4002807503fa 0x17ec05489be8103) (w 0x204054c7f30da6 0x1d6016800500ea 0x1431c8a6b0151 0x3040024081805a)) (q (w 0x68405440ad80ea 0x105c15488d48183 0x40c4268e450fea 0x2a423281fd1696) (w 0x21ec0568dfb0182 0x1400980750102 0x62002c00b005a 0xacc45688e909de))) (q (q (w 0x4c3308e390c7a 0xd2432a8b031b66 0x3428d401994d6 0xf041f987c1015e) (w 0x140628013022a 0x12e453586610032 0x12e40024019800a 0x660058018805b)) (q (w 0x2ff203ac3eb11d1 0x4c17c8e030c7a 0x14062815f0032 0x133429840818242) (w 0x42430385191556 0x1bb44c1891115be 0x2b637d87030d5e 0x1a144d082d915bd)))))) (q (q (q (q (q (w 0xc8402f81ed0dae 0xd3c1a880ad129a 0x1f3c5ce8089010a 0x22f4456892d19ee) (w 0x91c26088351192 0x38e4701863d0566 0xd240098019000a 0x28e402fcb030102)) (q (w 0x21602f8a928103 0xa4434282af03d9 0x2852056c5bf1456 0xacc74385610aca) (w 0x178c64087728183 0x17bc07084d8819f 0x4d434286af1336 0x2b8c49481ad0112))) (q (q (w 0x33c2b0857f03da 0x13bc3d1835f06ba 0xacc549887d0b76 0x21dc439886d10d6) (w 0x4c40e886f10ea 0x11444cd88788113 0x4ec37d863508a6 0x2dd41aa8ab3007a)) (q (w 0x23c43bd879d115e 0xfd406940cf917e 0x3c52069c4b50a92 0x132c4e784eb0906) (w 0x21940c184530d62 0x1a2406987d90212 0x2b42de85610402 0x212401e80c11d0e)))) (q (q (q (w 0x91c729807711ba 0x2b66eb87b90566 0xc5437182190395 0x253416b80df0636) (w 0x1a3437d833f1222 0x1b5c36e89291342 0x2e741a78351015a 0x31470d88dd116e)) (q (w 0x4c12382b3000a 0x154431a88a8815b 0x1cac05683eb06aa 0x4c1598005018a) (w 0x232403a40ad8fe6 0x33c1238151015a 0x108c15980850fe6 0x22400280c50026))) (q (q (w 0x1d600c805f0102 0x23dc042c3550355 0x37fc45885b71526 0x20404480751182) (w 0x1d602f80190026 0x203c1f58a93102d 0x1ffc4048811100e 0x4c00c805f00ea)) (q (w 0x1d617a814c80bf 0x2bc274806f02f9 0x34076852d069a 0x252406b8e710782) (w 0x22c28d8aa10b6e 0x260c37d8185024a 0x6b436e89290d1a 0x2ee437c81ff00ee))))) (q (q (q (q (w 0x1406281fd10b6 0x1be00c805f0026 0x24c40f40819526 0x21f407986f7022a) (w 0x21d44368a390102 0x17c00c8005018a 0xa1a044c01300de 0x2b61db8115021e)) (q (w 0xfaa057c72b1059 0x2b409d8e1b1152 0x33c057824702a2 0xacc00280c50846) (w 0x2240408a390026 0x1bdc00c805f00de 0x2b2040c06f00be 0x1400981210b6e))) (q (q (w 0x57c2db80d48113 0x20446080890ed2 0x17c00280c500de 0x16e4774867880df) (w 0x21943b7834d087a 0x15ec32580771276 0x206408a810303fe 0x2a4c15981fd1772)) (q (w 0x203c1f58247102e 0x1ffc4048811100e 0x64002805f00de 0x66005802d0026) (w 0x24b445e81f51159 0xd2404a83550c7a 0x1c6202fc0130cc2 0x33ec1a689e505be)))) (q (q (q (w 0x2e74327864b0e92 0x17b46cd806518be 0x116c2e787af0552 0xf042598dd7083e) (w 0x380c49688ad048e 0x3141a486570c7a 0x17c00280190026 0x21c026803480df)) (q (w 0x116c1f8843700ee 0x23a445e87490782 0x314090863d10e6 0xd60378019000a) (w 0x22f445682470109 0x380c43988e9125a 0x17c03780350c7a 0xd8c33c40358026))) (q (q (w 0x1fac2e880231b22 0x141c78034809b 0x17e53580358032 0x1e8438487470795) (w 0x207c1e0845b00ca 0x21b443e886b0fe6 0x28e4062881d10de 0x17c01a80131526)) (q (w 0x1ee2037c019000a 0x269c4788dd700ca 0x1fc5164081916e 0x19412687a70552) (w 0x22bc4148e0b048e 0x1eca042c45b073a 0x10da043c77b00ca 0x2d8c03b82a90466))))))) (q (q (q (q (q (q (w 0x116c0438247150e 0xdbc53b408786aa 0x1a403281f10982 0x4ec3878829010a) (w 0x2041aa8087024a 0x1bc3f983c108b6 0x2a4c02f8a390d76 0x640098005018a)) (q (w 0x17e5818035806a 0xac4692406994d6 0x1941fa879b086e 0x1fcc1e086190e72) (w 0x69c6b482d7045e 0x205c51c8355100a 0x203c123805f1526 0x6400980c500d2))) (q (q (w 0xd440387ff000a 0x12e400c8005071e 0x10a00cc00b000a 0x1dc04e80bd1262) (w 0x38e445e82b3008e 0x31400c80130c7a 0x17e5358035800a 0x21ac21984ef0f45)) (q (w 0x207c05181210326 0x64009886d10fa 0x17c5498005018a 0x14b40fd4065806a) (w 0xcec4c186ed0f12 0x10cc16b883b1406 0x64c1018125028e 0x2bc09080190146)))) (q (q (q (w 0x17c01a8a9300ca 0x1b40098005018a 0x140098035018a 0x2b6c0208ec8806b) (w 0x2a8433e80771486 0xedc08a808b10a6 0x31400c80350026 0x146a02fca6b000a)) (q (w 0x19601a8a930cae 0x452034c0af103d 0x6403280690146 0x314009805f006a) (w 0x30ac7644065800a 0x1a60548aa103fa 0x1401a805f00ca 0x9fc61d40358032))) (q (q (w 0x172c22d8a970be6 0x11c04e83c107e6 0x29ac0628013071e 0x17e01a80050032) (w 0x75c29f895502ed 0x98c07580ef083e 0x80c12f81cf013a 0x1304259804703ee)) (q (w 0x2a4c00280c50026 0x132032c0350032 0x2f5456b8b690ff6 0x1f7c0fe80650b0e) (w 0x1401a8a930cae 0x14440eb404d80be 0x2740c683c10862 0x13040238ea304be))))) (q (q (q (q (w 0x1400c80c50026 0x11e02f804d0cce 0x274217802302ed 0x7844188193060a) (w 0x2b5c42a885b18da 0x199c090804717aa 0xd4062801303fa 0x13402f80050032)) (q (w 0xf0422d855e8027 0x4c0628471137e 0xb40028019006a 0x198434b40058016) (w 0x1c0c4c18c450027 0xd5431e880d1ce2 0x200c4088807102e 0x195400282ef003e))) (q (q (w 0x77405c401994d6 0x193c72b402d902a 0x18f4406803584ae 0x7c40381fd005a) (w 0x15d2016c0050032 0x201460d83a50196 0x272c74381ff0cae 0x18f440684a51252)) (q (w 0xb412383eb102e 0x2044403880f0896 0xbbc00f88091006 0xb6002801903fa) (w 0xbf200fc005003d 0x203c549881706aa 0x1ffc4018811100e 0xb40028019003e)))) (q (q (q (w 0xe940718a788033 0x211c03b84af01ce 0x31c0bc82cb15b6 0xae2016c019000a) (w 0x133c092831b1d92 0x1d1c4c1891b1076 0x21cc47483550eaa 0x293456d8a670c7a)) (q (w 0x640358655000a 0x229455989ac808f 0x53c07182a910d2 0x19842578137074a) (w 0xbb456d80770bfa 0x11c0bc80370f2e 0xb432a8059000a 0xdc53340478032))) (q (q (w 0x11c22586a30136 0xde0168019000a 0x3c40c980771715 0x29344568b4307ca) (w 0x1f5475182b8808f 0x18f40238e02809b 0x64c04d86a314ce 0x2b6c0268b4301e2)) (q (w 0x1ac0028037149a 0x7f401680350032 0x1345a1402d806e 0x14035884702f2) (w 0x6401680e7006b 0xd408e8de4805b 0x22d2016c019005a 0x195447e8ab30cc2)))))) (q (q (q (q (q (w 0xc8c423403790f6 0x3a1c14981ff00ee 0x129449480371bf6 0x29e431c844b0566) (w 0xde00c8005005a 0xa543aa89e503a5 0x19f409289290296 0xac0c984a503fe)) (q (w 0x83c5338873108e 0x18f4002814303ee 0x1a8c29840478566 0x1dc05e8747185e) (w 0x11c47f8ea30326 0xb400282b30032 0x278c59f898a809b 0x29d42bd804d059a))) (q (q (w 0x1dd432b866103fa 0x3a8c0c98077017a 0x1402388ff0566 0x21a2026c019005a) (w 0x1fba02fc00515aa 0x112c6228c1b09e2 0x64c743814700be 0x1dc49489cb1306)) (q (w 0x253436a86fb0e06 0xba408c83130636 0x7fc1d283d31952 0x23fc42389bf0cfa) (w 0x2b4c5ce40658caa 0x144348dcb00be 0x2d6c18d891c80bf 0x1dc05e806080db)))) (q (q (q (w 0xb3402f806d0326 0xacc002865500ca 0x19605e87fc80c3 0xacc50189e31331) (w 0x82c03289ea80db 0x51c1d2819300ee 0x19f435184c703fe 0xb341c58847137e)) (q (w 0x23fc026806100da 0xb401b82b3008e 0x2f201bc019000a 0x11e03b8c2f1486) (w 0x38e2026c0371c6d 0xbac47b4061806e 0x1dc61786571486 0x39c43b8ea30326))) (q (q (w 0x20ec4cb80cc80df 0x254c4a781250096 0x290c617838b0326 0x192040c0e70552) (w 0x21644f86a3035e 0x2141c58b590fe1 0xe9426089710102 0x1da403788b10cfa)) (q (w 0x7fc03088ff097a 0x39c43b802d108e 0x13401b80050032 0xd545d78a2c806f) (w 0x64c03b8657118e 0x192026c86d0eda 0x225435187a90106 0x22fa030c8c10566))))) (q (q (q (q (w 0x2e7446382470caa 0x1fa41e48353004a 0xe94030406f914e 0x1bc166838b0cfa) (w 0x18f445e88ff009a 0xacc00c800510da 0xb601680371182 0x9d201bc0a70351)) (q (w 0x29344df847f0e8a 0x1cec4cd8037009b 0x21f443584ef188a 0x1860d2800510d2) (w 0x260c0268c451125 0x494501883b0e6a 0x26fc13a82c50866 0x2a4c03082d3000a))) (q (q (w 0x6401681a51472 0x29c31389be80c3 0x206125806f8596 0x18600c802d00c2) (w 0xa0a043c02d14d5 0x21a444b889d07d6 0x2acc0bd4089800a 0x1d1c3ba85f1016e)) (q (w 0x131c04180bd0e4a 0x112c549806d0716 0xacc51c8a6b0112 0xb400280610032) (w 0x266c003804c80c3 0x14bc18d873b0472 0x160a026c4ef06ae 0x64c3f881251e4e)))) (q (q (q (w 0x134351809b0716 0x2a4c1f288f706aa 0x227c0738a391162 0x14016801910ee) (w 0x1bc030808711d6 0x136030801901ce 0x1a8c52181af131d 0xf9404c87f10716)) (q (w 0x29ac45888eb1bfe 0x1444f88771472 0x1be0ad8eb480db 0x64030806d0099) (w 0xe2c5fd404d805a 0x1aac6768aef0fd2 0x2a4c4638a6b117e 0x21b451c88c1114e))) (q (q (w 0xb40268019000a 0x1bb475883108033 0x24ec37d831b03fe 0x91c1598d050cf6) (w 0x1361448018805b 0x2d5a030c4b90031 0x13451c406d8382 0x1860308228810f)) (q (w 0x300c15182db137d 0x59415340898382 0x3bac06c408b937e 0x2545498032812b) (w 0x29ac072808b04ea 0x255c0d282550112 0x640028f19120e 0xce0438061009a))))))))) (q (q (q (q (q (q (q (q (w 0xca026c2a7137d 0x26fa019c0190972 0x71c7348e5d1642 0x2d0c0158846810f) (w 0x25600281430cfa 0xcec77e834d183d 0x1bec37685570976 0xb5c170848b0702)) (q (w 0x44c525831b024a 0x70419c8e59031a 0x28d44ab80050032 0xcc48382b300c2) (w 0x18ec08087b68147 0xcec539898a8153 0x2a43d78e7d0106 0x341437d89290dda))) (q (q (w 0xacc23c80a30f22 0x241c4ab81a51472 0x1400c8a351e32 0x6425c80610066) (w 0x2f439284268067 0x21a43d0844f0106 0x94a030c2b3000a 0x400c881518f2)) (q (w 0x105c0d940a38066 0x21ec3fa866106a6 0x22401986390616 0xcc04080190146) (w 0xd4c33d40a38146 0xa6c0188a9b0fb6 0x1c443cd40a98ff2 0x338c40280a917b6)))) (q (q (q (w 0x200c31c8a390566 0x1440a88110ffe 0x4019855b0032 0x1ec3fa40a98146) (w 0x2d203dc0870716 0x280403d8dd11cd6 0x1bb44e5899b0f16 0x1bec37e87011252)) (q (w 0x29e415988fd16ea 0x1ee31c887b000a 0x113c4c786571169 0x48c4778dd11cd6) (w 0x29e443d807b0caa 0x1ee15980050c72 0x11e4173849701a1 0xf9403080ad838e))) (q (q (w 0x28e44358a6b10ea 0x29aa030c00510d2 0xcc05180a900f6 0x1ec05640af8032) (w 0x6401980a30152 0x9cc1528af6816b 0x26c205bc2cd0382 0x1bec4c586ed03fe)) (q (w 0xd4c5d881310106 0x2e63f787b1115e 0xacc01681d91275 0x113c194402d848e) (w 0xb41a987990fce 0xb6159805f0172 0x316c18c86170ae9 0x3964014802715ee))))) (q (q (q (q (w 0xb340e0833904e6 0x640028a39005a 0x2bc05a80330ab6 0xcc00c807b00c2) (w 0x23da013c0a90146 0x28b42fc8355016e 0x29ac52181af1bfe 0x21dc0178e3708f2)) (q (w 0x1405180a9004e 0x6425c80330032 0x9e05981928033 0x26fa00cc00b0031) (w 0x36ba016c7b5194e 0x6340c88c9d00a2 0x6e4039402f8662 0x1a2c28481690f6a))) (q (q (w 0xce0ca8b21005e 0x8e45468e73041d 0x28640a383310322 0xcc0d881db143e) (w 0x78c5aa4033832a 0x1ffc40a881706aa 0x17e5498001100e 0x13e00c83c7009e)) (q (w 0x17a00bc639002d 0x4cc02fc8150c72 0x17a030c0010032 0x17e0008061039a) (w 0x8940f282f10425 0x5410880b118ee 0x1417682cb0f2e 0x17c00ac1790032)))) (q (q (q (w 0x86a030c2290002 0x282c63c86fb1252 0x1845ed804f1536 0x440a805f0f36) (w 0x5c00c404f800a 0x41148815002a 0x5e51c8270802b 0xc7c29686890d31)) (q (w 0x260c37d8ab906fa 0x1bcc37682ab055a 0x201c00b833d173a 0x91c6d6879b0536) (w 0x1fe440a863919c6 0xd4c00288031012 0x17e00087ff0fb6 0x338c12380170679))) (q (q (w 0x208437d86390dda 0xd4c00a805f1536 0x1ffc40a804f0fb6 0x12e4000c00b0002) (w 0x270c6a94015803e 0xc740db819d1396 0x99c3a3873b0642 0xd5429783571566)) (q (w 0x2ec4028211033e 0x301435d806318c6 0x29ac54984b31472 0x1fe43ff85df0c7a) (w 0x203400288031012 0x400c84c10f7a 0x12e44034017802a 0x5e00a8001002e)))))) (q (q (q (q (q (w 0x203200fc4c10f79 0x2662027c0150baa 0xa6202fc3550556 0x19cc3cd82a90b72) (w 0x246c3c58bd116ea 0x17c05587470e7a 0x20243fc80c90642 0x13c4028c6306aa)) (q (w 0x18f454984b3102e 0x1440187ff100e 0x5400b801f101a 0x425c80190002) (w 0x7f415a8cbc802f 0x95c13d817900b2 0x204a00fc0190b0e 0x10f415886550cae))) (q (q (w 0x9a4011879b17b6 0x200c3ff80190cea 0x7fc02b404f800a 0x203c0fe824717aa) (w 0x68a02bc81706aa 0x12e440b88070026 0x6400f804f00ae 0x543ff8001002e)) (q (w 0x2a4c32e814e8027 0x1acc63b81790422 0x28e417b8804809f 0x312c5488477100e) (w 0x205c1aa8dad0f36 0x1acc02782471526 0x1ffc401801319c6 0x640028017002a)))) (q (q (q (w 0xcca000c00b0002 0x5e41504013823e 0x5600080190136 0x16b42fb839907a1) (w 0x9b42c5832d156e 0x1e5c56d8011053a 0x7a472b89bf05da 0x23fc00c8005056a)) (q (w 0x2ffa00bc1790002 0xd472b82ed0026 0x5e400b81fd156e 0x6451a8001002a) (w 0x1bc73489be8027 0xff427340158386 0x26fc24a829f0cee 0x540028ea300de))) (q (q (w 0x5651a88ff0002 0x37ea00bc2b10f61 0xd54027cdad0cc2 0x21ec45188fd0f6e) (w 0x5432b80050c72 0x195412740158026 0x941a984f111fa 0x21ec45a84170fea)) (q (w 0x15e002863914f2 0x23fc01680150026 0x17e6f28001146a 0x20c158844d00c9) (w 0x19f41d2806480c3 0x39ac158844d059a 0x18e453c8dd100ae 0x400a8013000a))))) (q (q (q (q (w 0x2009cde500be 0x9447e4015810e 0x21ec45a87f50246 0x71c5908639005a) (w 0x5600980150002 0xcca02bc06d0001 0x198472b82ed0442 0x4c00c80a1146a)) (q (w 0xd4c027405f8002 0x1edc02f80570fea 0x1431c887b1146 0x6ca027c013002a) (w 0x22420b87f506a6 0x13c31c887b146a 0x2f202bc0010026 0x21a43d080830562))) (q (q (w 0x704099405f800a 0x4c031c0010032 0x37ec32a88fc8027 0x1fd41a98dad004a) (w 0x228c45a87b70026 0x1402b863910f6 0x4e005804f002a 0xd200ac1bd005d)) (q (w 0x18da012c001143e 0xc0c1eb847b0c9e 0x2b6c00881930302 0x3ec0a28ec9091a) (w 0x7c0028035149a 0x64180806b00b2 0x401281bf0026 0xe646de8eda804b)))) (q (q (q (w 0x12441980231b22 0x12f410681931952 0x7dc42381470b0e 0xb3400c838b137e) (w 0x641808015000a 0x5601280010026 0x83c0c9814b0129 0x94166801511fe)) (q (w 0x4a00ac001000a 0x3c413e40258982 0x1ac0028035149a 0x960128001002a) (w 0x7c01284b90025 0x13940c9401f8026 0x7dc423820f14aa 0x7c00280950286))) (q (q (w 0x3405940258002 0x140eb82730322 0xbec1648832805f 0x161c654826916f2) (w 0xd600980250032 0x130401a84b9005d 0x54009800111fe 0x28e4009c025003e)) (q (w 0x400e802c802b 0x960098a92803f 0x4c1628037137d 0x3ae4456402d8002) (w 0x22d2017c63b11d2 0xbc3db88fd1b92 0x255c0028f19004a 0x540d2802d0716))))))) (q (q (q (q (q (q (w 0x20ea01ac0130002 0x23f445a8417081a 0xd43c88025005e 0xbe00a8957122a) (w 0x1e2c31d81170fd9 0x1bec37e8cc50dda 0x20ec2678a8b0e6a 0x165c092831b0552)) (q (w 0x6c13a85b90412 0x694072808b107e 0x2a4c21a89570f22 0x1411a81c10a72) (w 0x54009800114d6 0x3640b88019005e 0x7043c88a93086a 0x69423c8015046a))) (q (q (w 0x29ac0728f1912ae 0x400c8005005e 0xac4194402f8026 0xde0098a6a806b) (w 0xbc009824b0059 0x246c5e8805e805b 0x22941aa823a809f 0x15e00288691146)) (q (w 0x1e841f284ef032d 0x17e435887510fa 0x23c43dc8c830069 0x5c46dd4035916e) (w 0x37243db406b8f3a 0xd540358b55116a 0x1402b805f006a 0x1ea40b088be806b)))) (q (q (q (w 0x21b4035c895118e 0x7c0168a6b006a 0x540098a93000a 0xb60098080803f) (w 0x2d5443e40358002 0x38c404c406d90f6 0x1be3fb88b712f2 0x2d5445a8417049d)) (q (w 0x3d402b806d00de 0x278c5018035006e 0x145498015003e 0x18c00fc02f0026) (w 0x4016802e806b 0x10142248a30805b 0x155c60e84d7025e 0x1c9439b87931a8a))) (q (q (w 0x20c0278dad0c42 0x1e841df8c7f07ca 0x1f8443a887d1cee 0x21bc43d886910d6) (w 0x2a4c01a89e314d6 0x8d40e280ad005a 0xbc0098a39000a 0xde00f80010032)) (q (w 0x1f9401f86fd0461 0x2e201fc0051146 0x3643dc4017802e 0xfc00b82471b5a) (w 0x8d40e280f7006e 0x28e45358005015a 0x2a4c01a89e3003e 0x400c802f0026))))) (q (q (q (q (w 0xb1a00bc00b005a 0x26fc02680a7027e 0x7e009800114d6 0xb1400f824b02dd) (w 0xb60008013000a 0x29ac549838b00bd 0x5c00080150066 0x14434886d0026)) (q (w 0x7465381e6805f 0xd600080170032 0x25da017c02f0059 0xcc44987a50562) (w 0x54016802507ba 0x4c00b800114d6 0x64a01bc02f000a 0x35a409282d70226))) (q (q (w 0x1e9c1f281a70ca6 0xfe1aa8dad0f62 0x91c4578dc90f61 0xf7401b803f807e) (w 0xbc019801314d6 0xe2c00a8005004a 0x1ac00b802d0002 0xcc0098a6b0716)) (q (w 0xb4012802f002e 0xea017c001000a 0x26fc72f83bd042a 0xb940be8189028e) (w 0xa040118399020e 0x2de4260895502ee 0x1aec012886300f2 0xd400c80170026)))) (q (q (q (w 0x1401682cd005e 0x3a016c0150002 0x7a00dc01b04f2 0x1aec00d8013034a) (w 0x6400080170026 0xbc125801e805f 0x4c00086bb0036 0x2aaa00dc019002e)) (q (w 0x29340c9847f024a 0x21ac02f801d185e 0x3d4501803310d2 0x29ac0168015004a) (w 0x400981a5000a 0x2e4200fc0170036 0x2294449889d034e 0x8b418b402f8fca))) (q (q (w 0x12c3a580cd046e 0x1eb44df82030326 0x1bc01f801d185e 0x694260801f005e) (w 0x3d435d80330966 0x5401280050036 0x5c0008a6b005a 0x229200ec0190026)) (q (w 0x740bf887d00de 0xb4012801b01ea 0x29ac0028033002a 0x6400980170002) (w 0xd94000c0170972 0x4e3318000800b 0x200ac13d0001 0x5740004017868e)))))) (q (q (q (q (q (w 0x6e0ac80008033 0x200ec1490001 0x1964000401f82aa 0xb61a58000804b) (w 0x2017c6650001 0x25c000403394f6 0xde1718000806b 0x201dc3410001)) (q (w 0xd9c000403f84b2 0x1360e480008097 0x2027cbbd0001 0x143c000405797ee) (w 0x18e4dd800080bf 0x2035c64d0001 0x3374000406d999e 0x1ce235800080df))) (q (q (w 0x203cc25d0001 0x3a54000407b93f6 0x20e0ba80008103 0x2043c26b0001) (w 0xa3c00040898516 0x25606180008117 0x204bc16d0001 0x5ac0004099856e)) (q (w 0x28607c80008137 0x2051ce7f0001 0x28d4019400197d6 0x2a9c0fc8d86814f) (w 0x54c03540a98012 0x25604a85c70152 0xaa45d18c8706fd 0x36bc04c804d00de)))) (q (q (q (w 0x23a4062832b01f6 0x66c039404d804a 0x1ebc15d839e80df 0x13bc0268cfb00de) (w 0x18f470188ad11d2 0x21c012801300b2 0xe7422d8302809b 0xf0422d8bc680df)) (q (w 0x33ea039c749014a 0x1be07d83c100de 0x18f403780c500e5 0x29c0058059009a) (w 0x135a026cdb3005e 0x1cec394899b0c06 0x13bc64a8c4506ee 0x380c45688e907ca))) (q (q (w 0x21c012863d14ce 0x1be009804d005e 0x174c038852b0841 0x3ec1e0801108de) (w 0x3f404584030e92 0x22b447483d50f5e 0x299c7018095101a 0xbc03780250c7a)) (q (w 0x134053801300b2 0x26c019800b1b66 0x1361fa85548023 0x4605384b90021) (w 0x1faa02cc639012d 0x772002c04b000a 0xc62037c0110002 0xd40fe8ab700d6))))) (q (q (q (q (w 0x440378179002a 0x5402c8f00802b 0x1e6a00ac0330022 0x201c4078805073e) (w 0xd6408881713ba 0x4c0fe864f04ad 0x540bc83170066 0x45471740118022)) (q (w 0x1bec2bd8da0802b 0x166159894d0722 0x3732037c245052d 0x10403d4071865e) (w 0x1f4462404180be 0xacc046863911b2 0x177436e407394f2 0xc6c18b81ff052a))) (q (q (w 0xacc046844b00b2 0x262c03a86d480b3 0x2bb408d407d8566 0xc5c30e87590636) (w 0x7fc0018d07043e 0x38d4223844100fa 0x231c082877515ba 0x20ac45c86ab117e)) (q (w 0x156c32082b300b2 0x13e43364059811a 0x1f422880030c3a 0x1e4c53a8add1a3e) (w 0x21e08287470eea 0x1d1c02ac02f00a9 0x152045c8a5112a 0x253403a87731306)))) (q (q (q (w 0x1904045891b1ce2 0xe4c45288230ab6 0x16444e88950022 0x15601280130022) (w 0x23a445e85bb010d 0x380c31e88351192 0x15453382b3011a 0x9400980110c82)) (q (w 0x1ab202ac01100e6 0x22c202cc8c111a2 0x1a24017861f1b1e 0x1d1c3c9805915da) (w 0x230447b883d11a2 0x1ce00882ad0556 0x22c421480210269 0x16439d89cb005e))) (q (q (w 0x6141ae8aed16da 0x246c35c837d030e 0x227c41e88d100e6 0x4415688c111ee) (w 0x1ae4132818680e7 0xc740558b6d0e8e 0x1da401e84c10fa6 0xc6c18b807b042a)) (q (w 0x4415582ad00e6 0x23dc44f883d11a2 0xc84399403d9182 0x1bec1bf838115da) (w 0x4143a38059008a 0x20f44688011007a 0x38dc71c88f7113e 0x440128055143a)))))))) (q (q (q (q (q (w 0x2bb4337403d8026 0x87c00187590c3a 0x38d422384411a0e 0xe2dd866b00fa) (w 0x23f202ac4b90079 0x211446c80250006 0x18e43ba879311de 0x29e4159808d017a)) (q (w 0x15400980110ab6 0x3072001c055146a 0x1a4c56c8ac50e4a 0xbc4588dc50fe2) (w 0x227c008802511ee 0xc50e8e3711d6 0xe0098011007a 0x16ec567802f0d2d))) (q (q (w 0x200c4038025102e 0xc4088013101e 0xc47d84b90022 0xa5409289728007) (w 0xb2413b8bdb005a 0x36441878b790552 0x7fc654883310be 0x942c38bd500e2)) (q (w 0x44001801303fa 0xab40558608807b 0xdfa02ac6ad0556 0x15202cc3811562) (w 0xa5a02ac6fb0e76 0x1b3409c82070492 0x81c03740738216 0x1be1568b610d8e)))) (q (q (q (w 0x246c037831d1621 0xab403986ad0e8e 0x6146d180dd0216 0x24a404680550d5e) (w 0x1bec02c405580aa 0x2f43a386ad008a 0x22f426087cf00aa 0x18f441a88c911d2)) (q (w 0x299c009808d1c06 0x4401e80250972 0xd7c10e8162807b 0xbc45a404585ea) (w 0x2364422809e80b3 0x2340c386af0e76 0x1ce01785ae80df 0x23f4462806f162e))) (q (q (w 0x1abc37d86b10f16 0x1be008808d030e 0x1ba03ac0db00b1 0x18e401282ab055a) (w 0x27a2037c011007a 0x1bc685897d008a 0x2340c386af0e76 0x231446c88450022)) (q (w 0x9401e863911fa 0x34044e5805a808b 0x434010805907ca 0x156c02a8b6d0d3e) (w 0x23bc46c884511fa 0x2cf2010c0dd0022 0x8430f835d00e6 0x612010c8fd118a))))) (q (q (q (w 0x44046802100ea 0x14b2010c8fd118a 0x2f43a388c500e6 0x4c0228021011a) (w 0x44012803d0c72 0x34041d2804e8043 0x1c2415887250082 0x37143fa80310f6e)) (q (w 0x23f447788b507ca 0xbc31c884511b2 0x4404680210026 0xf453c8025007a) (w 0x192010c03d146a 0x10f415482c917b6 0x32a45f9802316f2 0x1c40008855074a))) (w 0x4401088030b0e 0x2c0c01088fb0006 0x18042 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,113260301803552),(2,103915124482205),(5,33),(7,98967590600843),(8,46),(9,235),(10,1080990919330226318),(11,1466523),(12,14698143899),(13,10671579275),(14,10671595675),(15,10671579283),(18,253),(19,62265546468402358849159215),(22,103366039781530),(23,219),(25,114),(26,5111761502069503500039077352439838),(27,1466515),(29,1548467),(31,11611234443),(32,662055536656908302),(33,237501021814816),(35,130875075126591603444408352),(37,12684992669),(38,123708951322763),(39,1622162),(43,10671513742),(47,1360019),(48,3579024173156276633617),(49,10738720915),(52,9187532518027647246483),(53,12013895848),(54,99517212106906),(56,16711999657),(60,15436242991),(61,1507475),(64,87421443268753),(65,12349333659),(66,4868332964278993628998770358607904),(68,8707709976289488240779),(72,9150670555078760980656),(80,15100797085),(81,12013617286),(89,7600707155339020124207),(94,1950085030084870158),(98,16711803015),(115,131952066846832),(125,16711590035),(129,127008761405647),(138,136904701501582),(144,14698537099),(147,16711565481),(179,1040451370489012339),(185,1053936882281431087),(204,131953274781743),(208,9150666051479200718963),(229,1035920284480225327),(232,72543186786529536023511152),(239,833263249386504239),(240,91819019944070),(247,62871780463811778883747887),(254,15705333875),(257,126455783669807),(277,127008694198414),(286,15503843343),(289,9187564044321865908271),(313,8523116425415165526063),(326,136904701501455),(455,136905372786895),(470,1657386792527716369),(480,2040012),(485,1585335794821455904),(502,2066251526631850197006),(597,465519862336850895076083253388),(618,55916988558237004380626976),(624,1085495067303846033),(653,1040451374582743155),(659,1585329197751205905),(681,68009899709672679297040544),(727,9298276029017134923869),(765,15503843470),(775,991347),(830,119860056178803),(849,1080987069696835665),(874,4169216388078565064718),(887,123708951330963),(900,130869909533786226404089873),(910,113810125045895),(932,1035908187906162790),(938,1585329197751590944),(955,136351858401432),(956,1116972981198831736),(1013,98967590600871),(1036,127558852821199),(1049,9187564043223227007144),(1071,9298280537012527595635),(1149,136350045986846),(1190,1441214006924009504),(1217,3514721),(1221,2213825487468333629454),(1229,3383643),(1236,127007553347786),(1246,623997044287575753677314777203),(1247,9799024774),(1281,1135030266030686301),(1306,16644882547),(1313,131951059410991),(1331,126457662562382),(1340,136353267212366),(1371,132506655146153),(1405,119860660068467),(1409,126454441336862),(1441,8486484171884657164403),(1445,132506655146185),(1472,1622099),(1484,1657454962584191024),(1500,127008761307302),(1514,1121528813870399654),(1544,123705729695897),(1558,72845455256518530608226440),(1559,87420973490319),(1561,109412078534791),(1569,932325396946477086),(1581,16108036281),(1609,1548469),(1620,16712007861),(1661,1035926881885814886),(1768,136349106462736),(1778,136354475171936),(1815,1117024664487215311),(1819,136355548913776),(1820,131956831314032),(1826,72846414748459278496555184),(1839,127005942235274),(1846,113810125045899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2522499 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x4408180410a35 0x7f400882b30007 0x290c03d81d08043 0x45440c800318b6) (w 0x7f406280110042 0x86187802c8007 0x4009828d0005 0x22f2001c001071e)) (q (w 0x1c0c4c184b90796 0x7cc0e5402391d2 0x253418d8317137a 0x22b401288e30046) (w 0x4403c87490242 0xc00080c50c7a 0xc62348c2c8047 0x12ac02e804d03a9))) (q (q (w 0x80c3f6803b00ce 0xac41f68125025a 0x48445680310f5e 0x31403c8749007e) (w 0x12ac25c81d4807b 0x4b410187ed0076 0x24c3d782b107da 0xe401e80510092)) (q (w 0xcbc195833119f6 0x1d2409088ad0636 0xee062801100f2 0x90c0e581f310bd) (w 0xc43d7403d862e 0x33ec01c807700fe 0xcbc19583310076 0x12f40118025007a)))) (q (q (q (w 0x18f400180790e92 0xe00080c50022 0x1d1c29380931ba1 0x10405e8afb0ef2) (w 0x231415985fb0cc2 0x4431c8e370342 0x411e80030002 0x8c0fe8e2e8047)) (q (w 0xc51a80030002 0x22d41e588fc8047 0x2e0426b4031918a 0x374423489a907c6) (w 0x1d1c39d87091336 0x211401280310b5e 0x18e445a83b711b2 0x154c05f81ee8063))) (q (q (w 0x119411584b11c8a 0x40c5dc8b4b0062 0x4400981fd076e 0x28d400080230006) (w 0x1ec62140038006 0x12e401280350c9e 0x38bc0818819002a 0x400981fd0006)) (q (w 0x41c788fa802b 0xc58180150006 0xacc07340018016 0xe03b80bd008e) (w 0xe940448b990109 0x1b4007804f0096 0x1a8c3ba84c103ae 0x12400181991486))))) (q (q (q (q (w 0x9cc4df808f00a6 0x1b52007c0710326 0xc4c0ff80770636 0xdc073805f0326) (w 0x316c2bb400f801e 0x85472f81930052 0x4400780070012 0x11c02140078002)) (q (w 0x22f422580790326 0x18f40038a671c72 0x26fa003c0010022 0x1354041400f82ce) (w 0x3c5338e39117a 0x7400f8a030c7a 0x94003801b0032 0x1a2003c0010022))) (q (q (w 0x39b44df80790026 0x4007c0c50022 0x7c4df4015800e 0x1c06280150036) (w 0x15a003c00b0002 0x5600680810166 0x29e43a387551189 0x440c980030c72)) (q (w 0x1c71b80070002 0x38bc00981fc803b 0x76003801d146a 0x6400f81671469) (w 0x7400d801f137e 0x1e00580070002 0x260048c330cf9 0x8442f401d805e)))) (q (q (q (w 0x14c0eb8ca9000a 0x1c42608bd50b0e 0x64c5a189bf185e 0x13844194005831a) (w 0xf0405981270b0e 0x3401b807901f6 0x64c0038011000a 0x1846e840058002)) (q (w 0x30bc1d28de514f2 0x324c01640218cfa 0x1ddc55b81730fd6 0x5403c805f00f6) (w 0x14010800d006e 0x7f400080110326 0x1c009802f004a 0x16000802f0012))) (q (q (w 0x3c04882a90081 0x44101819300ee 0x39b4051831903c2 0x1c7400280070002) (w 0xc62002c001000a 0x6433e802b002e 0x1e00f801b137e 0x1600580050002)) (q (w 0x260e3809d031d 0x3403181c7004d 0x23d42dd83ac801b 0x23bc47e88a30f6e) (w 0xe00187750c1e 0xc6418b877700d5 0x262c51a81ff156e 0x23f43fa82b106c2)))))) (q (q (w 0x12e400186391ba2 0x28403b8c2f004a 0x4c0fe8193001a 0xe0088001000a) (w 0x38bc3bb81df1c89 0x1bbc03c807b08b2 0x440078e6d137e 0x4002800903fa)) (w 0x740098003005e 0x140008c110002 0xcc00080070016 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u44 := (R u108 Z2223 108)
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
  have good : Claims4 f s2522499 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3967,(R u1 Z9 1),(R u1 Z9 1)⟩,Z924,(R Z1903 u97 97),Z2922⟩,⟨⟨Z309,Z4083,Z309,Z309⟩,(R u82 Z1114 82),Z2070,Z3321⟩,⟨Z497,(R u82 Z1323 82),Z2345,Z3617⟩,⟨Z724,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2666,Z3860⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3991,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z981 18),Z1955,Z2977⟩,⟨⟨Z340,Z4111,Z340,Z340⟩,(R (R Z1177 u95 95) u119 119),(R u108 (R u98 Z2145 98) 108),Z3432⟩,⟨(R u108 Z611 108),(R u32 Z1411 32),Z2375,Z3684⟩,⟨(R u32 Z783 32),(R u98 Z1742 98),Z2719,Z3902⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4011,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1027,Z2014,Z3071⟩,⟨⟨Z388,Z4137,Z388,Z388⟩,Z1212,(R u108 (R u107 Z2259 107) 108),Z3493⟩,⟨Z639,(R u125 Z1480 125),Z2525,Z3761⟩,⟨Z807,Z1799,Z2762,Z3922⟩⟩,⟨⟨⟨Z275,Z4031,Z275,Z275⟩,Z1071,Z2043,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R u1 Z421 1),Z4153,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u91 Z1265 91),Z2309,Z3546⟩,⟨Z667,(R u32 Z1516 32),(R u59 Z2603 59),Z3808⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1841 98),(R (R Z2880 u55 55) u64 64),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3973,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z948 91),(R u34 Z1916 34),Z2932⟩,⟨⟨Z317,Z4093,Z317,Z317⟩,(R u82 Z1121 82),(R u107 Z2091 107),Z3328⟩,⟨Z513,(R u82 Z1331 82),Z2359,Z3632⟩,⟨Z752,(R u34 (R u1 Z1669 1) 34),Z2679,Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3998,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z997 82),(R (R Z1983 u47 47) u55 55),Z2994⟩,⟨⟨Z344,Z4125,Z344,Z344⟩,Z1182,(R u108 (R u98 Z2158 98) 108),Z3446⟩,⟨Z620,(R u91 Z1423 91),Z2435,Z3703⟩,⟨(R u32 Z787 32),Z1753,(R (R Z2726 u55 55) u61 61),Z3909⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4015,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1039,Z2018,(R (R Z3097 u44 44) u64 64)⟩,⟨⟨Z400,Z4141,Z400,Z400⟩,Z1224,(R u108 Z2266 108),Z3500⟩,⟨Z647,(R u125 Z1493 125),Z2541,Z3765⟩,⟨Z814,(R u34 Z1811 34),Z2781,Z3930⟩⟩,⟨⟨⟨Z282,Z4053,Z282,Z282⟩,(R u18 Z1077 18),Z2047,Z3177⟩,⟨⟨(R u65 Z437 65),Z4157,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1286,Z2329,Z3561⟩,⟨Z671,Z1535,(R Z2617 u55 55),Z3823⟩,⟨(R u18 Z887 18),Z1868,Z2898,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3977,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z961 91),(R u98 Z1937 98),(R u125 Z2955 125)⟩,⟨⟨Z329,Z4101,Z329,Z329⟩,(R (R Z1151 u31 31) u55 55),Z2100,Z3341⟩,⟨Z573,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2364,Z3641⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),(R u34 Z1719 34),Z2690,Z3878⟩⟩,⟨⟨⟨Z150,Z4003,Z150,Z150⟩,(R u82 Z1007 82),Z1997,Z3012⟩,⟨⟨Z348,Z4129,Z348,Z348⟩,(R u32 Z1190 32),(R u108 (R u107 Z2250 107) 108),Z3462⟩,⟨Z628,(R u91 Z1430 91),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3735⟩,⟨(R u32 Z791 32),(R u107 Z1777 107),Z2736,Z3913⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4022,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1048,Z2025,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z404,Z4145,Z404,Z404⟩,(R Z1232 u96 96),(R u108 Z2275 108),Z3519⟩,⟨Z652,(R u32 Z1502 32),(R u34 (R u18 Z2561 18) 34),Z3784⟩,⟨(R Z824 u96 96),(R u108 (R u98 Z1827 98) 108),Z2794,Z3935⟩⟩,⟨⟨⟨Z289,Z4058,Z289,Z289⟩,(R u18 Z1087 18),Z2054,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4161,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1296 18),Z2333,Z3594⟩,⟨Z701,(R Z1549 u96 96),(R (R Z2641 u119 119) u123 123),Z3830⟩,⟨(R u82 Z906 82),Z1880,(R Z2908 u119 119),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3981,(R u1 Z99 1),(R u1 Z99 1)⟩,Z970,(R u98 Z1944 98),(R Z2962 u123 123)⟩,⟨⟨Z333,Z4107,Z333,Z333⟩,Z1156,(R Z2115 u97 97),Z3395⟩,⟨(R u108 Z604 108),(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),Z2369,Z3661⟩,⟨Z779,(R u98 Z1736 98),Z2699,Z3896⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4007,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1011 82),(R (R Z2009 u111 111) u119 119),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z377,Z4133,Z377,Z377⟩,(R u32 Z1200 32),(R u108 (R u107 Z2255 107) 108),Z3467⟩,⟨Z633,(R (R Z1469 u31 31) u61 61),(R u108 Z2479 108),Z3756⟩,⟨(R u32 Z796 32),(R u107 Z1790 107),Z2753,Z3917⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4027,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1057,Z2039,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨(R u1 Z414 1),Z4149,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1254,(R (R Z2299 u47 47) u61 61),Z3539⟩,⟨Z658,Z1509,(R u98 (R u82 Z2587 82) 98),Z3800⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),Z2802,Z3939⟩⟩,⟨⟨⟨Z304,Z4062,Z304,Z304⟩,(R u82 Z1107 82),Z2058,(R Z3229 u128 128)⟩,⟨⟨Z463,Z4165,Z463,Z463⟩,(R u18 Z1305 18),Z2341,Z3613⟩,⟨Z720,(R u32 Z1623 32),(R (R Z2646 u119 119) u123 123),Z3852⟩,⟨(R u82 Z912 82),Z1893,Z2912,Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3969,(R u1 Z11 1),(R u1 Z11 1)⟩,Z936,(R Z1904 u97 97),(R u59 Z2926 59)⟩,⟨⟨Z310,Z4085,Z310,Z310⟩,(R u82 Z1115 82),Z2071,Z3323⟩,⟨Z498,(R u82 Z1325 82),Z2356,Z3618⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),Z2670,Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3993,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z983 18),Z1958,Z2978⟩,⟨⟨Z341,Z4112,Z341,Z341⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2148 98),Z3434⟩,⟨(R Z612 u75 75),(R u32 Z1412 32),Z2376,Z3686⟩,⟨Z784,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2721 u55 55) u61 61),Z3904⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4012,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1032,Z2015,(R u59 Z3073 59)⟩,⟨⟨Z395,Z4138,Z395,Z395⟩,Z1214,(R u108 Z2261 108),Z3495⟩,⟨Z643,(R u125 Z1482 125),(R Z2537 u97 97),Z3762⟩,⟨Z808,(R u34 Z1800 34),Z2768,Z3924⟩⟩,⟨⟨⟨Z276,Z4032,Z276,Z276⟩,Z1072,Z2044,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R u1 Z423 1),Z4154,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u91 Z1273 91),(R u125 Z2319 125),Z3553⟩,⟨Z668,Z1525,(R u59 Z2608 59),Z3809⟩,⟨(R u82 (R u65 Z862 65) 82),Z1852,(R (R Z2881 u55 55) u64 64),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3974,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z951 91),(R u34 Z1922 34),(R u125 Z2945 125)⟩,⟨⟨Z318,Z4095,Z318,Z318⟩,Z1126,(R u107 Z2093 107),Z3335⟩,⟨Z517,(R u82 Z1332 82),Z2361,Z3633⟩,⟨(R (R Z771 u75 75) u95 95),(R u34 Z1714 34),Z2680,Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3999,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z998 82),(R (R Z1984 u47 47) u55 55),Z2995⟩,⟨⟨Z345,Z4126,Z345,Z345⟩,(R u32 Z1184 32),(R u98 Z2161 98),Z3452⟩,⟨Z621,(R u91 Z1424 91),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3704⟩,⟨Z788,Z1765,(R u125 Z2731 125),Z3910⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4016,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1043,Z2019,(R u108 Z3111 108)⟩,⟨⟨Z401,Z4142,Z401,Z401⟩,Z1227,(R u108 Z2267 108),Z3505⟩,⟨Z648,(R Z1494 u95 95),(R u34 (R u18 Z2551 18) 34),Z3767⟩,⟨Z816,(R u34 Z1815 34),Z2782,Z3931⟩⟩,⟨⟨⟨Z283,Z4055,Z283,Z283⟩,(R u18 Z1081 18),Z2051,Z3197⟩,⟨⟨(R u65 Z440 65),Z4158,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,Z2330,Z3582⟩,⟨Z681,Z1545,Z2624,Z3826⟩,⟨(R u18 Z891 18),Z1874,Z2904,Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3978,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z962,(R u98 Z1938 98),(R u125 Z2956 125)⟩,⟨⟨Z330,Z4104,Z330,Z330⟩,(R (R Z1153 u31 31) u55 55),(R u107 Z2102 107),Z3351⟩,⟨(R Z587 u44 44),(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),Z2365,Z3644⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),(R u34 Z1720 34),Z2691,Z3879⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4004,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1008 82),(R (R Z2005 u111 111) u119 119),Z3015⟩,⟨⟨Z349,Z4130,Z349,Z349⟩,(R u32 Z1191 32),(R u108 (R u107 Z2252 107) 108),Z3463⟩,⟨Z630,(R Z1446 u96 96),(R (R Z2461 u44 44) u64 64),Z3738⟩,⟨(R u32 Z793 32),Z1778,(R u125 Z2743 125),Z3914⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4024,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1051,Z2028,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z405,Z4146,Z405,Z405⟩,(R Z1233 u96 96),Z2276,Z3521⟩,⟨Z653,(R u32 Z1503 32),(R u98 (R u82 Z2577 82) 98),Z3793⟩,⟨(R Z826 u96 96),(R u98 Z1828 98),Z2795,Z3936⟩⟩,⟨⟨⟨Z293,Z4059,Z293,Z293⟩,(R u18 Z1093 18),Z2055,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4162,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1297 18),Z2335,Z3595⟩,⟨Z711,(R Z1550 u96 96),(R (R Z2642 u119 119) u123 123),Z3831⟩,⟨(R u82 Z907 82),Z1881,(R (R Z2909 u119 119) u128 128),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3982,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z971 18),(R u98 Z1948 98),Z2965⟩,⟨⟨Z334,Z4108,Z334,Z334⟩,Z1158,Z2117,Z3399⟩,⟨(R u108 Z606 108),Z1394,Z2370,Z3670⟩,⟨(R u32 Z780 32),(R u98 Z1737 98),Z2700,Z3897⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4008,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1012 82),(R (R Z2010 u111 111) u119 119),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z378,Z4134,Z378,Z378⟩,(R u32 Z1202 32),(R u108 (R u107 Z2256 107) 108),Z3488⟩,⟨Z634,(R (R Z1470 u31 31) u61 61),(R (R Z2485 u111 111) u128 128),Z3758⟩,⟨(R u32 Z797 32),Z1791,Z2755,Z3918⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4028,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1063,Z2040,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R u1 Z415 1),Z4150,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1259 u27 27),(R (R Z2300 u47 47) u61 61),Z3540⟩,⟨Z659,Z1510,Z2594,Z3801⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1838 98),Z2804,Z3940⟩⟩,⟨⟨⟨Z305,Z4063,Z305,Z305⟩,(R u82 Z1108 82),Z2059,Z3317⟩,⟨⟨Z475,Z4166,Z475,Z475⟩,(R u82 Z1316 82),Z2342,Z3614⟩,⟨Z721,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2647,Z3854⟩,⟨(R u82 Z914 82),Z1894,(R u59 Z2914 59),Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3971,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z938 u27 27),Z1905,(R u59 Z2927 59)⟩,⟨⟨Z314,Z4088,Z314,Z314⟩,(R u82 Z1119 82),Z2083,Z3325⟩,⟨(R Z507 u66 66),(R u82 Z1328 82),Z2357,Z3619⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),Z2671,Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3994,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z984 18),(R (R Z1979 u47 47) u55 55),Z2989⟩,⟨⟨Z342,Z4113,Z342,Z342⟩,(R (R Z1180 u95 95) u119 119),(R u108 (R u98 Z2154 98) 108),Z3439⟩,⟨Z618,(R u32 Z1413 32),Z2378,Z3688⟩,⟨(R u32 Z785 32),Z1746,(R (R Z2722 u55 55) u61 61),Z3906⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4013,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1037,Z2016,(R u59 Z3075 59)⟩,⟨⟨Z398,Z4139,Z398,Z398⟩,Z1215,(R u108 Z2262 108),Z3496⟩,⟨Z645,(R u125 Z1491 125),(R Z2538 u97 97),Z3763⟩,⟨Z810,(R u34 Z1802 34),Z2778,Z3926⟩⟩,⟨⟨⟨Z277,Z4033,Z277,Z277⟩,Z1074,Z2045,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u1 Z424 1),Z4155,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u91 Z1274 91),(R u125 Z2321 125),Z3559⟩,⟨Z669,Z1532,(R u59 Z2609 59),Z3813⟩,⟨(R u82 (R u65 Z864 65) 82),Z1866,(R (R Z2883 u55 55) u64 64),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3975,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u91 Z952 91),(R u98 Z1932 98),Z2947⟩,⟨⟨Z320,Z4097,Z320,Z320⟩,Z1129,(R u107 Z2094 107),Z3337⟩,⟨(R (R Z536 u27 27) u43 43),Z1337,Z2362,Z3635⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),(R u34 Z1715 34),Z2681,Z3875⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4000,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u82 Z999 82),Z1985,Z3003⟩,⟨⟨Z346,Z4127,Z346,Z346⟩,(R u32 Z1187 32),(R u108 (R u107 Z2198 107) 108),Z3458⟩,⟨Z622,(R u91 Z1428 91),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3706⟩,⟨(R u32 Z789 32),(R Z1768 u43 43),Z2733,Z3911⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4018,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1044,Z2020,(R u108 Z3113 108)⟩,⟨⟨Z402,Z4143,Z402,Z402⟩,(R Z1229 u96 96),(R u108 Z2268 108),Z3506⟩,⟨Z650,Z1500,(R u34 (R u18 Z2557 18) 34),Z3773⟩,⟨Z818,(R Z1824 u44 44),Z2783,Z3933⟩⟩,⟨⟨⟨Z287,Z4056,Z287,Z287⟩,(R u18 Z1082 18),Z2052,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4159,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1290 18),Z2331,Z3589⟩,⟨Z694,Z1546,Z2630,Z3827⟩,⟨(R u18 (R Z900 u2 2) 18),Z1875,(R (R Z2906 u119 119) u128 128),Z3955⟩⟩⟩,⟨⟨⟨⟨Z88,Z3979,Z88,Z88⟩,(R u91 Z963 91),(R u98 Z1942 98),(R u125 Z2957 125)⟩,⟨⟨Z331,Z4105,Z331,Z331⟩,(R (R Z1154 u31 31) u55 55),(R u107 Z2103 107),Z3352⟩,⟨(R Z588 u44 44),(R (R u91 (R Z1391 u75 75) 91) u123 123),Z2367,Z3651⟩,⟨Z777,(R u34 (R Z1729 u2 2) 34),Z2696,Z3881⟩⟩,⟨⟨⟨Z172,Z4005,Z172,Z172⟩,(R u82 Z1009 82),(R Z2006 u111 111),Z3016⟩,⟨⟨Z352,Z4131,Z352,Z352⟩,Z1192,(R u108 (R u107 Z2253 107) 108),Z3464⟩,⟨Z631,Z1447,(R u108 Z2472 108),Z3739⟩,⟨(R u32 Z794 32),(R u107 Z1780 107),(R u125 Z2744 125),Z3915⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4025,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1052,Z2030,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z406,Z4147,Z406,Z406⟩,(R Z1234 u96 96),Z2294,Z3536⟩,⟨Z656,(R u32 Z1504 32),(R u98 (R u82 Z2583 82) 98),Z3794⟩,⟨(R Z828 u96 96),(R u98 Z1829 98),Z2799,Z3937⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4060,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1094 18),Z2056,(R u125 Z3209 125)⟩,⟨⟨(R Z455 u75 75),Z4163,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u18 Z1299 18),Z2337,Z3596⟩,⟨Z718,(R u32 Z1617 32),(R Z2644 u123 123),Z3832⟩,⟨(R u82 Z909 82),Z1882,(R (R Z2910 u119 119) u128 128),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3985,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z972 18),(R u98 Z1949 98),Z2971⟩,⟨⟨Z335,Z4109,Z335,Z335⟩,Z1161,(R u34 Z2122 34),Z3427⟩,⟨(R u108 Z607 108),(R u32 Z1406 32),Z2371,Z3680⟩,⟨Z781,(R u98 Z1739 98),Z2707,Z3899⟩⟩,⟨⟨⟨Z194,Z4009,Z194,Z194⟩,Z1023,Z2011,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z379,Z4135,Z379,Z379⟩,Z1205,(R u108 (R u107 Z2257 107) 108),Z3489⟩,⟨Z637,(R (R Z1471 u31 31) u61 61),Z2488,Z3759⟩,⟨Z804,(R u107 Z1792 107),Z2756,Z3919⟩⟩,⟨⟨⟨Z244,Z4029,Z244,Z244⟩,Z1064,Z2041,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u1 Z417 1),Z4151,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u91 Z1262 91),(R (R Z2302 u47 47) u61 61),Z3542⟩,⟨Z660,(R u32 Z1513 32),(R u59 Z2596 59),Z3803⟩,⟨(R u18 (R u1 Z838 1) 18),(R u108 (R u98 Z1839 98) 108),Z2805,Z3942⟩⟩,⟨⟨⟨Z307,Z4064,Z307,Z307⟩,(R u82 Z1109 82),Z2063,Z3318⟩,⟨⟨Z486,Z4167,Z486,Z486⟩,(R u82 Z1319 82),Z2343,Z3615⟩,⟨Z722,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2653,Z3856⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1900 u97 97),(R u59 Z2915 59),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3972,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z941 u27 27),(R u34 Z1910 34),(R u59 Z2928 59)⟩,⟨⟨Z315,Z4091,Z315,Z315⟩,(R u82 Z1120 82),(R Z2088 u43 43),Z3327⟩,⟨(R Z509 u66 66),(R u82 Z1329 82),Z2358,Z3620⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),Z2678,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3997,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z985 18),(R (R Z1982 u47 47) u55 55),Z2992⟩,⟨⟨Z343,Z4124,Z343,Z343⟩,(R (R Z1181 u95 95) u119 119),(R u108 (R u98 Z2157 98) 108),Z3445⟩,⟨Z619,(R Z1418 u27 27),Z2379,Z3697⟩,⟨Z786,Z1752,(R (R Z2724 u55 55) u61 61),Z3908⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4014,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1038,Z2017,(R u59 Z3080 59)⟩,⟨⟨Z399,Z4140,Z399,Z399⟩,Z1218,(R u108 Z2265 108),Z3498⟩,⟨Z646,(R u125 Z1492 125),(R Z2539 u97 97),Z3764⟩,⟨Z812,(R u34 Z1803 34),Z2779,Z3928⟩⟩,⟨⟨⟨Z281,Z4051,Z281,Z281⟩,Z1076,Z2046,(R u125 Z3175 125)⟩,⟨⟨(R u1 Z426 1),Z4156,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u91 Z1277 91),(R Z2324 u111 111),Z3560⟩,⟨Z670,Z1534,(R u59 Z2614 59),Z3817⟩,⟨(R u82 (R u65 Z866 65) 82),Z1867,(R (R Z2884 u55 55) u64 64),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3976,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u91 Z960 91),(R u98 Z1936 98),Z2948⟩,⟨⟨Z328,Z4099,Z328,Z328⟩,Z1132,Z2097,Z3339⟩,⟨Z565,(R u91 Z1369 91),Z2363,Z3639⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1716 34),Z2682,Z3877⟩⟩,⟨⟨⟨Z146,Z4002,Z146,Z146⟩,(R u82 Z1000 82),Z1991,Z3004⟩,⟨⟨Z347,Z4128,Z347,Z347⟩,Z1189,(R (R (R u107 (R Z2222 u75 75) 107) u111 111) u123 123),Z3460⟩,⟨Z625,(R u91 Z1429 91),(R (R Z2459 u47 47) u64 64),Z3733⟩,⟨Z790,(R Z1770 u43 43),(R u125 Z2735 125),Z3912⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4020,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1046,Z2021,(R u108 Z3117 108)⟩,⟨⟨Z403,Z4144,Z403,Z403⟩,(R Z1230 u96 96),(R u108 Z2269 108),Z3517⟩,⟨Z651,(R u32 Z1501 32),(R u34 (R u18 Z2560 18) 34),Z3774⟩,⟨Z821,(R u98 Z1826 98),Z2793,Z3934⟩⟩,⟨⟨⟨Z288,Z4057,Z288,Z288⟩,(R u18 Z1083 18),Z2053,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4160,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1293 18),Z2332,Z3591⟩,⟨Z695,(R Z1548 u96 96),Z2636,Z3829⟩,⟨(R u82 Z903 82),Z1877,(R (R Z2907 u119 119) u128 128),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3980,(R u1 Z90 1),(R u1 Z90 1)⟩,Z966,(R u98 Z1943 98),Z2958⟩,⟨⟨Z332,Z4106,Z332,Z332⟩,(R (R Z1155 u31 31) u55 55),(R u107 Z2106 107),Z3357⟩,⟨(R Z591 u44 44),(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),Z2368,Z3654⟩,⟨Z778,(R u98 Z1735 98),Z2697,Z3895⟩⟩,⟨⟨⟨Z184,Z4006,Z184,Z184⟩,(R u82 Z1010 82),(R (R Z2008 u111 111) u119 119),Z3017⟩,⟨⟨Z353,Z4132,Z353,Z353⟩,(R u32 Z1197 32),(R u108 (R u107 Z2254 107) 108),Z3465⟩,⟨Z632,Z1455,(R u108 Z2474 108),Z3741⟩,⟨Z795,(R u107 Z1789 107),(R Z2749 u119 119),Z3916⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4026,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1053,Z2031,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R u1 Z411 1),Z4148,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1235,(R (R Z2297 u47 47) u61 61),Z3538⟩,⟨Z657,Z1507,(R u98 (R u82 Z2586 82) 98),Z3799⟩,⟨(R Z829 u96 96),(R u108 (R u98 Z1836 98) 108),Z2801,Z3938⟩⟩,⟨⟨⟨Z300,Z4061,Z300,Z300⟩,(R u82 Z1103 82),Z2057,(R u125 Z3211 125)⟩,⟨⟨Z460,Z4164,Z460,Z460⟩,(R u18 Z1303 18),Z2339,Z3602⟩,⟨Z719,(R u32 Z1620 32),(R (R Z2645 u119 119) u123 123),Z3849⟩,⟨(R u82 Z910 82),Z1887,(R Z2911 u128 128),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3986,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z974 18),(R u98 Z1950 98),Z2972⟩,⟨⟨Z336,Z4110,Z336,Z336⟩,Z1167,(R u34 Z2125 34),Z3428⟩,⟨(R u108 Z610 108),(R u32 Z1407 32),Z2374,Z3682⟩,⟨Z782,(R u98 Z1740 98),Z2710,Z3900⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4010,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1025,Z2013,(R u59 (R (R Z3042 u27 27) u43 43) 59)⟩,⟨⟨Z387,Z4136,Z387,Z387⟩,Z1211,(R u108 (R u107 Z2258 107) 108),Z3491⟩,⟨Z638,(R (R Z1473 u31 31) u61 61),Z2512,Z3760⟩,⟨Z805,(R Z1795 u97 97),Z2757,Z3921⟩⟩,⟨⟨⟨Z247,Z4030,Z247,Z247⟩,Z1065,Z2042,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u1 Z420 1),Z4152,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u91 Z1264 91),(R u125 Z2308 125),Z3543⟩,⟨Z663,(R u32 Z1515 32),(R u59 Z2602 59),Z3806⟩,⟨(R u18 (R u1 Z840 1) 18),(R u108 (R u98 Z1840 98) 108),Z2859,Z3943⟩⟩,⟨⟨⟨Z308,Z4079,Z308,Z308⟩,(R u82 Z1113 82),Z2064,Z3319⟩,⟨Z491,(R u82 Z1322 82),Z2344,Z3616⟩,⟨Z723,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2654,Z3857⟩,⟨Z917,(R Z1901 u97 97),(R u59 Z2916 59),Z3965⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
